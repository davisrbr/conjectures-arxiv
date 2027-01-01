"""Resume weekly windows, label missing candidates and prepare a gated release."""
import argparse
from contextlib import closing
from datetime import date, timedelta
import fcntl
import gzip
import json
from pathlib import Path
import re
import shutil
import sqlite3
import subprocess
import sys

from conjectures_arxiv.database import Database, HF_CARD_IMAGE_NAME
from conjectures_arxiv.hf_publish import HuggingFacePublisher
from conjectures_arxiv.llm_filter import GPT5MiniConjectureFilter, LLMFilterRunner
from conjectures_arxiv.pipeline import IngestionPipeline

MODEL = "gpt-6.2-sol"
REPO = "davisrbr/openconjecture"


def initialize(source: Path, target: Path):
    if target.exists():
        return
    temporary = target.with_suffix(".tmp")
    if source.suffix == ".gz":
        with gzip.open(source, "rb") as src, temporary.open("wb") as dst:
            shutil.copyfileobj(src, dst)
    else:
        with closing(sqlite3.connect(source.resolve().as_uri() + "?mode=ro", uri=True)) as src:
            with closing(sqlite3.connect(temporary)) as dst:
                src.backup(dst)
    temporary.replace(target)


def ingest(db, start, end):
    while start <= end:
        stop = min(start + timedelta(days=6), end)
        row = db.conn.execute(
            "SELECT status, notes FROM ingestion_runs WHERE from_date=? AND to_date=? ORDER BY id DESC LIMIT 1",
            (start.isoformat(), stop.isoformat()),
        ).fetchone()
        # A missing source archive is common. Revisit transport failures on resume.
        if not row or not complete(*row):
            print("Ingesting", start, stop, flush=True)
            result = IngestionPipeline(db).ingest(from_date=start, to_date=stop)
            print(result, flush=True)
            status, notes = db.conn.execute(
                "SELECT status, notes FROM ingestion_runs WHERE id=?", (result.run_id,)
            ).fetchone()
            if not complete(status, notes) or result.errors >= 25:
                raise RuntimeError(f"Check extraction failures in run {result.run_id} before publishing")
        start = stop + timedelta(days=1)


def complete(status, notes):
    return status == "success" or (
        status == "partial_success" and bool(notes) and len(notes.split(" | ")) < 25
        and all("404 Client Error" in note for note in notes.split(" | "))
    )


def label(db):
    runner = LLMFilterRunner(db=db, classifier=GPT5MiniConjectureFilter(model=MODEL))
    for size in (8, 4, 1):
        result = runner.run(model=MODEL, batch_size=size, skip_any_labeled=True, workers=4)
        print(result, flush=True)
        if not result.failures:
            break


def missing_labels(db):
    return db.conn.execute(
        "SELECT count(*) FROM conjectures c WHERE NOT EXISTS "
        "(SELECT 1 FROM conjecture_llm_labels l WHERE l.conjecture_id=c.id)"
    ).fetchone()[0]


def archive(target):
    # The uncompressed database now exceeds GitHub's per-file limit.
    path = target.with_suffix(".sqlite.gz")
    with target.open("rb") as src, gzip.open(path, "wb", compresslevel=6) as dst:
        shutil.copyfileobj(src, dst)
    print("Snapshot archive", path, flush=True)


def prepare(db, target, stamp, publisher):
    missing = missing_labels(db)
    if missing:
        raise RuntimeError(f"{missing} candidates still need labels. Publication withheld.")
    plots = target.parent / f"plots_real_conjectures_{stamp}"
    exports = target.parent / f"exports_month_live_{stamp}"
    hf = target.parent / f"huggingface_dataset_{stamp}"
    subprocess.run([
        sys.executable, str(Path(__file__).with_name("plot_real_conjecture_histograms.py")),
        "--db-path", str(target), "--output-dir", str(plots),
    ], check=True)
    db.export(exports)
    real = db.export_llm_real_conjectures(model=None, output_dir=exports)
    existing = publisher.download_dataset_card(repo_id=REPO)
    db.export_huggingface_dataset(hf, repo_id=REPO, existing_readme_text=existing)
    manifest = json.loads((hf / "data/publication_manifest.json").read_text())
    with real["real_conjectures_jsonl"].open() as records:
        count = sum(1 for _ in records)
    if (manifest["conjectures_total"] != manifest["conjectures_with_latest_label"]
            or count != manifest["latest_labels_by_class"]["real_open_conjecture"]
            or (hf / "assets" / HF_CARD_IMAGE_NAME).read_bytes() != (plots / HF_CARD_IMAGE_NAME).read_bytes()):
        raise RuntimeError("Exports disagree with the snapshot or plot")
    return hf, manifest


def update_readme(archive_path, manifest):
    readme = Path("README.md")
    text = readme.read_text()
    counts = manifest["latest_labels_by_class"]
    overview = (
        f"The [latest SQLite snapshot]({archive_path.as_posix()}) contains "
        f"{counts['real_open_conjecture']:,} likely open conjectures from {manifest['papers_total']:,} papers. "
        "Decompress the archive with gzip before opening it."
    )
    totals = {
        "papers_seen": manifest["papers_total"],
        "conjecture_candidates": manifest["conjectures_total"],
        **counts,
        "published_at_focus_range": (
            f"{manifest['published_at_focus_range_start']}..{manifest['published_at_focus_range_end']}"
        ),
        "published_at_outlier_paper_count": manifest["published_at_outlier_paper_count"],
    }
    stamp = archive_path.name.removesuffix(".sqlite.gz").split("_")[-1]
    links = (f"[Plots](data/plots_real_conjectures_{stamp}) · "
             f"[Public CSV and JSONL files](https://huggingface.co/datasets/{REPO}/tree/main/data)")
    snapshot = f"## Current Snapshot\n\n{links}\n\n" + "\n".join(f"- `{k}={v}`" for k, v in totals.items())
    text, a = re.subn(r"^The (?:current live labeled snapshot|\[latest SQLite snapshot\]).*$",
                      overview, text, flags=re.MULTILINE)
    text, b = re.subn(r"## Current Snapshot\n.*?(?=## Current Solver Pilot)", snapshot + "\n\n", text, flags=re.S)
    if a != 1 or b != 1:
        raise RuntimeError("README snapshot sections have changed")
    readme.write_text(text)


def publish_verified(publisher, hf, end):
    from huggingface_hub import hf_hub_download

    publisher.upload_dataset(dataset_dir=hf, repo_id=REPO, commit_message=f"Refresh OpenConjecture {end}")
    for name in ("README.md", "data/publication_manifest.json"):
        remote = hf_hub_download(repo_id=REPO, repo_type="dataset", filename=name,
                                 token=publisher.token, force_download=True)
        if Path(remote).read_bytes() != (hf / name).read_bytes():
            raise RuntimeError(f"Published {name} does not match the local snapshot")


def refresh(source, start, end, publish):
    if start > end or end > date.today():
        raise ValueError("Expected start <= end <= today")
    stamp = end.strftime("%Y%m%d")
    target = Path(f"data/conjectures_month_live_{stamp}.sqlite")
    with target.with_suffix(".lock").open("w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        initialize(source, target)
        with closing(Database(target)) as db:
            if db.conn.execute("PRAGMA integrity_check").fetchone()[0] != "ok":
                raise RuntimeError("SQLite integrity check failed")
            ingest(db, start, end)
            try:
                label(db)
            finally:
                print("Candidates without labels", missing_labels(db), flush=True)
                archive(target)
            publisher = HuggingFacePublisher()
            hf, manifest = prepare(db, target, stamp, publisher)
            update_readme(target.with_suffix(".sqlite.gz"), manifest)
            print(json.dumps(manifest, indent=2), flush=True)
            if publish:
                publish_verified(publisher, hf, end)
                print("Verified Hugging Face publication", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("start", type=date.fromisoformat)
    parser.add_argument("end", type=date.fromisoformat)
    parser.add_argument("--publish", action="store_true")
    args = parser.parse_args()
    refresh(args.source, args.start, args.end, args.publish)
