from contextlib import closing
from datetime import date
import json
from pathlib import Path
import sys
from threading import Barrier

import pytest

from conjectures_arxiv.database import Database
from conjectures_arxiv.llm_filter import LLMFilterRunner
from test_llm_filter import _sample_conjecture, _sample_conjecture_two, _sample_paper, StaticContextProvider

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import refresh_snapshot as weekly
sys.path.pop(0)


@pytest.fixture
def snapshot(tmp_path):
    with closing(Database(tmp_path / "snapshot.sqlite")) as db:
        db.init_schema()
        paper = _sample_paper()
        db.upsert_paper(paper)
        db.insert_conjectures(paper.arxiv_id, [_sample_conjecture(), _sample_conjecture_two()])
        db.upsert_llm_label(conjecture_id=1, model="gpt-5-mini", label="real_open_conjecture",
                            confidence=1, rationale="", evidence_snippet="", raw_response_json="{}")
        yield db


def test_quota_stops_without_relabeling_or_publishing(snapshot, tmp_path):
    class Exhausted(Exception):
        code = "credit_balance_exhausted"

    class Classifier:
        def classify_batch(self, *, items):
            assert [item["conjecture_id"] for item in items] == [2]
            raise Exhausted()

    runner = LLMFilterRunner(db=snapshot, classifier=Classifier(), context_provider=StaticContextProvider())
    with pytest.raises(RuntimeError, match="credits exhausted"):
        runner.run(model=weekly.MODEL, skip_any_labeled=True, batch_size=8)
    with pytest.raises(RuntimeError, match="1 candidates"):
        weekly.prepare(snapshot, snapshot.db_path, "20270101", None)
    assert not (tmp_path / "huggingface_dataset_20270101").exists()


def test_parallel_failure_preserves_other_batch_and_old_labels(snapshot):
    barrier = Barrier(2)

    class Classifier:
        def classify_batch(self, *, items):
            barrier.wait(timeout=5)
            cid = items[0]["conjecture_id"]
            if cid == 1:
                raise TimeoutError()
            return {cid: weekly.GPT5MiniConjectureFilter._empty_uncertain()}

    runner = LLMFilterRunner(db=snapshot, classifier=Classifier(), context_provider=StaticContextProvider())
    result = runner.run(model=weekly.MODEL, workers=2, batch_size=1)
    assert result.processed == result.failures == 1
    assert snapshot.llm_label_counts(model="gpt-5-mini") == {"real_open_conjecture": 1}
    assert snapshot.llm_label_counts(model=weekly.MODEL) == {"uncertain": 1}
    assert weekly.missing_labels(snapshot) == 0


def test_resume_mixed_models_and_publish(snapshot, tmp_path, monkeypatch):
    readme = Path("README.md").read_text()
    monkeypatch.chdir(tmp_path)
    Path("README.md").write_text(readme)
    Path("data").mkdir()
    # The same candidate may have two labels with identical timestamps.
    for cid, label in [(1, "not_real_conjecture"), (2, "real_open_conjecture")]:
        snapshot.upsert_llm_label(conjecture_id=cid, model=weekly.MODEL, label=label,
                                  confidence=1, rationale="", evidence_snippet="", raw_response_json="{}")
    run = snapshot.start_run("2026-12-14", "2026-12-20")
    snapshot.finish_run(run, status="success", papers_seen=1, papers_stored=1, conjectures_stored=2)
    weekly.archive(snapshot.db_path)
    monkeypatch.setattr(weekly, "label", lambda db: None)
    monkeypatch.setattr(weekly.HuggingFacePublisher, "download_dataset_card", lambda *a, **kw: None)
    published = []

    def plots(cmd, check):
        out = Path(cmd[-1])
        out.mkdir()
        (out / weekly.HF_CARD_IMAGE_NAME).write_bytes(b"fresh plot")

    monkeypatch.setattr(weekly.subprocess, "run", plots)
    monkeypatch.setattr(weekly, "publish_verified", lambda publisher, hf, end: published.append(hf))
    weekly.refresh(snapshot.db_path.with_suffix(".sqlite.gz"), date(2026, 12, 14), date(2026, 12, 20), True)
    manifest = json.loads((published[0] / "data/publication_manifest.json").read_text())
    assert manifest["latest_labels_by_class"] == {"not_real_conjecture": 1, "real_open_conjecture": 1}
    assert manifest["latest_labels_by_model"] == {weekly.MODEL: 2}
    assert f"2 from `{weekly.MODEL}`" in (published[0] / "README.md").read_text()
    real = json.loads(Path("data/exports_month_live_20261220/real_conjectures_latest.jsonl").read_text())
    assert real["conjecture_id"] == 2
    assert "conjectures_month_live_20261220.sqlite.gz" in Path("README.md").read_text()
