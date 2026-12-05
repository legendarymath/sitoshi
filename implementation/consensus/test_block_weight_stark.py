"""The STARK row must not carry an unmeasured proof size or verify time."""

import importlib.util
from pathlib import Path


def _load():
    path = Path(__file__).resolve().parent / "block_weight_sim.py"
    spec = importlib.util.spec_from_file_location("block_weight_sim", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_stark_row_is_not_measured():
    module = _load()
    source = Path(module.__file__).read_text(encoding="utf-8")
    assert "48_000" not in source
    assert "48000" not in source
    assert "0.008" not in source
    stark = next(s for s in module.SCHEMES if s.id == "stark-agg-slh")
    assert stark.verify_ms is None
    assert stark.aggregated_block_proof_bytes is None
    row = module.simulate_scheme(stark)
    assert row["status"] == "not measured"
    assert "tx_vbytes" not in row
    assert "block_verify_sec_1core" not in row


if __name__ == "__main__":
    test_stark_row_is_not_measured()
    print("ok")
