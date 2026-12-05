"""T_q has to be able to change the migration-race result.

Run from the repository root:

    python implementation/formal/test_migration_race_z3.py
"""

import importlib.util
from pathlib import Path


def _load():
    path = Path(__file__).resolve().parent / "migration_race_z3.py"
    spec = importlib.util.spec_from_file_location("migration_race_z3", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def test_recovery_delay_changes_the_attack():
    check_scenario = _load().check_scenario
    common = {"k": 6, "R_max": 6, "block_sec": 600}
    low = check_scenario({"name": "low", "T_q": 599, **common})
    high = check_scenario({"name": "high", "T_q": 600, **common})
    assert low["recovery_delay_blocks"] == 0
    assert high["recovery_delay_blocks"] == 1
    assert low["z3_result"] == "ATTACK_FOUND (SAT)"
    assert high["z3_result"] == "PROVEN_SAFE (UNSAT)"
    assert low["counterexample"]["recovery_delay_blocks"] == 0


if __name__ == "__main__":
    test_recovery_delay_changes_the_attack()
    print("ok")
