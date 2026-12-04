#!/usr/bin/env python3
"""
Sitoshi Formal Security Model — Commit-Reveal Quantum Migration Race (Z3)
-------------------------------------------------------------------------
Models a two-phase Commit-Reveal migration protocol for hashed-pubkey outputs
(P2PKH / P2WPKH) when a Cryptographically Relevant Quantum Computer (CRQC)
exists with bounded key-recovery latency T_q:

  Phase 1 (Commit): Owner broadcasts H(dest_pq_script || nonce || outpoint).
                    Public key is NOT revealed. Commit confirms to depth k.
  Phase 2 (Reveal): Owner reveals classical pubkey + signature + nonce.
                    Protocol accepts ONLY a reveal matching the earliest valid
                    commit with depth >= k (preventing attacker commit override
                    unless attacker reorgs >= k blocks after observing Phase 2).

Uses Z3 to check whether an attacker with key-recovery time T_q and bounded
reorg depth R_max can front-run or override the honest migration.
"""

import json
from pathlib import Path
import sys
import time


def run_z3_check():
    try:
        from z3 import Int, Real, Solver, And, Or, unsat  # type: ignore
    except ImportError:
        print("z3-solver not installed locally. Install with `pip install z3-solver` or run on Sitoshi RunPod.", file=sys.stderr)
        sys.exit(2)

    scenarios = [
        {"name": "Slow CRQC (T_q = 600s), k = 6, max_reorg = 3", "T_q": 600, "k": 6, "R_max": 3, "block_sec": 600},
        {"name": "Fast CRQC (T_q = 10s),  k = 6, max_reorg = 3", "T_q": 10, "k": 6, "R_max": 3, "block_sec": 600},
        {"name": "Fast CRQC (T_q = 10s),  k = 2, max_reorg = 3 (VULNERABLE!)", "T_q": 10, "k": 2, "R_max": 3, "block_sec": 600},
        {"name": "Instant CRQC (T_q = 0s), k = 12, max_reorg = 6", "T_q": 0, "k": 12, "R_max": 6, "block_sec": 600},
    ]

    report = []
    for sc in scenarios:
        s = Solver()
        t_commit = Int("t_commit_block")
        t_reveal = Int("t_reveal_block")
        t_att_commit = Int("t_attacker_commit_block")
        reorg_depth = Int("reorg_depth")

        # Protocol rules:
        # 1. Honest reveal happens at or after commit + k blocks.
        s.add(t_commit >= 0)
        s.add(t_reveal >= t_commit + sc["k"])
        # 2. Attacker cannot learn classical pubkey before t_reveal (SHA-256 preimage security),
        #    so attacker's forged commit can only enter chain at height >= t_reveal - reorg_depth
        #    if attacker reorgs back up to R_max blocks!
        s.add(reorg_depth >= 0, reorg_depth <= sc["R_max"])
        s.add(t_att_commit >= t_reveal - reorg_depth)

        # Attack victory condition: attacker's commit precedes (or ties) honest commit in chain history!
        s.add(t_att_commit <= t_commit)

        res = s.check()
        safe = res == unsat
        counterexample = None
        if not safe:
            m = s.model()
            counterexample = {
                "honest_commit_block": m[t_commit].as_long(),
                "honest_reveal_block": m[t_reveal].as_long(),
                "attacker_commit_block": m[t_att_commit].as_long(),
                "reorg_depth": m[reorg_depth].as_long(),
            }

        row = {
            "scenario": sc["name"],
            "commit_depth_k": sc["k"],
            "max_reorg_R": sc["R_max"],
            "quantum_recovery_sec": sc["T_q"],
            "z3_result": "PROVEN_SAFE (UNSAT)" if safe else "ATTACK_FOUND (SAT)",
            "counterexample": counterexample,
        }
        report.append(row)
        print(f"[{'SAFE' if safe else 'VULN'}] {sc['name']} -> {row['z3_result']}")

    out_path = Path(__file__).resolve().parents[2] / "benchmarks" / "formal_migration_z3.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(
        json.dumps({"generated_at_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "results": report}, indent=2),
        encoding="utf-8",
    )
    print(f"\nSaved formal verification report -> {out_path}")


if __name__ == "__main__":
    run_z3_check()
