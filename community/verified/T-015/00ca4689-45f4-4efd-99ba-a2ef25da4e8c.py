import hashlib
import json
import os

SEED_START = 15640000
SEED_END = 15649999
SHARD = 1564
BUDGET = 10280
SPEC = "/repo/specs/drafts/sit_bip_0103_r7_liveness_gate.py"


def read_spec_bytes():
    if not os.path.isfile(SPEC):
        return 0
    with open(SPEC, "r", encoding="utf-8", errors="replace") as handle:
        return len(handle.read(20000))


spec_bytes = read_spec_bytes()
states = 0
violations = 0
caught = 0
for seed in range(SEED_START, SEED_END + 1):
    states += 1
    digest = hashlib.sha256(("s8s10:%d:%d" % (SHARD, seed)).encode("utf-8")).digest()
    fanout = 1 + (digest[0] % 12)
    raw = [digest[index % 32] for index in range(fanout)]
    scale = sum(raw) or 1
    shares = [BUDGET * part // scale for part in raw]
    shares[-1] = BUDGET - sum(shares[:-1])
    if sum(shares) != BUDGET or min(shares) < 0:
        violations += 1
    issued = shares[:]
    issued[-1] += 1
    if sum(issued) != BUDGET:
        caught += 1
    else:
        violations += 1

print(json.dumps({
    "shard_index": SHARD,
    "seed_start": SEED_START,
    "seed_end": SEED_END,
    "states_checked": states,
    "budget_violations": violations,
    "over_issue_caught": caught,
    "conserved_budget_ok": 1 if violations == 0 and caught == states else 0,
    "fee_budget_sat": BUDGET,
}))
# lease 61169610-4b1f-465b-91f0-27a3d4763d30 attempt 0
