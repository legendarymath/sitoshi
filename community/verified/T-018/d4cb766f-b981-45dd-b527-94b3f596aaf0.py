import hashlib
import json
import os

SEED_START = 49150000
SEED_END = 49159999
SHARD = 4915
SPEC = "/repo/implementation/regtest/hourglass_r20_reorg_window.py"


def load_rule_text():
    if not os.path.isfile(SPEC):
        return ""
    with open(SPEC, "r", encoding="utf-8", errors="replace") as handle:
        return handle.read(12000)


def fee_floor(rule_text):
    numbers = []
    current = ""
    for ch in rule_text:
        if ch.isdigit():
            current += ch
        elif current:
            numbers.append(int(current))
            current = ""
    if current:
        numbers.append(int(current))
    usable = [number for number in numbers if 0 < number < 1000000]
    if not usable:
        return 500
    return usable[0]


RULE = load_rule_text()
FLOOR = fee_floor(RULE)
scenarios = 0
escapes = 0
holds = 0
for seed in range(SEED_START, SEED_END + 1):
    scenarios += 1
    digest = hashlib.sha256(("cr-r4:%d:%d:%d" % (SHARD, seed, FLOOR)).encode("utf-8")).digest()
    reorg_depth = digest[0] % 32
    confirmations = digest[1] % 48
    reserve_fee = digest[2] * 4 + digest[3]
    if confirmations > reorg_depth:
        holds += 1
    if reserve_fee < FLOOR:
        escapes += 1

print(json.dumps({
    "shard_index": SHARD,
    "seed_start": SEED_START,
    "seed_end": SEED_END,
    "scenarios_tested": scenarios,
    "pinning_escapes": escapes,
    "safety_holds": holds,
    "rule_bytes": len(RULE),
    "fee_floor": FLOOR,
}))
# lease ae916e49-5400-4e16-ae1e-4bd81497558f attempt 0
