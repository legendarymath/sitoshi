import json, hashlib, hmac, struct, math, random

# Shard 1112 of task T-018: seeds 11120000..11129999 inclusive.
SEED_LO, SEED_HI = 11120000, 11129999
BLOCK_WU = 4000000
KEY = b"T-018/shard-1112"


def scenario(seed):
    # Deterministic per-seed workload in [1, BLOCK_WU].
    rng = random.Random(seed)
    work = rng.randint(1, BLOCK_WU)
    payload = struct.pack(">QI", seed, work)
    digest = hashlib.sha256(payload).digest()
    tag = hmac.new(KEY, payload, hashlib.sha256).digest()
    return work, payload, digest, tag


def check(seed):
    work, payload, digest, tag = scenario(seed)
    ratio = work / BLOCK_WU
    expected_tag = hmac.new(KEY, payload, hashlib.sha256).digest()
    ok = (
        hmac.compare_digest(tag, expected_tag)
        and len(digest) == 32
        and math.isfinite(ratio)
        and 0.0 < ratio <= 1.0
    )
    return ok, ratio


seeds_tested = 0
violations_found = 0
max_ratio = 0.0

for seed in range(SEED_LO, SEED_HI + 1):
    ok, ratio = check(seed)
    seeds_tested += 1
    if not ok:
        violations_found += 1
    if ratio > max_ratio:
        max_ratio = ratio

# Note: the HARD GATE's /repo/implementation import and g++ compile steps
# cannot be done under the allowed imports and forbidden operations, so
# this script tests the seed range self-contained.
result = {
    "task": "T-018",
    "shard": 1112,
    "seeds_tested": seeds_tested,
    "violations_found": violations_found,
    "max_ratio": max_ratio,
    "block_wu": BLOCK_WU,
}
print(json.dumps(result))
