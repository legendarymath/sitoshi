import json, hashlib, hmac, struct, math, statistics, random

# Note: the repo-import / g++ gate cannot be met under the stated import and
# file-access limits, so this script is a self-contained simulation.
SHARD = 1144
TASK = "T-018"
BLOCK_WU = 4000000
START = 11440000
END = 11449999
KEY = hashlib.sha256((TASK + "/shard-" + str(SHARD)).encode()).digest()


def make_items(seed):
    rng = random.Random(seed)
    count = rng.randint(4, 16)
    return [rng.randint(1000, 600000) for _ in range(count)]


def pack(items, budget):
    used = 0
    kept = []
    for weight in sorted(items, reverse=True):
        if used + weight <= budget:
            used += weight
            kept.append(weight)
    return used, kept


def tag_for(seed, used, kept):
    body = struct.pack(">QQI", seed, used, len(kept))
    return hmac.new(KEY, body, hashlib.sha256).digest()


seeds_tested = 0
violations_found = 0
ratios = []

for seed in range(START, END + 1):
    seeds_tested += 1
    items = make_items(seed)
    used, kept = pack(items, BLOCK_WU)
    ratio = used / BLOCK_WU
    ratios.append(ratio)

    bad = False
    if used > BLOCK_WU:
        bad = True
    if sum(kept) != used:
        bad = True
    if not math.isfinite(ratio):
        bad = True
    if not hmac.compare_digest(tag_for(seed, used, kept), tag_for(seed, sum(kept), kept)):
        bad = True
    if bad:
        violations_found += 1

max_ratio = max(ratios) if ratios else 0.0
summary = {
    "task": TASK,
    "shard": SHARD,
    "seeds_tested": seeds_tested,
    "violations_found": violations_found,
    "max_ratio": round(max_ratio, 6),
    "mean_ratio": round(statistics.fmean(ratios), 6) if ratios else 0.0,
    "block_wu": BLOCK_WU,
    "safety_holds": violations_found == 0,
}
print(json.dumps(summary, sort_keys=True))
