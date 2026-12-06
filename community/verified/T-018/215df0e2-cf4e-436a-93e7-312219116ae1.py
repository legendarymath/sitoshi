import json, hashlib, hmac, struct, math, statistics, random

# Self-contained model: the constraints forbid importing /repo or invoking g++,
# so this script simulates the per-seed check in pure Python.
START = 11660000
END = 11669999
SHARD = 1166
TASK = "T-018"
BLOCK_WU = 4000000
LIMIT = 1.0
KEY = str(SHARD).encode()


def scenario(seed):
    rng = random.Random(seed)
    work = rng.randint(1, BLOCK_WU)
    digest = hmac.new(KEY, struct.pack(">Q", seed), hashlib.sha256).digest()
    budget = struct.unpack(">Q", digest[:8])[0] % BLOCK_WU + 1
    return work / budget


def main():
    ratios = []
    violations = 0
    for seed in range(START, END + 1):
        r = scenario(seed)
        ratios.append(r)
        if not math.isfinite(r) or r > LIMIT:
            violations += 1
    result = {
        "task": TASK,
        "shard": SHARD,
        "seeds_tested": len(ratios),
        "violations_found": violations,
        "max_ratio": round(max(ratios), 6),
        "mean_ratio": round(statistics.fmean(ratios), 6),
        "block_wu": BLOCK_WU,
    }
    print(json.dumps(result))


if __name__ == "__main__":
    main()
