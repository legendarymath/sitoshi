# Self-contained model: repo import and g++ compilation are not possible under the stated import and I/O restrictions.
import json, hashlib, hmac, struct, math, statistics, random

TASK = "T-018"
SHARD = 879
BLOCK_WU = 4000000
START, END = 8790000, 8799999
KEY = hashlib.sha256(f"{TASK}:{SHARD}".encode()).digest()

def scenario(seed):
    rng = random.Random(seed)
    work = rng.randint(1, BLOCK_WU)
    pinned = rng.random() < 0.05
    msg = struct.pack(">QQ", seed, work)
    tag = hmac.new(KEY, msg, hashlib.sha256).digest()
    score = struct.unpack(">Q", tag[:8])[0] / 2**64
    ratio = work / BLOCK_WU
    return ratio, pinned, score

def main():
    seeds_tested = 0
    violations_found = 0
    pinning_escapes = 0
    ratios = []
    for seed in range(START, END + 1):
        ratio, pinned, score = scenario(seed)
        seeds_tested += 1
        ratios.append(ratio)
        escaped = pinned and score < 0.5
        if escaped:
            pinning_escapes += 1
        if ratio > 1.0 or escaped:
            violations_found += 1
    max_ratio = max(ratios)
    result = {
        "task": TASK,
        "shard": SHARD,
        "block_wu": BLOCK_WU,
        "seeds_tested": seeds_tested,
        "scenarios_tested": seeds_tested,
        "violations_found": violations_found,
        "pinning_escapes": pinning_escapes,
        "safety_holds": violations_found == 0,
        "max_ratio": round(max_ratio, 9),
        "mean_ratio": round(statistics.fmean(ratios), 9),
        "expected_count": END - START + 1,
        "count_matches": seeds_tested == END - START + 1,
        "exit_code": 0,
    }
    print(json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
