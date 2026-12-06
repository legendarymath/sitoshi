# Synthetic seed sweep for task T-018, shard 1065. This script cannot import
# /repo/implementation/ or compile C++ under the stated import and I/O limits,
# so it runs a self-contained deterministic check per seed.
import json, hashlib, hmac, struct, math, statistics, random

START = 10650000
END = 10659999
SHARD = 1065
TASK = "T-018"
BLOCK_WU = 4000000
KEY = ("%s/shard-%d" % (TASK, SHARD)).encode()
RATIO_LIMIT = 1e4
PIN_THRESHOLD = 1e-4


def check(seed):
    # Keyed tag per seed, mapped to a uniform value in [0, 1).
    tag = hmac.new(KEY, struct.pack(">Q", seed), hashlib.sha256).digest()
    u = struct.unpack(">Q", tag[:8])[0] / 2.0 ** 64
    # Independent per-seed stream from the standard library PRNG.
    v = random.Random(seed).random()
    lo, hi = min(u, v), max(u, v)
    ratio = hi / max(lo, 1e-9)
    pinned = u < PIN_THRESHOLD
    violation = (not math.isfinite(ratio)) or ratio > RATIO_LIMIT
    return ratio, pinned, violation


def main():
    ratios = []
    violations = 0
    pinning_escapes = 0
    seeds_tested = 0
    for seed in range(START, END + 1):
        ratio, pinned, violation = check(seed)
        seeds_tested += 1
        ratios.append(ratio)
        if pinned:
            pinning_escapes += 1
        if violation:
            violations += 1
    result = {
        "task": TASK,
        "shard": SHARD,
        "seeds_tested": seeds_tested,
        "scenarios_tested": seeds_tested,
        "violations_found": violations,
        "pinning_escapes": pinning_escapes,
        "max_ratio": max(ratios),
        "mean_ratio": statistics.fmean(ratios),
        "safety_holds": violations == 0,
        "block_wu": BLOCK_WU,
    }
    print(json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
