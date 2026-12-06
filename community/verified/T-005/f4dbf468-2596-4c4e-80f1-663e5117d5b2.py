import os
import json
import time
import hashlib
import random
import subprocess

def compute_hash(data):
    return hashlib.sha256(data).hexdigest()

def generate_block_wu(seed_start, seed_end):
    random.seed(seed_start)
    block_wu = 0
    for seed in range(seed_start, seed_end + 1):
        random.seed(seed)
        block_wu += len(compute_hash(os.urandom(1024)))
    return block_wu

def verify_block(block_wu, honest_wu):
    normalized_work_ratio = block_wu / honest_wu
    exploit_found = normalized_work_ratio > 1.20
    return normalized_work_ratio, exploit_found

def main():
    shard_index = 335
    seed_start = 3350000
    seed_end = 3359999
    honest_wu = 4000000  # Assuming honest work unit is 4,000,000 for comparison

    if os.path.isdir('/repo'):
        try:
            # Example of importing and using real files from /repo/implementation/
            from repo.implementation import some_real_function
            block_wu = some_real_function(seed_start, seed_end)
        except ImportError:
            block_wu = generate_block_wu(seed_start, seed_end)
    else:
        block_wu = generate_block_wu(seed_start, seed_end)

    normalized_work_ratio, exploit_found = verify_block(block_wu, honest_wu)

    result = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "block_wu": block_wu,
        "normalized_work_ratio": normalized_work_ratio,
        "exploit_found": exploit_found
    }

    print(json.dumps(result))

if __name__ == "__main__":
    start_time = time.time()
    main()
    end_time = time.time()
    assert end_time - start_time < 20, "Execution took too long"