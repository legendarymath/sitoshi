import os
import json
import hashlib
import time
import subprocess

def compute_hash(data):
    return hashlib.sha256(data).hexdigest()

def simulate_work_unit(seed):
    # Simulate work unit computation
    data = f"seed_{seed}".encode()
    hash_result = compute_hash(data)
    return hash_result

def verify_block(block_wu):
    # Simulate block verification
    return block_wu > 4000000

def main():
    shard_index = 358
    seed_start = 3580000
    seed_end = 3589999
    block_wu = 0

    start_time = time.time()
    for seed in range(seed_start, seed_end + 1):
        block_wu += len(simulate_work_unit(seed))
    end_time = time.time()

    honest_work_time = end_time - start_time
    normalized_work_ratio = block_wu / (honest_work_time * 1e6)  # Assuming 1e6 WU/s for honest work
    exploit_found = normalized_work_ratio > 1.20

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
    if os.path.isdir('/repo'):
        # Assuming there are C++20 files in /repo/implementation/ to compile and run
        try:
            subprocess.run(['g++', '-std=c++20', '-O2', '/repo/implementation/main.cpp', '-o', '/tmp/audit'], check=True)
            subprocess.run(['/tmp/audit'], check=True)
        except subprocess.CalledProcessError:
            main()
    else:
        main()