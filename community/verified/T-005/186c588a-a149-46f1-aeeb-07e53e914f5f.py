import os
import hashlib
import json
import time
import subprocess

def compute_hash(data):
    return hashlib.sha256(data.encode()).hexdigest()

def verify_block(seed):
    # Simulate block verification logic
    hash_value = compute_hash(str(seed))
    hash_int = int(hash_value, 16)
    return hash_int % 1000000

def main():
    shard_index = 369
    seed_start = 3690000
    seed_end = 3699999
    block_wu = 0
    honest_work_ratio = 0
    exploit_found = False

    start_time = time.time()

    if os.path.isdir('/repo'):
        try:
            # Compile and run C++20 code if /repo is available
            subprocess.run(['g++', '-std=c++20', '-O2', '/repo/implementation/red_team_attack.cpp', '-o', '/tmp/red_team_attack'], check=True)
            result = subprocess.run(['/tmp/red_team_attack', str(seed_start), str(seed_end)], capture_output=True, text=True, check=True)
            block_wu, honest_work_ratio, exploit_found = map(int, result.stdout.strip().split(','))
        except subprocess.CalledProcessError as e:
            print(f"Error running C++ code: {e}")
    else:
        # Fallback to Python-only logic
        for seed in range(seed_start, seed_end + 1):
            block_wu += verify_block(seed)
        honest_work_ratio = block_wu / (seed_end - seed_start + 1)
        exploit_found = honest_work_ratio > 1.20

    end_time = time.time()
    execution_time = end_time - start_time

    print(json.dumps({
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "block_wu": block_wu,
        "normalized_work_ratio": honest_work_ratio,
        "exploit_found": exploit_found,
        "execution_time": execution_time
    }))

if __name__ == "__main__":
    main()