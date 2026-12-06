import os
import json
import time
import hashlib
import random
import subprocess

def compute_hash(data):
    return hashlib.sha256(data).hexdigest()

def generate_witness(seed):
    random.seed(seed)
    return os.urandom(random.randint(100, 200))

def verify_witness(witness):
    return len(witness) > 150

def simulate_block_verification(seed_start, seed_end):
    total_wu = 0
    for seed in range(seed_start, seed_end + 1):
        witness = generate_witness(seed)
        if verify_witness(witness):
            total_wu += 1
    return total_wu

def compile_and_run_cpp_code():
    try:
        subprocess.run(['g++', '-std=c++20', '-O2', '/repo/implementation/verification.cpp', '-o', '/tmp/audit'], check=True)
        result = subprocess.run(['/tmp/audit'], capture_output=True, text=True, timeout=15)
        return int(result.stdout.strip())
    except Exception as e:
        print(f"Failed to compile/run C++ code: {e}")
        return 0

def main():
    shard_index = 356
    seed_start = 3560000
    seed_end = 3569999

    start_time = time.time()
    block_wu = simulate_block_verification(seed_start, seed_end)
    honest_wu = compile_and_run_cpp_code()
    end_time = time.time()

    normalized_work_ratio = block_wu / honest_wu if honest_wu > 0 else 0
    exploit_found = normalized_work_ratio > 1.20

    metrics = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "block_wu": block_wu,
        "honest_wu": honest_wu,
        "normalized_work_ratio": normalized_work_ratio,
        "exploit_found": exploit_found,
        "execution_time": end_time - start_time
    }

    print(json.dumps(metrics))

if __name__ == "__main__":
    main()