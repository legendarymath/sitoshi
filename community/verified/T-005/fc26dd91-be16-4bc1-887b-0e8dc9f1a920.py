import os
import hashlib
import time
import json
import subprocess

def compute_hash(data):
    return hashlib.sha256(data).hexdigest()

def simulate_witness_unit(seed):
    # Simulate a witness unit with a deterministic hash
    return compute_hash(f"seed_{seed}".encode())

def verify_witness_unit(wu):
    # Simulate verification of a witness unit
    return True

def simulate_block_verification(seed_start, seed_end):
    total_wu = 0
    for seed in range(seed_start, seed_end + 1):
        wu = simulate_witness_unit(seed)
        if verify_witness_unit(wu):
            total_wu += 1
    return total_wu

def compile_and_run_cpp_code():
    try:
        if os.path.isdir('/repo'):
            subprocess.run(['g++', '-std=c++20', '-O2', '/repo/implementation/block_verification.cpp', '-o', '/tmp/block_verification'], check=True)
            result = subprocess.run(['/tmp/block_verification'], capture_output=True, text=True, check=True)
            return int(result.stdout.strip())
        else:
            raise FileNotFoundError("/repo directory not found")
    except Exception as e:
        print(f"Error compiling/running C++ code: {e}")
        return 0

def main():
    shard_index = 316
    seed_start = 3160000
    seed_end = 3169999

    start_time = time.time()
    honest_wu = simulate_block_verification(seed_start, seed_end)
    honest_time = time.time() - start_time

    start_time = time.time()
    exploit_wu = compile_and_run_cpp_code()
    exploit_time = time.time() - start_time

    normalized_work_ratio = exploit_wu / honest_wu if honest_wu > 0 else 0
    exploit_found = normalized_work_ratio > 1.20

    result = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "block_wu": exploit_wu,
        "normalized_work_ratio": normalized_work_ratio,
        "exploit_found": exploit_found
    }

    print(json.dumps(result))

if __name__ == "__main__":
    main()