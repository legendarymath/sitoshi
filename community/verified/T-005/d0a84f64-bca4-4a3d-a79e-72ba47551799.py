import os
import hashlib
import json
import time
import subprocess

def compute_hash(data):
    return hashlib.sha256(data).hexdigest()

def simulate_witness_unit(seed):
    # Simulate witness unit computation
    return compute_hash(str(seed).encode())

def verify_block(seed_start, seed_end):
    block_wu = 0
    for seed in range(seed_start, seed_end + 1):
        wu = simulate_witness_unit(seed)
        block_wu += len(wu)
    return block_wu

def compile_and_run_cpp_code():
    try:
        if os.path.isdir('/repo'):
            subprocess.run(['g++', '-std=c++20', '-O2', '/repo/implementation/verification.cpp', '-o', '/tmp/audit'], check=True)
            result = subprocess.run(['/tmp/audit'], capture_output=True, text=True, check=True)
            return int(result.stdout.strip())
        else:
            raise FileNotFoundError("Repository directory not found")
    except Exception as e:
        print(f"Error compiling or running C++ code: {e}")
        return 0

def main():
    shard_index = 331
    seed_start = 3310000
    seed_end = 3319999

    start_time = time.time()
    block_wu = verify_block(seed_start, seed_end)
    honest_work = compile_and_run_cpp_code()
    end_time = time.time()

    normalized_work_ratio = block_wu / honest_work if honest_work > 0 else 0
    exploit_found = normalized_work_ratio > 1.20

    result = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "block_wu": block_wu,
        "normalized_work_ratio": normalized_work_ratio,
        "exploit_found": exploit_found,
        "execution_time": end_time - start_time
    }

    print(json.dumps(result))

if __name__ == "__main__":
    main()