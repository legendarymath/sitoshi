import os
import hashlib
import json
import time
import subprocess

def compute_sha256(data):
    return hashlib.sha256(data).hexdigest()

def simulate_block_verification(seed_start, seed_end):
    block_wu = 0
    for seed in range(seed_start, seed_end + 1):
        # Simulate cryptographic hash computations
        block_data = f"block_{seed}".encode()
        block_hash = compute_sha256(block_data)
        block_wu += len(block_hash)  # Simplified WU calculation

    return block_wu

def compile_and_run_cpp_code():
    if os.path.isdir('/repo'):
        cpp_code_path = '/repo/implementation/red_team_attack.cpp'
    else:
        cpp_code_path = 'red_team_attack.cpp'
    
    try:
        subprocess.run(['g++', '-std=c++20', '-O2', cpp_code_path, '-o', '/tmp/red_team_attack'], check=True)
        result = subprocess.run(['/tmp/red_team_attack'], capture_output=True, text=True, check=True)
        return int(result.stdout.strip())
    except Exception as e:
        print(f"Error compiling or running C++ code: {e}")
        return 0

def main():
    shard_index = 427
    seed_start = 4270000
    seed_end = 4279999

    start_time = time.time()
    block_wu = simulate_block_verification(seed_start, seed_end)
    cpp_wu = compile_and_run_cpp_code()
    total_wu = block_wu + cpp_wu
    end_time = time.time()

    honest_wu = (seed_end - seed_start + 1) * 64  # Simplified honest work unit calculation
    normalized_work_ratio = total_wu / honest_wu if honest_wu > 0 else 0
    exploit_found = normalized_work_ratio > 1.20

    metrics = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "block_wu": block_wu,
        "cpp_wu": cpp_wu,
        "total_wu": total_wu,
        "honest_wu": honest_wu,
        "normalized_work_ratio": normalized_work_ratio,
        "exploit_found": exploit_found,
        "execution_time": end_time - start_time
    }

    print(json.dumps(metrics))

if __name__ == "__main__":
    main()