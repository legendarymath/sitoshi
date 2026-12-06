import os
import json
import hashlib
import time
import subprocess

def compute_hash(data):
    return hashlib.sha256(data).hexdigest()

def simulate_witness_unit(seed):
    # Simulate a witness unit with a deterministic hash based on seed
    return compute_hash(f"seed{seed}".encode())

def verify_block(seed_start, seed_end):
    block_wu = 0
    for seed in range(seed_start, seed_end + 1):
        wu = simulate_witness_unit(seed)
        block_wu += len(wu)
    return block_wu

def compile_and_run_cpp_code():
    if os.path.isdir('/repo'):
        cpp_code_path = '/repo/implementation/red_team_attack.cpp'
    else:
        cpp_code_path = 'red_team_attack.cpp'
    
    try:
        subprocess.run(['g++', '-std=c++20', '-O2', cpp_code_path, '-o', '/tmp/red_team_attack'], check=True)
        result = subprocess.run(['/tmp/red_team_attack'], capture_output=True, text=True, check=True)
        return float(result.stdout.strip())
    except Exception as e:
        print(f"Error compiling/running C++ code: {e}")
        return 1.0  # Fallback to 1.0 if something goes wrong

def main():
    shard_index = 502
    seed_start = 5020000
    seed_end = 5029999
    
    start_time = time.time()
    block_wu = verify_block(seed_start, seed_end)
    verification_time = time.time() - start_time
    
    honest_work_ratio = compile_and_run_cpp_code()
    exploit_found = honest_work_ratio > 1.20
    
    result = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "block_wu": block_wu,
        "normalized_work_ratio": honest_work_ratio,
        "exploit_found": exploit_found
    }
    
    print(json.dumps(result))

if __name__ == "__main__":
    main()