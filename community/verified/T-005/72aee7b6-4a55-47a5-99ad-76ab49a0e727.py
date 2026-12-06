import os
import json
import hashlib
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
        block_wu += len(simulate_witness_unit(seed))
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
    shard_index = 350
    seed_start = 3500000
    seed_end = 3509999
    
    start_time = time.time()
    block_wu = verify_block(seed_start, seed_end)
    honest_work_time = time.time() - start_time
    
    # Simulate honest work time for comparison
    honest_work_wu = block_wu / 1.20
    
    # Compile and run C++ code to simulate red team attack
    red_team_wu = compile_and_run_cpp_code()
    
    normalized_work_ratio = red_team_wu / honest_work_wu if honest_work_wu > 0 else 0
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
    main()