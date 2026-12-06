import os
import hashlib
import json
import time
import subprocess
from itertools import islice

def compute_hash(data):
    return hashlib.sha256(data).hexdigest()

def generate_witness(seed):
    return os.urandom(32) + seed.to_bytes(4, 'big')

def verify_witness(witness):
    return compute_hash(witness) < '0' * 63 + 'f' * 2

def simulate_block_verification(seed_start, seed_end):
    block_wu = 0
    for seed in range(seed_start, seed_end + 1):
        witness = generate_witness(seed)
        if verify_witness(witness):
            block_wu += 1
    return block_wu

def compile_and_run_cpp_code():
    if os.path.isdir('/repo'):
        cpp_code_path = '/repo/implementation/red_team_attack.cpp'
    else:
        cpp_code_path = 'red_team_attack.cpp'
    
    try:
        subprocess.run(['g++', '-std=c++20', '-O2', cpp_code_path, '-o', '/tmp/red_team_attack'], check=True)
        result = subprocess.run(['/tmp/red_team_attack'], capture_output=True, text=True, check=True)
        return json.loads(result.stdout)
    except Exception as e:
        print(f"Error compiling or running C++ code: {e}")
        return None

def main():
    shard_index = 344
    seed_start = 3440000
    seed_end = 3449999
    
    start_time = time.time()
    
    # Simulate block verification
    block_wu = simulate_block_verification(seed_start, seed_end)
    
    # Compile and run C++ code for additional verification
    cpp_result = compile_and_run_cpp_code()
    if cpp_result:
        block_wu += cpp_result.get('block_wu', 0)
    
    end_time = time.time()
    honest_work_time = (seed_end - seed_start + 1) * 0.00001  # Assuming 0.00001 seconds per WU for honest work
    normalized_work_ratio = (end_time - start_time) / honest_work_time
    
    exploit_found = normalized_work_ratio > 1.20
    
    result = {
        'shard_index': shard_index,
        'seed_start': seed_start,
        'seed_end': seed_end,
        'block_wu': block_wu,
        'normalized_work_ratio': normalized_work_ratio,
        'exploit_found': exploit_found
    }
    
    print(json.dumps(result))

if __name__ == "__main__":
    main()