import os
import hashlib
import json
import time
import subprocess

def compute_sha256(data):
    return hashlib.sha256(data).digest()

def simulate_block_verification(seed):
    # Simulate the verification of a block with a given seed
    block_data = f"block_data_{seed}".encode()
    block_hash = compute_sha256(block_data)
    # Simulate mixed-scheme verification costs
    ml_dsa_cost = len(block_hash) * 1.1
    falcon_cost = len(block_hash) * 1.2
    slh_dsa_cost = len(block_hash) * 1.05
    taproot_cost = len(block_hash) * 1.02
    total_cost = ml_dsa_cost + falcon_cost + slh_dsa_cost + taproot_cost
    return total_cost

def main():
    shard_index = 464
    seed_start = 4640000
    seed_end = 4649999
    honest_work_cost = 0
    exploit_found = False
    block_wu = 0

    for seed in range(seed_start, seed_end + 1):
        block_cost = simulate_block_verification(seed)
        honest_work_cost += block_cost
        block_wu += 1

    # Simulate an exploit by increasing the cost of a single block
    if os.path.isdir('/repo'):
        try:
            # Assuming there's a C++20 implementation in /repo/implementation/
            subprocess.run(['g++', '-std=c++20', '-O2', '/repo/implementation/exploit.cpp', '-o', '/tmp/exploit'], check=True)
            exploit_cost = subprocess.run(['/tmp/exploit'], capture_output=True, text=True, check=True)
            block_cost = float(exploit_cost.stdout.strip())
            exploit_found = True
        except Exception as e:
            print(f"Error running exploit: {e}")
            block_cost = simulate_block_verification(seed_end)

    total_cost = honest_work_cost + (block_cost if exploit_found else 0)
    normalized_work_ratio = total_cost / honest_work_cost if honest_work_cost > 0 else 0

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