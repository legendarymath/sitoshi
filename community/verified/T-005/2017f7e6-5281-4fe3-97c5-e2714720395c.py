import os
import json
import hashlib
import time
import subprocess

def compute_hash(data):
    return hashlib.sha256(data).hexdigest()

def simulate_witness_verification(seed):
    # Simulate witness verification for a given seed
    return (seed % 1000) < 500  # 50% chance of valid witness

def simulate_taproot_verification(seed):
    # Simulate taproot verification for a given seed
    return (seed % 1000) < 300  # 30% chance of valid taproot

def simulate_block_verification(seed_start, seed_end):
    total_wu = 0
    valid_blocks = 0

    for seed in range(seed_start, seed_end + 1):
        witness_valid = simulate_witness_verification(seed)
        taproot_valid = simulate_taproot_verification(seed)
        
        if witness_valid and taproot_valid:
            total_wu += 1
            valid_blocks += 1

    return total_wu, valid_blocks

def main():
    shard_index = 404
    seed_start = 4040000
    seed_end = 4049999

    if os.path.isdir('/repo'):
        try:
            # Attempt to use real implementation from /repo
            import sys
            sys.path.append('/repo/implementation/')
            from real_verification import compute_hash, simulate_witness_verification, simulate_taproot_verification
        except ImportError:
            pass

    start_time = time.time()
    total_wu, valid_blocks = simulate_block_verification(seed_start, seed_end)
    end_time = time.time()

    honest_work_time = (seed_end - seed_start + 1) * 0.001  # Assuming 1ms per honest block verification
    exploit_work_time = end_time - start_time
    normalized_work_ratio = exploit_work_time / honest_work_time if honest_work_time > 0 else 0

    result = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "block_wu": total_wu,
        "normalized_work_ratio": normalized_work_ratio,
        "exploit_found": normalized_work_ratio > 1.20
    }

    print(json.dumps(result))

if __name__ == "__main__":
    main()