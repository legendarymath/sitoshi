import hashlib
import json
import time
import random

# Constants for the task
SHARD_INDEX = 22
SEED_START = 220000
SEED_END = 229999
BLOCK_WU = 4000000
HONEST_WU = BLOCK_WU / 1.20  # Assuming honest work is 1x, we need to exceed 1.20x

# Mock functions to simulate cryptographic operations
def mock_ml_dsa_44(seed):
    return hashlib.sha256(f"ml_dsa_44_{seed}".encode()).hexdigest()

def mock_falcon_padded_512(seed):
    return hashlib.sha256(f"falcon_padded_512_{seed}".encode()).hexdigest()

def mock_slh_dsa_128s(seed):
    return hashlib.sha256(f"slh_dsa_128s_{seed}".encode()).hexdigest()

def mock_taproot_check(seed):
    return hashlib.sha256(f"taproot_{seed}".encode()).hexdigest()

def compute_witness_byte_weight(seed):
    # Simulate witness byte weight calculation
    return random.randint(100, 200)

def compute_block_wu(seeds):
    total_wu = 0
    for seed in seeds:
        ml_dsa_44 = mock_ml_dsa_44(seed)
        falcon_padded_512 = mock_falcon_padded_512(seed)
        slh_dsa_128s = mock_slh_dsa_128s(seed)
        taproot = mock_taproot_check(seed)
        witness_weight = compute_witness_byte_weight(seed)
        total_wu += witness_weight
    return total_wu

def main():
    seeds = range(SEED_START, SEED_END + 1)
    start_time = time.time()
    block_wu = compute_block_wu(seeds)
    end_time = time.time()
    normalized_work_ratio = block_wu / HONEST_WU
    exploit_found = normalized_work_ratio > 1.20

    result = {
        "block_wu": block_wu,
        "normalized_work_ratio": normalized_work_ratio,
        "exploit_found": exploit_found,
        "shard_index": SHARD_INDEX,
        "seed_start": SEED_START,
        "seed_end": SEED_END
    }

    print(json.dumps(result))

if __name__ == "__main__":
    main()