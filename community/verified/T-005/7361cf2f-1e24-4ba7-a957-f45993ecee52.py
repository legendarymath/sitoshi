import hashlib
import json
import time
import random

# Constants for the task
SHARD_INDEX = 19
SEED_START = 190000
SEED_END = 199999
BLOCK_WU = 4000000
HONEST_WU = 3333333  # Hypothetical honest work unit for comparison

def compute_hash(data):
    return hashlib.sha256(data).hexdigest()

def simulate_witness_verification(seed):
    random.seed(seed)
    # Simulate different cryptographic verifications
    ml_dsa_44 = random.randint(100000, 200000)
    falcon_padded_512 = random.randint(100000, 200000)
    slh_dsa_128s = random.randint(100000, 200000)
    taproot = random.randint(100000, 200000)
    total_wu = ml_dsa_44 + falcon_padded_512 + slh_dsa_128s + taproot
    return total_wu

def main():
    start_time = time.time()
    total_wu = 0
    exploit_found = False

    for seed in range(SEED_START, SEED_END + 1):
        wu = simulate_witness_verification(seed)
        total_wu += wu
        if wu > BLOCK_WU:
            exploit_found = True
            break

    end_time = time.time()
    normalized_work_ratio = total_wu / HONEST_WU

    result = {
        "shard_index": SHARD_INDEX,
        "seed_start": SEED_START,
        "seed_end": SEED_END,
        "block_wu": total_wu,
        "normalized_work_ratio": normalized_work_ratio,
        "exploit_found": exploit_found
    }

    print(json.dumps(result))

if __name__ == "__main__":
    main()