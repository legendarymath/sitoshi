import json
import hashlib
import time
import random

# Constants for the task
SHARD_INDEX = 6
SEED_START = 60000
SEED_END = 69999
BLOCK_WU = 4000000
HONEST_WORK_RATIO = 1.00  # Placeholder for honest work ratio
TARGET_RATIO = 1.20

# Mock cryptographic functions
def mock_ml_dsa_44(data):
    return hashlib.sha256(data).hexdigest()

def mock_falcon_padded_512(data):
    return hashlib.sha512(data).hexdigest()

def mock_slh_dsa_128s(data):
    return hashlib.sha256(data).hexdigest()

def mock_taproot_check(data):
    return hashlib.sha256(data).hexdigest()

# Function to simulate block verification work
def simulate_block_verification(seed):
    random.seed(seed)
    block_data = bytes(random.getrandbits(8) for _ in range(1024))  # Random block data
    ml_dsa_44_work = mock_ml_dsa_44(block_data)
    falcon_padded_512_work = mock_falcon_padded_512(block_data)
    slh_dsa_128s_work = mock_slh_dsa_128s(block_data)
    taproot_work = mock_taproot_check(block_data)
    
    # Simulate work units
    work_units = len(ml_dsa_44_work) + len(falcon_padded_512_work) + len(slh_dsa_128s_work) + len(taproot_work)
    return work_units

# Main function to execute the task
def main():
    start_time = time.time()
    total_work_units = 0
    exploit_found = False

    for seed in range(SEED_START, SEED_END + 1):
        work_units = simulate_block_verification(seed)
        total_work_units += work_units
        if total_work_units > BLOCK_WU * TARGET_RATIO:
            exploit_found = True
            break

    end_time = time.time()
    elapsed_time = end_time - start_time
    normalized_work_ratio = total_work_units / (BLOCK_WU * elapsed_time)

    result = {
        "block_wu": total_work_units,
        "normalized_work_ratio": normalized_work_ratio,
        "exploit_found": exploit_found,
        "shard_index": SHARD_INDEX,
        "seed_start": SEED_START,
        "seed_end": SEED_END
    }

    print(json.dumps(result))

if __name__ == "__main__":
    main()