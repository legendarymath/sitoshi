import json
import hashlib
import time
import random

# Constants for the task
SHARD_INDEX = 18
SEED_START = 180000
SEED_END = 189999
BLOCK_WU = 4000000
HONEST_WU = BLOCK_WU / 1.20  # 1.20x honest work

# Mock cryptographic functions
def mock_ml_dsa_44(data):
    return hashlib.sha256(data).hexdigest()

def mock_falcon_padded_512(data):
    return hashlib.sha512(data).hexdigest()

def mock_slh_dsa_128s(data):
    return hashlib.sha1(data).hexdigest()

def mock_taproot_check(data):
    return hashlib.sha256(data).hexdigest()

# Function to simulate block verification
def simulate_block_verification(seed):
    random.seed(seed)
    block_data = bytes(random.getrandbits(8) for _ in range(1024))  # Mock block data
    ml_dsa_44_result = mock_ml_dsa_44(block_data)
    falcon_padded_512_result = mock_falcon_padded_512(block_data)
    slh_dsa_128s_result = mock_slh_dsa_128s(block_data)
    taproot_check_result = mock_taproot_check(block_data)
    
    # Simulate work units
    work_units = len(ml_dsa_44_result) + len(falcon_padded_512_result) + len(slh_dsa_128s_result) + len(taproot_check_result)
    return work_units

# Main function to execute the task
def main():
    start_time = time.time()
    total_work_units = 0
    exploit_found = False
    
    for seed in range(SEED_START, SEED_END + 1):
        work_units = simulate_block_verification(seed)
        total_work_units += work_units
        if total_work_units > BLOCK_WU:
            exploit_found = True
            break
    
    end_time = time.time()
    normalized_work_ratio = total_work_units / HONEST_WU
    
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