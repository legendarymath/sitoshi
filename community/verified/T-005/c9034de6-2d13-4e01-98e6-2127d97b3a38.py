import hashlib
import json
import time
import random

# Constants for the task
SHARD_INDEX = 23
SEED_START = 230000
SEED_END = 239999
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
def verify_block(seed):
    random.seed(seed)
    block_data = bytes(random.getrandbits(8) for _ in range(1024))  # Mock block data
    
    # Simulate mixed-scheme verification
    ml_dsa_44_result = mock_ml_dsa_44(block_data)
    falcon_padded_512_result = mock_falcon_padded_512(block_data)
    slh_dsa_128s_result = mock_slh_dsa_128s(block_data)
    taproot_result = mock_taproot_check(block_data)
    
    # Simulate work units (WU) calculation
    wu = len(ml_dsa_44_result) + len(falcon_padded_512_result) + len(slh_dsa_128s_result) + len(taproot_result)
    
    return wu

# Main function to test the block verification
def main():
    start_time = time.time()
    total_wu = 0
    exploit_found = False
    
    for seed in range(SEED_START, SEED_END + 1):
        wu = verify_block(seed)
        total_wu += wu
        if wu > HONEST_WU:
            exploit_found = True
            break
    
    end_time = time.time()
    normalized_work_ratio = total_wu / BLOCK_WU
    
    # Print the final JSON object
    result = {
        "block_wu": total_wu,
        "normalized_work_ratio": normalized_work_ratio,
        "exploit_found": exploit_found,
        "shard_index": SHARD_INDEX,
        "seed_start": SEED_START,
        "seed_end": SEED_END
    }
    print(json.dumps(result))

if __name__ == "__main__":
    main()