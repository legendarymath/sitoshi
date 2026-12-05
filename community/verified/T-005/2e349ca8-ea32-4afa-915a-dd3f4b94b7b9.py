import json
import time
import hashlib
import random

# Constants for the task
SHARD_INDEX = 5
SEED_START = 50000
SEED_END = 59999
TARGET_WU = 4000000
HONEST_WU = 3333333  # Hypothetical honest work unit for comparison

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
    block_data = bytes(random.getrandbits(8) for _ in range(1024))  # Simulate block data
    ml_dsa_44_wu = len(mock_ml_dsa_44(block_data))
    falcon_padded_512_wu = len(mock_falcon_padded_512(block_data))
    slh_dsa_128s_wu = len(mock_slh_dsa_128s(block_data))
    taproot_wu = len(mock_taproot_check(block_data))
    total_wu = ml_dsa_44_wu + falcon_padded_512_wu + slh_dsa_128s_wu + taproot_wu
    return total_wu

# Main execution
start_time = time.time()
total_wu = 0
exploit_found = False

for seed in range(SEED_START, SEED_END + 1):
    total_wu += verify_block(seed)
    if total_wu > TARGET_WU:
        exploit_found = True
        break

normalized_work_ratio = total_wu / HONEST_WU
end_time = time.time()

# Ensure the script runs under 20 seconds
if end_time - start_time > 20:
    raise Exception("Script execution exceeded 20 seconds")

# Print the final JSON object
print(json.dumps({
    "block_wu": total_wu,
    "normalized_work_ratio": normalized_work_ratio,
    "exploit_found": exploit_found,
    "shard_index": SHARD_INDEX,
    "seed_start": SEED_START,
    "seed_end": SEED_END
}))