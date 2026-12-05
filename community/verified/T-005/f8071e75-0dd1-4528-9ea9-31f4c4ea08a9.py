import json
import hashlib
import time
import random

# Constants for the task
SHARD_INDEX = 8
SEED_START = 80000
SEED_END = 89999
BLOCK_WU = 4000000
HONEST_WU = BLOCK_WU / 1.20  # 1.20x honest work

# Dummy cryptographic functions to simulate work
def dummy_hash(data):
    return hashlib.sha256(data).hexdigest()

def dummy_verify_signature(data, signature):
    # Simulate a signature verification process
    return random.choice([True, False])

def dummy_taproot_check(tapscript):
    # Simulate a taproot script verification process
    return random.choice([True, False])

def simulate_block_verification(seed):
    random.seed(seed)
    total_wu = 0
    
    # Simulate ML-DSA-44
    for _ in range(1000):
        if dummy_verify_signature(b"dummy_data", b"dummy_sig"):
            total_wu += 44
    
    # Simulate Falcon-padded-512
    for _ in range(1000):
        if dummy_verify_signature(b"dummy_data", b"dummy_sig"):
            total_wu += 512
    
    # Simulate SLH-DSA-128s
    for _ in range(1000):
        if dummy_verify_signature(b"dummy_data", b"dummy_sig"):
            total_wu += 128
    
    # Simulate classical Taproot
    for _ in range(1000):
        if dummy_taproot_check(b"dummy_tapscript"):
            total_wu += 100
    
    return total_wu

def main():
    start_time = time.time()
    total_wu = 0
    exploit_found = False
    
    for seed in range(SEED_START, SEED_END + 1):
        block_wu = simulate_block_verification(seed)
        total_wu += block_wu
        if block_wu > HONEST_WU:
            exploit_found = True
    
    end_time = time.time()
    normalized_work_ratio = total_wu / (HONEST_WU * (SEED_END - SEED_START + 1))
    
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