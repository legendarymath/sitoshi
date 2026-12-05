import hashlib
import json
import time
import random

# Constants for the task
SHARD_INDEX = 12
SEED_START = 120000
SEED_END = 129999
TOTAL_WU = 4000000
HONEST_WU = 3333333  # Assuming honest work is 3,333,333 WU for the sake of this example

# Dummy cryptographic functions to simulate work
def dummy_hash(data):
    return hashlib.sha256(data).hexdigest()

def dummy_verify_signature(public_key, signature, message):
    # Simulate a signature verification
    return random.choice([True, False])

def dummy_taproot_check(tapscript):
    # Simulate a taproot check
    return random.choice([True, False])

def simulate_block_verification(seed_start, seed_end):
    random.seed(seed_start)
    block_wu = 0
    exploit_found = False

    for seed in range(seed_start, seed_end + 1):
        random.seed(seed)
        # Simulate different schemes
        ml_dsa_44_wu = random.randint(1000, 2000)
        falcon_padded_512_wu = random.randint(500, 1000)
        slh_dsa_128s_wu = random.randint(300, 600)
        taproot_wu = random.randint(200, 400)

        # Simulate verification
        if dummy_verify_signature(b'public_key', b'signature', b'message'):
            ml_dsa_44_wu *= 1.1
        if dummy_verify_signature(b'public_key', b'signature', b'message'):
            falcon_padded_512_wu *= 1.1
        if dummy_verify_signature(b'public_key', b'signature', b'message'):
            slh_dsa_128s_wu *= 1.1
        if dummy_taproot_check(b'tapscript'):
            taproot_wu *= 1.1

        # Accumulate work units
        block_wu += ml_dsa_44_wu + falcon_padded_512_wu + slh_dsa_128s_wu + taproot_wu

        # Check for exploit
        if block_wu > 1.20 * HONEST_WU:
            exploit_found = True
            break

    normalized_work_ratio = block_wu / HONEST_WU
    return block_wu, normalized_work_ratio, exploit_found

# Measure execution time
start_time = time.time()
block_wu, normalized_work_ratio, exploit_found = simulate_block_verification(SEED_START, SEED_END)
end_time = time.time()

# Ensure the script runs under 20 seconds
assert end_time - start_time < 20, "Execution time exceeded 20 seconds"

# Print the final JSON object
print(json.dumps({
    "shard_index": SHARD_INDEX,
    "seed_start": SEED_START,
    "seed_end": SEED_END,
    "block_wu": block_wu,
    "normalized_work_ratio": normalized_work_ratio,
    "exploit_found": exploit_found
}))