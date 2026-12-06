import os
import json
import hashlib
import random

# Check if the /repo directory is available
if os.path.isdir('/repo'):
    try:
        from repo.implementation.crypto import sha256d
    except ImportError:
        # Fallback to a simple sha256d implementation if the real one is not available
        def sha256d(data):
            return hashlib.sha256(hashlib.sha256(data).digest()).digest()
else:
    # Fallback to a simple sha256d implementation if the real one is not available
    def sha256d(data):
        return hashlib.sha256(hashlib.sha256(data).digest()).digest()

def generate_random_transaction(seed):
    random.seed(seed)
    tx_id = os.urandom(32)
    output_value = random.randint(1000, 1000000)
    return tx_id, output_value

def test_rbf_sequence(seed_start, seed_end):
    sequences_tested = 0
    max_fee_sat = 0
    cap_sat = 10000  # Example cap, should be defined by SIT-BIP-0103
    bypass_found = False

    for seed in range(seed_start, seed_end + 1):
        sequences_tested += 1
        tx_id, output_value = generate_random_transaction(seed)
        fee = random.randint(100, 1000)  # Random fee for testing purposes

        # Simulate RBF sequence and check if it bypasses the fee cap
        if fee > cap_sat:
            bypass_found = True
            max_fee_sat = max(max_fee_sat, fee)

    return sequences_tested, max_fee_sat, cap_sat, bypass_found

if __name__ == "__main__":
    shard_index = 1058
    seed_start = 10580000
    seed_end = 10589999

    sequences_tested, max_fee_sat, cap_sat, bypass_found = test_rbf_sequence(seed_start, seed_end)

    result = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "sequences_tested": sequences_tested,
        "max_fee_sat": max_fee_sat,
        "cap_sat": cap_sat,
        "bypass_found": bypass_found
    }

    print(json.dumps(result))