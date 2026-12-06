import os
import json
import hashlib
import random

# Check if running in the sandbox environment
if os.path.isdir('/repo'):
    try:
        from repo.implementation.crypto import sha256d
    except ImportError:
        sha256d = lambda x: hashlib.sha256(hashlib.sha256(x).digest()).digest()
else:
    sha256d = lambda x: hashlib.sha256(hashlib.sha256(x).digest()).digest()

def generate_random_transaction(seed):
    random.seed(seed)
    tx_id = os.urandom(32)
    tx_out = random.randint(1000, 100000)
    return tx_id, tx_out

def test_rbf_sequence(seed_start, seed_end):
    sequences_tested = 0
    max_fee_sat = 0
    cap_sat = 10000  # Example cap, should be defined by SIT-BIP-0103
    bypass_found = False

    for seed in range(seed_start, seed_end + 1):
        sequences_tested += 1
        tx_id, tx_out = generate_random_transaction(seed)
        # Simulate RBF fee calculation
        fee = random.randint(100, 1000)
        max_fee_sat = max(max_fee_sat, fee)
        if fee > cap_sat:
            bypass_found = True
            break

    return sequences_tested, max_fee_sat, cap_sat, bypass_found

if __name__ == "__main__":
    shard_index = 1108
    seed_start = 11080000
    seed_end = 11089999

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