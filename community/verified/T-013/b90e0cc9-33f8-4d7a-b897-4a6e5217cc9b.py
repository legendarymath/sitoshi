import hashlib
import json
import random

# Constants for the task
SHARD_INDEX = 8
SEED_START = 80000
SEED_END = 89999
CAP_SAT = 1000  # Example fee cap per sweep in satoshis

def generate_random_tx(seed):
    random.seed(seed)
    tx_id = hashlib.sha256(random.randbytes(32)).hexdigest()
    vout = random.randint(1, 10)
    amount = random.randint(1000, 100000)
    return tx_id, vout, amount

def calculate_fee(tx_id, vout, amount):
    # Simplified fee calculation based on tx_id and vout
    fee = len(tx_id) + vout * 10
    return min(fee, amount)

def test_rbf_sequence(seed):
    tx_id, vout, amount = generate_random_tx(seed)
    initial_fee = calculate_fee(tx_id, vout, amount)
    max_fee = initial_fee
    for _ in range(10):  # Simulate 10 RBF attempts
        new_fee = calculate_fee(tx_id, vout, amount)
        max_fee = max(max_fee, new_fee)
        if max_fee > CAP_SAT:
            return max_fee, True
    return max_fee, False

def main():
    sequences_tested = 0
    max_fee_sat = 0
    bypass_found = False

    for seed in range(SEED_START, SEED_END + 1):
        sequences_tested += 1
        current_max_fee, current_bypass = test_rbf_sequence(seed)
        max_fee_sat = max(max_fee_sat, current_max_fee)
        if current_bypass:
            bypass_found = True

    result = {
        "shard_index": SHARD_INDEX,
        "seed_start": SEED_START,
        "seed_end": SEED_END,
        "sequences_tested": sequences_tested,
        "max_fee_sat": max_fee_sat,
        "cap_sat": CAP_SAT,
        "bypass_found": bypass_found
    }
    print(json.dumps(result))

if __name__ == "__main__":
    main()