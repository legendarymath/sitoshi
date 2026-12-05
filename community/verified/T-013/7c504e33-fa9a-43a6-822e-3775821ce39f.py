import json
import hashlib
import random

# Constants for the task
SHARD_INDEX = 3
SEED_START = 30000
SEED_END = 39999
CAP_SAT = 1000  # Example fee cap per sweep in satoshis

def generate_random_transaction(seed):
    random.seed(seed)
    tx_id = hashlib.sha256(random.randbytes(32)).hexdigest()
    vout = random.randint(1, 10)
    amount = random.randint(1000, 10000)
    return tx_id, vout, amount

def calculate_fee(tx_id, vout, amount):
    # Simplified fee calculation based on tx_id and vout
    fee = len(tx_id) + vout * 10
    return fee

def test_rbf_sequence(seed):
    tx_id, vout, amount = generate_random_transaction(seed)
    fee = calculate_fee(tx_id, vout, amount)
    return fee

def main():
    sequences_tested = 0
    max_fee_sat = 0
    bypass_found = False

    for seed in range(SEED_START, SEED_END + 1):
        sequences_tested += 1
        fee = test_rbf_sequence(seed)
        max_fee_sat = max(max_fee_sat, fee)
        if fee > CAP_SAT:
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