import json
import hashlib
import random

# Constants for the task
SHARD_INDEX = 5
SEED_START = 50000
SEED_END = 59999
CAP_SAT = 1000  # Example cap in satoshis
MAX_FEE_SAT = 0
SEQUENCES_TESTED = 0
BYPASS_FOUND = False

def generate_random_tx(seed):
    random.seed(seed)
    tx_id = hashlib.sha256(str(random.random()).encode()).hexdigest()
    vout = random.randint(1, 10)
    amount = random.randint(1, 10000)
    return tx_id, vout, amount

def calculate_fee(tx_id, vout):
    # Simplified fee calculation based on tx_id and vout
    fee = (int(tx_id, 16) % 1000) + vout
    return fee

def test_rbf_sequence(seed):
    global MAX_FEE_SAT, BYPASS_FOUND
    tx_id, vout, amount = generate_random_tx(seed)
    fee = calculate_fee(tx_id, vout)
    if fee > MAX_FEE_SAT:
        MAX_FEE_SAT = fee
    if fee > CAP_SAT:
        BYPASS_FOUND = True

def main():
    global SEQUENCES_TESTED
    for seed in range(SEED_START, SEED_END + 1):
        test_rbf_sequence(seed)
        SEQUENCES_TESTED += 1

    result = {
        "shard_index": SHARD_INDEX,
        "seed_start": SEED_START,
        "seed_end": SEED_END,
        "sequences_tested": SEQUENCES_TESTED,
        "max_fee_sat": MAX_FEE_SAT,
        "cap_sat": CAP_SAT,
        "bypass_found": BYPASS_FOUND
    }
    print(json.dumps(result))

if __name__ == "__main__":
    main()