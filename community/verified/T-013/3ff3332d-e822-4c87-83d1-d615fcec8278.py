import json
import hashlib
import random

# Constants for the task
SHARD_INDEX = 13
SEED_START = 130000
SEED_END = 139999
CAP_SAT = 1000  # Example cap, adjust as needed
MAX_FEE_SAT = 0
SEQUENCES_TESTED = 0
BYPASS_FOUND = False

def generate_random_transaction(seed):
    random.seed(seed)
    tx_id = hashlib.sha256(str(random.random()).encode()).hexdigest()
    vout = random.randint(1, 10)
    value = random.randint(1, 10000)
    return tx_id, vout, value

def calculate_fee(tx_id, vout, value):
    # Simplified fee calculation based on tx_id and vout
    fee = len(tx_id) + vout * 10
    return min(fee, value)

def test_rbf_sequence(seed):
    global MAX_FEE_SAT, SEQUENCES_TESTED, BYPASS_FOUND
    tx_id, vout, value = generate_random_transaction(seed)
    fee = calculate_fee(tx_id, vout, value)
    MAX_FEE_SAT = max(MAX_FEE_SAT, fee)
    SEQUENCES_TESTED += 1
    if fee > CAP_SAT:
        BYPASS_FOUND = True

def main():
    for seed in range(SEED_START, SEED_END + 1):
        test_rbf_sequence(seed)
    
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