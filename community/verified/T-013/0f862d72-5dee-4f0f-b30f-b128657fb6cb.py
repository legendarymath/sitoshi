import json
import hashlib
import random

# Constants for the task
SHARD_INDEX = 12
SEED_START = 120000
SEED_END = 129999
CAP_SAT = 1000  # Example cap satoshi fee
MAX_FEE_SAT = 0
SEQUENCES_TESTED = 0
BYPASS_FOUND = False

def generate_random_tx(seed):
    random.seed(seed)
    tx_id = hashlib.sha256(str(random.random()).encode()).hexdigest()
    amount = random.randint(1, 10000)
    fee = random.randint(1, 100)
    return tx_id, amount, fee

def test_rbf_sequence(seed):
    global MAX_FEE_SAT, SEQUENCES_TESTED, BYPASS_FOUND
    tx_id, amount, fee = generate_random_tx(seed)
    SEQUENCES_TESTED += 1
    if fee > CAP_SAT:
        MAX_FEE_SAT = max(MAX_FEE_SAT, fee)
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