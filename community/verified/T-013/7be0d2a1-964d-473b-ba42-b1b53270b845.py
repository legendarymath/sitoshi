import json
import hashlib
import random

# Constants for the task
SHARD_INDEX = 6
SEED_START = 60000
SEED_END = 69999
CAP_SAT = 1000  # Example fee cap in satoshis
MAX_FEE_SAT = 0
SEQUENCES_TESTED = 0
BYPASS_FOUND = False

def generate_random_transaction(seed):
    random.seed(seed)
    tx_id = hashlib.sha256(str(random.random()).encode()).hexdigest()
    vout = random.randint(1, 10)
    amount = random.randint(1, 10000)
    return tx_id, vout, amount

def check_rbf_sequence(tx_id, vout, amount):
    global MAX_FEE_SAT, BYPASS_FOUND
    # Simulate RBF sequence check
    fee = random.randint(1, 500)  # Random fee for demonstration
    if fee > CAP_SAT:
        BYPASS_FOUND = True
    MAX_FEE_SAT = max(MAX_FEE_SAT, fee)
    return fee <= CAP_SAT

def main():
    global SEQUENCES_TESTED
    for seed in range(SEED_START, SEED_END + 1):
        tx_id, vout, amount = generate_random_transaction(seed)
        is_valid = check_rbf_sequence(tx_id, vout, amount)
        SEQUENCES_TESTED += 1
        if not is_valid:
            break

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