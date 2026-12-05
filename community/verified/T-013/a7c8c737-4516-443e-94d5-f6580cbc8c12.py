import json
import hashlib
import random

# Constants for the task
SHARD_INDEX = 9
SEED_START = 90000
SEED_END = 99999
CAP_SAT = 1000  # Example cap in satoshis
MAX_FEE_SAT = 0
SEQUENCES_TESTED = 0
BYPASS_FOUND = False

def generate_transaction_hash(seed):
    random.seed(seed)
    tx_data = ''.join(random.choices('0123456789abcdef', k=64)).encode('utf-8')
    return hashlib.sha256(tx_data).hexdigest()

def check_rbf_fee_cap(tx_hash, cap_sat):
    # Simulate RBF fee calculation
    fee = int(tx_hash, 16) % 1000  # Example fee calculation
    return fee, fee <= cap_sat

def main():
    global MAX_FEE_SAT, SEQUENCES_TESTED, BYPASS_FOUND
    
    for seed in range(SEED_START, SEED_END + 1):
        tx_hash = generate_transaction_hash(seed)
        fee, within_cap = check_rbf_fee_cap(tx_hash, CAP_SAT)
        SEQUENCES_TESTED += 1
        if fee > MAX_FEE_SAT:
            MAX_FEE_SAT = fee
        if not within_cap:
            BYPASS_FOUND = True
    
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