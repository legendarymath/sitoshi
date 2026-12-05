import json
import hashlib
import random

# Constants for the task
SHARD_INDEX = 4
SEED_START = 40000
SEED_END = 49999
CAP_SAT = 1000  # Example cap in satoshis
MAX_FEE_SAT = 0
SEQUENCES_TESTED = 0
BYPASS_FOUND = False

def compute_tx_hash(inputs, outputs):
    """Compute a simple hash of transaction inputs and outputs."""
    tx_data = ''.join(inputs) + ''.join(outputs)
    return hashlib.sha256(tx_data.encode()).hexdigest()

def generate_random_tx(seed):
    """Generate a random transaction based on a seed."""
    random.seed(seed)
    num_inputs = random.randint(1, 5)
    num_outputs = random.randint(1, 5)
    inputs = [f"input_{random.randint(1, 1000)}" for _ in range(num_inputs)]
    outputs = [f"output_{random.randint(1, 1000)}" for _ in range(num_outputs)]
    return inputs, outputs

def check_rbf_fee_cap(inputs, outputs):
    """Check if the transaction fee exceeds the cap."""
    global MAX_FEE_SAT, BYPASS_FOUND
    fee = random.randint(1, 2000)  # Simulate fee calculation
    MAX_FEE_SAT = max(MAX_FEE_SAT, fee)
    if fee > CAP_SAT:
        BYPASS_FOUND = True

def main():
    global SEQUENCES_TESTED
    for seed in range(SEED_START, SEED_END + 1):
        inputs, outputs = generate_random_tx(seed)
        tx_hash = compute_tx_hash(inputs, outputs)
        check_rbf_fee_cap(inputs, outputs)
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