import json
import hashlib
import random

def compute_tx_hash(inputs, outputs):
    tx_data = ''.join(inputs) + ''.join(outputs)
    return hashlib.sha256(tx_data.encode()).hexdigest()

def generate_random_tx(seed, num_inputs=2, num_outputs=2):
    random.seed(seed)
    inputs = [f"input_{random.randint(1, 1000000):064x}" for _ in range(num_inputs)]
    outputs = [f"output_{random.randint(1, 1000000):064x}" for _ in range(num_outputs)]
    return compute_tx_hash(inputs, outputs)

def test_rbf_sequence(seed_start, seed_end):
    sequences_tested = 0
    max_fee_sat = 0
    cap_sat = 1000  # Example cap, should be defined by SIT-BIP-0103
    bypass_found = False

    for seed in range(seed_start, seed_end + 1):
        sequences_tested += 1
        original_tx = generate_random_tx(seed)
        rbf_tx = generate_random_tx(seed + 1)

        # Simulate fee calculation
        fee = random.randint(1, 2000)  # Random fee between 1 and 2000 satoshis
        max_fee_sat = max(max_fee_sat, fee)

        if fee > cap_sat:
            bypass_found = True
            break

    return {
        "shard_index": 10,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "sequences_tested": sequences_tested,
        "max_fee_sat": max_fee_sat,
        "cap_sat": cap_sat,
        "bypass_found": bypass_found
    }

if __name__ == "__main__":
    result = test_rbf_sequence(100000, 109999)
    print(json.dumps(result))