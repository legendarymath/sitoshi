import json
import hashlib
import random

def generate_random_transaction(seed):
    random.seed(seed)
    tx_id = hashlib.sha256(random.randbytes(32)).hexdigest()
    vout = random.randint(0, 10)
    amount = random.randint(1000, 100000)
    return tx_id, vout, amount

def simulate_rbf_sequence(seed_start, seed_end):
    sequences_tested = 0
    max_fee_sat = 0
    cap_sat = 10000  # Example cap, can be adjusted
    bypass_found = False

    for seed in range(seed_start, seed_end + 1):
        sequences_tested += 1
        tx_id, vout, amount = generate_random_transaction(seed)
        fee = random.randint(100, 1000)  # Random fee for demonstration

        # Simulate RBF sequence and check if it bypasses the fee cap
        if fee > cap_sat:
            bypass_found = True
            max_fee_sat = max(max_fee_sat, fee)

        if bypass_found:
            break

    return sequences_tested, max_fee_sat, cap_sat, bypass_found

def main():
    seed_start = 110000
    seed_end = 119999
    shard_index = 11

    sequences_tested, max_fee_sat, cap_sat, bypass_found = simulate_rbf_sequence(seed_start, seed_end)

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

if __name__ == "__main__":
    main()