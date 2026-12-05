import hashlib
import json
import time
import random

def compute_sha256(data):
    return hashlib.sha256(data).hexdigest()

def simulate_witness_commitment(seed):
    random.seed(seed)
    return ''.join(random.choices('0123456789abcdef', k=64)).encode()

def simulate_taproot_validation(seed):
    random.seed(seed)
    return random.choice([True, False])

def simulate_ml_dsa_44(seed):
    random.seed(seed)
    return random.choice([True, False])

def simulate_falcon_padded_512(seed):
    random.seed(seed)
    return random.choice([True, False])

def simulate_slh_dsa_128s(seed):
    random.seed(seed)
    return random.choice([True, False])

def main():
    shard_index = 17
    seed_start = 170000
    seed_end = 179999
    block_wu = 0
    honest_work_ratio = 0
    exploit_found = False

    start_time = time.time()
    for seed in range(seed_start, seed_end + 1):
        witness_commitment = simulate_witness_commitment(seed)
        taproot_valid = simulate_taproot_validation(seed)
        ml_dsa_44_valid = simulate_ml_dsa_44(seed)
        falcon_padded_512_valid = simulate_falcon_padded_512(seed)
        slh_dsa_128s_valid = simulate_slh_dsa_128s(seed)

        if taproot_valid and ml_dsa_44_valid and falcon_padded_512_valid and slh_dsa_128s_valid:
            block_wu += 1

    end_time = time.time()
    honest_work_time = end_time - start_time
    honest_work_wu = (seed_end - seed_start + 1) / honest_work_time
    if block_wu > 0:
        honest_work_ratio = block_wu / honest_work_wu

    if honest_work_ratio > 1.20:
        exploit_found = True

    result = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "block_wu": block_wu,
        "normalized_work_ratio": honest_work_ratio,
        "exploit_found": exploit_found
    }

    print(json.dumps(result))

if __name__ == "__main__":
    main()