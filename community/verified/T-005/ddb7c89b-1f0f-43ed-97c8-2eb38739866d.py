import json
import hashlib
import time
import random

def compute_sha256(data):
    return hashlib.sha256(data).digest()

def simulate_ml_dsa_44():
    # Simulate ML-DSA-44 verification work
    return random.randint(100, 200)

def simulate_falcon_padded_512():
    # Simulate Falcon-padded-512 verification work
    return random.randint(150, 250)

def simulate_slh_dsa_128s():
    # Simulate SLH-DSA-128s verification work
    return random.randint(50, 100)

def simulate_classical_taproot():
    # Simulate classical Taproot verification work
    return random.randint(200, 300)

def simulate_block_verification(seed):
    random.seed(seed)
    ml_dsa_44_work = simulate_ml_dsa_44()
    falcon_padded_512_work = simulate_falcon_padded_512()
    slh_dsa_128s_work = simulate_slh_dsa_128s()
    classical_taproot_work = simulate_classical_taproot()
    total_work_units = ml_dsa_44_work + falcon_padded_512_work + slh_dsa_128s_work + classical_taproot_work
    return total_work_units

def main():
    shard_index = 21
    seed_start = 210000
    seed_end = 219999
    total_honest_work = 0
    total_exploit_work = 0
    exploit_found = False

    for seed in range(seed_start, seed_end + 1):
        work_units = simulate_block_verification(seed)
        total_honest_work += work_units
        if work_units > 1.20 * (simulate_ml_dsa_44() + simulate_falcon_padded_512() + simulate_slh_dsa_128s() + simulate_classical_taproot()):
            total_exploit_work += work_units
            exploit_found = True

    normalized_work_ratio = total_exploit_work / total_honest_work if total_honest_work > 0 else 0

    result = {
        "block_wu": total_honest_work,
        "normalized_work_ratio": normalized_work_ratio,
        "exploit_found": exploit_found,
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end
    }

    print(json.dumps(result))

if __name__ == "__main__":
    main()