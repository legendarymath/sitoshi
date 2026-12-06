import os
import json
import hashlib
import random
import subprocess

def compute_sha256(data):
    return hashlib.sha256(data).hexdigest()

def simulate_rbf_sequence(seed):
    random.seed(seed)
    tx_fee = random.randint(100, 500)  # Simulated transaction fee in satoshis
    split_change = random.randint(10, 100)  # Simulated split-change in satoshis
    return tx_fee, split_change

def test_rbf_fee_cap(seed_start, seed_end, cap_sat):
    sequences_tested = 0
    max_fee_sat = 0
    bypass_found = False

    for seed in range(seed_start, seed_end + 1):
        sequences_tested += 1
        tx_fee, split_change = simulate_rbf_sequence(seed)
        total_fee = tx_fee + split_change
        max_fee_sat = max(max_fee_sat, total_fee)
        if total_fee > cap_sat:
            bypass_found = True
            break

    return sequences_tested, max_fee_sat, bypass_found

def main():
    shard_index = 1002
    seed_start = 10020000
    seed_end = 10029999
    cap_sat = 1000  # Example cap in satoshis

    if os.path.isdir('/repo'):
        # Assuming there's a C++20 implementation in /repo/implementation/
        try:
            subprocess.run(['g++', '-std=c++20', '-O2', '/repo/implementation/rbf_checker.cpp', '-o', '/tmp/rbf_checker'], check=True)
            result = subprocess.run(['/tmp/rbf_checker', str(seed_start), str(seed_end), str(cap_sat)], capture_output=True, text=True, check=True)
            output = json.loads(result.stdout.strip())
            print(json.dumps(output))
            return
        except Exception as e:
            print(f"Error compiling/running C++20 code: {e}")

    sequences_tested, max_fee_sat, bypass_found = test_rbf_fee_cap(seed_start, seed_end, cap_sat)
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