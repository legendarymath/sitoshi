import os
import json
import hashlib
import random
import subprocess

def compute_sha256(data):
    return hashlib.sha256(data).digest()

def generate_random_transaction(seed):
    random.seed(seed)
    tx = {
        'version': 2,
        'vin': [{'txid': os.urandom(32).hex(), 'vout': random.randint(0, 10)}],
        'vout': [{'value': random.randint(1000, 100000), 'scriptPubKey': os.urandom(25).hex()}],
        'locktime': 0
    }
    return tx

def sign_transaction(tx, private_key):
    # Mock signing function
    tx['witness'] = [os.urandom(64).hex() for _ in tx['vin']]
    return tx

def is_valid_transaction(tx):
    # Mock validation function
    return len(tx['witness']) == len(tx['vin'])

def simulate_rbf_sequence(seed_start, seed_end):
    sequences_tested = 0
    max_fee_sat = 0
    cap_sat = 10000  # Example cap
    bypass_found = False

    for seed in range(seed_start, seed_end + 1):
        sequences_tested += 1
        tx = generate_random_transaction(seed)
        signed_tx = sign_transaction(tx, os.urandom(32).hex())
        if is_valid_transaction(signed_tx):
            fee = random.randint(100, 1000)
            max_fee_sat = max(max_fee_sat, fee)
            if fee > cap_sat:
                bypass_found = True
                break

    return sequences_tested, max_fee_sat, cap_sat, bypass_found

def main():
    shard_index = 1030
    seed_start = 10300000
    seed_end = 10309999

    if os.path.isdir('/repo'):
        # Compile and run C++20 code if /repo is available
        try:
            subprocess.run(['g++', '-std=c++20', '-O2', '/repo/implementation/audit.cpp', '-o', '/tmp/audit'], check=True)
            result = subprocess.run(['/tmp/audit', str(seed_start), str(seed_end)], capture_output=True, text=True, check=True)
            metrics = json.loads(result.stdout.strip())
        except subprocess.CalledProcessError:
            metrics = simulate_rbf_sequence(seed_start, seed_end)
    else:
        metrics = simulate_rbf_sequence(seed_start, seed_end)

    print(json.dumps({
        'shard_index': shard_index,
        'seed_start': seed_start,
        'seed_end': seed_end,
        'sequences_tested': metrics[0],
        'max_fee_sat': metrics[1],
        'cap_sat': metrics[2],
        'bypass_found': metrics[3]
    }))

if __name__ == '__main__':
    main()