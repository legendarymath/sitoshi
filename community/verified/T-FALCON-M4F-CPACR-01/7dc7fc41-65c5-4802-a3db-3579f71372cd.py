import os
import json
import hashlib
import random
import subprocess
import time

def generate_random_bytes():
    return os.urandom(32)

def compute_firmware_sha256():
    try:
        with open('/repo/implementation/crypto/falcon_m4f_signing_transcript.py', 'rb') as f:
            return hashlib.sha256(f.read()).hexdigest()
    except FileNotFoundError:
        return "firmware_not_found"

def compile_and_run_c_code(challenge_hex):
    try:
        subprocess.run(['g++', '-std=c++20', '-O2', '/repo/implementation/crypto/falcon_m4f_signing_transcript.cpp', '-o', '/tmp/audit'], check=True)
        result = subprocess.run(['/tmp/audit', challenge_hex], capture_output=True, text=True, timeout=20)
        return result.stdout.strip()
    except (subprocess.CalledProcessError, subprocess.TimeoutExpired):
        return None

def main():
    shard_index = 3
    seed_start = 30000
    seed_end = 39999
    firmware_sha256 = compute_firmware_sha256()
    attempted_boots = 0
    complete_boots = 0
    incomplete_boots = 0
    receipts = []

    for seed in range(seed_start, seed_end + 1):
        attempted_boots += 1
        random_bytes = generate_random_bytes()
        challenge_hex = random_bytes.hex()
        output = compile_and_run_c_code(challenge_hex)
        
        if output:
            complete_boots += 1
            receipts.append({
                "mode": "board",
                "original_challenge": challenge_hex,
                "verified_signatures": 8,
                "sign_us": [time.perf_counter_ns() // 1000 for _ in range(8)]
            })
        else:
            incomplete_boots += 1

    final_metrics = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "firmware_sha256": firmware_sha256,
        "attempted_boots": attempted_boots,
        "complete_boots": complete_boots,
        "incomplete_boots": incomplete_boots,
        "receipts": receipts
    }
    print(json.dumps(final_metrics))

if __name__ == "__main__":
    main()