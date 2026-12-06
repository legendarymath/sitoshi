import os
import json
import hashlib
import time
import subprocess

def compute_hash(data):
    return hashlib.sha256(data).hexdigest()

def verify_ml_dsa_44(signature, message, public_key):
    # Mock implementation for demonstration; replace with real /repo/implementation/ml_dsa_44
    return True

def verify_falcon_padded_512(signature, message, public_key):
    # Mock implementation for demonstration; replace with real /repo/implementation/falcon_padded_512
    return True

def verify_slh_dsa_128s(signature, message, public_key):
    # Mock implementation for demonstration; replace with real /repo/implementation/slh_dsa_128s
    return True

def verify_taproot(signature, message, public_key):
    # Mock implementation for demonstration; replace with real /repo/implementation/taproot
    return True

def generate_block(seed):
    # Generate a block with mixed-scheme transactions
    block = {
        "transactions": [
            {"type": "ML-DSA-44", "signature": "sig1", "message": "msg1", "public_key": "pk1"},
            {"type": "Falcon-padded-512", "signature": "sig2", "message": "msg2", "public_key": "pk2"},
            {"type": "SLH-DSA-128s", "signature": "sig3", "message": "msg3", "public_key": "pk3"},
            {"type": "Taproot", "signature": "sig4", "message": "msg4", "public_key": "pk4"}
        ]
    }
    return block

def verify_block(block):
    for tx in block["transactions"]:
        if tx["type"] == "ML-DSA-44":
            if not verify_ml_dsa_44(tx["signature"], tx["message"], tx["public_key"]):
                return False
        elif tx["type"] == "Falcon-padded-512":
            if not verify_falcon_padded_512(tx["signature"], tx["message"], tx["public_key"]):
                return False
        elif tx["type"] == "SLH-DSA-128s":
            if not verify_slh_dsa_128s(tx["signature"], tx["message"], tx["public_key"]):
                return False
        elif tx["type"] == "Taproot":
            if not verify_taproot(tx["signature"], tx["message"], tx["public_key"]):
                return False
    return True

def main():
    seed_start = 5000000
    seed_end = 5009999
    shard_index = 500
    block_wu = 0
    exploit_found = False
    total_time = 0

    for seed in range(seed_start, seed_end + 1):
        start_time = time.time()
        block = generate_block(seed)
        if verify_block(block):
            block_wu += 1
        end_time = time.time()
        total_time += (end_time - start_time)

    honest_work_ratio = block_wu / (seed_end - seed_start + 1) if seed_end - seed_start + 1 > 0 else 0

    if honest_work_ratio > 1.20:
        exploit_found = True

    result = {
        "block_wu": block_wu,
        "normalized_work_ratio": honest_work_ratio,
        "exploit_found": exploit_found,
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end
    }

    print(json.dumps(result))

if __name__ == "__main__":
    main()