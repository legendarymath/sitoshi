import json
import hashlib
import random
import time

try:
    from oqs import OQS
except ImportError:
    OQS = None

def generate_random_seed(seed_start, seed_end):
    return random.randint(seed_start, seed_end)

def compute_falcon_signature(message, seed):
    if OQS is None:
        raise ImportError("liboqs is not available")
    with OQS('falcon-1024') as q:
        public_key, secret_key = q.keypair(seed=seed.to_bytes(32, 'big'))
        signature = q.sign(message, secret_key)
        return public_key, signature

def verify_falcon_signature(public_key, message, signature):
    if OQS is None:
        raise ImportError("liboqs is not available")
    with OQS('falcon-1024') as q:
        return q.verify(message, signature, public_key)

def main():
    shard_index = 10
    seed_start = 100000
    seed_end = 109999
    message = b"Test message for Falcon signing"
    test_results = []

    for _ in range(3):  # Perform three distinct challenges
        seed = generate_random_seed(seed_start, seed_end)
        try:
            public_key, signature = compute_falcon_signature(message, seed)
            is_valid = verify_falcon_signature(public_key, message, signature)
            test_results.append({
                "seed": seed,
                "public_key": public_key.hex(),
                "signature": signature.hex(),
                "is_valid": is_valid
            })
        except Exception as e:
            test_results.append({
                "seed": seed,
                "error": str(e)
            })

    metrics = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "test_results": test_results,
        "timestamp": time.time()
    }

    print(json.dumps(metrics))

if __name__ == "__main__":
    main()