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

def falcon_sign(message, seed):
    if OQS is None:
        raise ImportError("liboqs is not available")
    with OQS('falcon-1024') as q:
        public_key, secret_key = q.keypair(seed=seed.to_bytes(32, 'big'))
        signature = q.sign(message, secret_key)
        return public_key, signature

def verify_signature(public_key, message, signature):
    if OQS is None:
        raise ImportError("liboqs is not available")
    with OQS('falcon-1024') as q:
        return q.verify(message, signature, public_key)

def main():
    shard_index = 1
    seed_start = 10000
    seed_end = 19999
    message = b"Test message for Falcon signing"
    seeds = [generate_random_seed(seed_start, seed_end) for _ in range(3)]
    results = []

    for seed in seeds:
        try:
            public_key, signature = falcon_sign(message, seed)
            is_valid = verify_signature(public_key, message, signature)
            results.append({
                "seed": seed,
                "public_key": public_key.hex(),
                "signature": signature.hex(),
                "is_valid": is_valid
            })
        except Exception as e:
            results.append({
                "seed": seed,
                "error": str(e)
            })

    metrics = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "results": results,
        "all_valid": all(result.get("is_valid", False) for result in results)
    }

    print(json.dumps(metrics))

if __name__ == "__main__":
    start_time = time.time()
    main()
    end_time = time.time()
    assert end_time - start_time < 20, "Execution time exceeded 20 seconds"