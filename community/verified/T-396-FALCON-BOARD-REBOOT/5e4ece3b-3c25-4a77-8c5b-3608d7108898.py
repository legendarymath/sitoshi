import json
import hashlib
import random
import time
import os

try:
    import oqs
except ImportError:
    oqs = None

def generate_random_seed(seed_start, seed_end):
    return random.randint(seed_start, seed_end)

def compute_falcon_signature(message, seed):
    if oqs is None:
        raise ImportError("liboqs is not available")
    with oqs.Signature("Falcon-1024") as signer:
        signer.secret_key = os.urandom(signer.secret_key_length)
        signature = signer.sign(message)
    return signature

def hash_message(message):
    return hashlib.sha256(message).hexdigest()

def main():
    shard_index = 11
    seed_start = 110000
    seed_end = 119999
    trials = 3
    results = []

    for _ in range(trials):
        seed = generate_random_seed(seed_start, seed_end)
        random.seed(seed)
        message = os.urandom(32)  # Random 32-byte message
        try:
            signature = compute_falcon_signature(message, seed)
            message_hash = hash_message(message)
            results.append({
                "seed": seed,
                "message": message_hash,
                "signature": signature.hex()
            })
        except ImportError as e:
            results.append({
                "seed": seed,
                "message": hash_message(message),
                "signature": None,
                "error": str(e)
            })

    final_metrics = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "trials": trials,
        "results": results
    }

    print(json.dumps(final_metrics))

if __name__ == "__main__":
    start_time = time.time()
    main()
    end_time = time.time()
    assert end_time - start_time < 20, "Execution time exceeded 20 seconds"