import json
import hashlib
import random
import time

try:
    import oqs
except ImportError:
    oqs = None

def generate_random_message(seed):
    random.seed(seed)
    return bytes(random.getrandbits(8) for _ in range(32))

def sign_message(message, keypair):
    if oqs:
        signer = oqs.Signature('falcon-1024')
        signature = signer.sign(message)
        return signature
    else:
        raise Exception("liboqs is not available")

def verify_signature(message, signature, public_key):
    if oqs:
        verifier = oqs.Signature('falcon-1024')
        return verifier.verify(message, signature, public_key)
    else:
        raise Exception("liboqs is not available")

def main():
    shard_index = 5
    seed_start = 50000
    seed_end = 59999
    num_trials = 3
    results = []

    if not oqs:
        print(json.dumps({"error": "liboqs is not available", "shard_index": shard_index, "seed_start": seed_start, "seed_end": seed_end}))
        return

    keypair = oqs.Signature('falcon-1024').generate_keypair()

    for seed in range(seed_start, seed_end + 1):
        message = generate_random_message(seed)
        signature = sign_message(message, keypair)
        is_valid = verify_signature(message, signature, keypair.public_key)

        results.append({
            "seed": seed,
            "message": message.hex(),
            "signature": signature.hex(),
            "is_valid": is_valid
        })

        if len(results) >= num_trials:
            break

    final_results = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "num_trials": num_trials,
        "results": results
    }

    print(json.dumps(final_results))

if __name__ == "__main__":
    start_time = time.time()
    main()
    end_time = time.time()
    assert end_time - start_time < 20, "Execution time exceeded 20 seconds"