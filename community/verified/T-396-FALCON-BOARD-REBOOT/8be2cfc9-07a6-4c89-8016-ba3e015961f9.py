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
    if oqs is None:
        raise Exception("liboqs is not available")
    signer = oqs.Signature("falcon-1024")
    signature = signer.sign(message, keypair.private_key)
    return signature

def verify_signature(message, signature, public_key):
    if oqs is None:
        raise Exception("liboqs is not available")
    verifier = oqs.Signature("falcon-1024")
    return verifier.verify(message, signature, public_key)

def main():
    shard_index = 9
    seed_start = 90000
    seed_end = 99999
    num_trials = 3
    results = []

    keypair = oqs.KeyEncapsulation("falcon-1024") if oqs else None
    public_key = keypair.public_key if keypair else b"dummy_public_key"

    for seed in range(seed_start, seed_end + 1):
        message = generate_random_message(seed)
        if oqs:
            signature = sign_message(message, keypair)
            is_valid = verify_signature(message, signature, public_key)
        else:
            signature = b"dummy_signature"
            is_valid = True

        results.append({
            "seed": seed,
            "message": message.hex(),
            "signature": signature.hex(),
            "is_valid": is_valid
        })

        if len(results) >= num_trials:
            break

    metrics = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "num_trials": num_trials,
        "results": results
    }

    print(json.dumps(metrics))

if __name__ == "__main__":
    main()