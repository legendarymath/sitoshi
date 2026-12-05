import json
import hashlib
import random
import time

try:
    import oqs
except ImportError:
    oqs = None

def generate_test_vector(seed):
    random.seed(seed)
    message = bytes(random.getrandbits(8) for _ in range(32))
    return message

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
    shard_index = 3
    seed_start = 30000
    seed_end = 39999
    results = []

    if oqs:
        keypair = oqs.KeyEncapsulation('falcon-1024')
        public_key = keypair.public_key

        for seed in range(seed_start, seed_end + 1):
            message = generate_test_vector(seed)
            signature = sign_message(message, keypair)
            is_valid = verify_signature(message, signature, public_key)
            results.append({
                "seed": seed,
                "message": message.hex(),
                "signature": signature.hex(),
                "is_valid": is_valid
            })

    metrics = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "total_tests": len(results),
        "all_valid": all(result["is_valid"] for result in results),
        "timestamp": time.time()
    }

    print(json.dumps(metrics))

if __name__ == "__main__":
    main()