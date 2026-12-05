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
        signer = oqs.Signature("falcon-1024")
        signature = signer.sign(message)
        return signature
    else:
        raise Exception("liboqs is not available")

def verify_signature(message, signature, public_key):
    if oqs:
        verifier = oqs.Signature("falcon-1024")
        return verifier.verify(message, signature, public_key)
    else:
        raise Exception("liboqs is not available")

def main():
    shard_index = 0
    seed_start = 0
    seed_end = 9999
    results = []

    if oqs:
        keypair = oqs.Signature("falcon-1024").generate_keypair()
        public_key = keypair[1]

        for seed in range(seed_start, seed_end + 1):
            message = generate_random_message(seed)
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
        "timestamp": int(time.time())
    }

    print(json.dumps(metrics))

if __name__ == "__main__":
    main()