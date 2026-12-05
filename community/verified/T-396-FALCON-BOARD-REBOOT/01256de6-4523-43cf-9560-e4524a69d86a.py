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

def sign_message(message, private_key):
    if oqs:
        signer = oqs.Signature("falcon-1024")
        signature = signer.sign(message, private_key)
        signer.free()
        return signature
    else:
        # Fallback to a dummy signature for demonstration purposes
        return hashlib.sha256(message).digest()

def verify_signature(message, signature, public_key):
    if oqs:
        verifier = oqs.Signature("falcon-1024")
        result = verifier.verify(message, signature, public_key)
        verifier.free()
        return result
    else:
        # Fallback to a dummy verification for demonstration purposes
        return hashlib.sha256(message).digest() == signature

def main():
    shard_index = 6
    seed_start = 60000
    seed_end = 69999
    test_results = []

    # Generate a dummy key pair for demonstration purposes
    if oqs:
        keypair = oqs.Signature("falcon-1024").keypair_generate()
        private_key = keypair.private_key
        public_key = keypair.public_key
    else:
        private_key = b'dummy_private_key'
        public_key = b'dummy_public_key'

    for seed in range(seed_start, seed_end + 1):
        message = generate_random_message(seed)
        signature = sign_message(message, private_key)
        is_valid = verify_signature(message, signature, public_key)
        test_results.append({
            "seed": seed,
            "message": message.hex(),
            "signature": signature.hex(),
            "is_valid": is_valid
        })

    metrics = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "total_tests": len(test_results),
        "valid_signatures": sum(1 for result in test_results if result["is_valid"]),
        "invalid_signatures": sum(1 for result in test_results if not result["is_valid"]),
        "oqs_available": oqs is not None
    }

    print(json.dumps(metrics))

if __name__ == "__main__":
    main()