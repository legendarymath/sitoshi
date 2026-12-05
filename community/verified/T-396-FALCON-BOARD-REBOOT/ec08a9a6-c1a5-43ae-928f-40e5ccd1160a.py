import json
import hashlib
import random
import time

try:
    import oqs
    OQS_AVAILABLE = True
except ImportError:
    OQS_AVAILABLE = False

def generate_random_message(seed):
    random.seed(seed)
    return bytes(random.getrandbits(8) for _ in range(32))

def sign_message(message, private_key):
    if not OQS_AVAILABLE:
        raise Exception("liboqs not available")
    with oqs.Signature('falcon-1024') as signer:
        signer.secret_key = private_key
        return signer.sign(message)

def verify_signature(message, signature, public_key):
    if not OQS_AVAILABLE:
        raise Exception("liboqs not available")
    with oqs.Signature('falcon-1024') as verifier:
        verifier.public_key = public_key
        return verifier.verify(message, signature)

def main(seed_start, seed_end, shard_index):
    results = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "total_signatures": 0,
        "valid_signatures": 0,
        "invalid_signatures": 0,
        "execution_time": 0.0
    }
    
    if not OQS_AVAILABLE:
        print(json.dumps(results))
        return

    with oqs.Signature('falcon-1024') as keypair:
        public_key = keypair.public_key
        private_key = keypair.secret_key

    start_time = time.time()
    for seed in range(seed_start, seed_end + 1):
        message = generate_random_message(seed)
        try:
            signature = sign_message(message, private_key)
            results["total_signatures"] += 1
            if verify_signature(message, signature, public_key):
                results["valid_signatures"] += 1
            else:
                results["invalid_signatures"] += 1
        except Exception as e:
            results["invalid_signatures"] += 1
            print(f"Error signing message with seed {seed}: {e}", file=sys.stderr)

    results["execution_time"] = time.time() - start_time
    print(json.dumps(results))

if __name__ == "__main__":
    main(40000, 49999, 4)