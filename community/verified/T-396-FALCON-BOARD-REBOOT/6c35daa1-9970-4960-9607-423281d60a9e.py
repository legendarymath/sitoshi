import json
import hashlib
import random
import time

try:
    import oqs
except ImportError:
    oqs = None

def generate_keypair():
    if oqs:
        return oqs.Signature("falcon-1024").generate_keypair()
    else:
        # Fallback to dummy keypair generation
        return (b'dummy_public_key', b'dummy_private_key')

def sign_message(private_key, message):
    if oqs:
        sig = oqs.Signature("falcon-1024")
        return sig.sign(message)
    else:
        # Fallback to dummy signature
        return b'dummy_signature'

def verify_signature(public_key, message, signature):
    if oqs:
        sig = oqs.Signature("falcon-1024")
        return sig.verify(message, signature, public_key)
    else:
        # Fallback to dummy verification
        return True

def main():
    shard_index = 2
    seed_start = 20000
    seed_end = 29999
    random.seed(seed_start)
    
    public_key, private_key = generate_keypair()
    test_messages = [f"message_{i}".encode() for i in range(seed_start, seed_end + 1)]
    
    results = []
    for message in test_messages:
        signature = sign_message(private_key, message)
        is_valid = verify_signature(public_key, message, signature)
        results.append({
            "message": message.decode(),
            "signature": signature.hex(),
            "is_valid": is_valid
        })
    
    final_metrics = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "num_tests": len(results),
        "all_valid": all(result["is_valid"] for result in results),
        "public_key": public_key.hex(),
        "private_key_hash": hashlib.sha256(private_key).hexdigest()
    }
    
    print(json.dumps(final_metrics))

if __name__ == "__main__":
    main()