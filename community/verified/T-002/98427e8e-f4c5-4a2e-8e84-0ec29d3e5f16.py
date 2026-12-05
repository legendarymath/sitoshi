import json
import random
import hashlib
from binascii import hexlify

# Constants for the task
SHARD_INDEX = 204
SEED_START = 2040000
SEED_END = 2049999
MAX_INPUT_WEIGHT = 400
ALG_ID_SIZE = 2
KEY_ID_SIZE = 32

def generate_random_tapscript(seed):
    random.seed(seed)
    num_ops = random.randint(1, 10)
    tapscript = []
    for _ in range(num_ops):
        op_code = random.choice([0x00, 0x51, 0x52, 0x6a])  # Example opcodes
        if op_code == 0x6a:  # OP_RETURN
            push_data = random.randbytes(random.randint(1, 75))
            tapscript.append(op_code.to_bytes(1, 'big') + push_data)
        else:
            tapscript.append(op_code.to_bytes(1, 'big'))
    return b''.join(tapscript)

def generate_random_witness_frame(seed):
    random.seed(seed)
    num_items = random.randint(1, 5)
    witness_items = []
    for _ in range(num_items):
        item_size = random.randint(1, 100)
        witness_items.append(random.randbytes(item_size))
    return witness_items

def calculate_weight(tapscript, witness_items):
    tapscript_weight = len(tapscript) * 4
    witness_weight = sum(len(item) for item in witness_items)
    return tapscript_weight, witness_weight

def check_pq_weight_accounting(tapscript, witness_items):
    tapscript_weight, witness_weight = calculate_weight(tapscript, witness_items)
    total_weight = max(tapscript_weight, witness_weight)
    for item in witness_items:
        if len(item) >= ALG_ID_SIZE + KEY_ID_SIZE:
            alg_id = item[:ALG_ID_SIZE]
            key_id = item[ALG_ID_SIZE:ALG_ID_SIZE + KEY_ID_SIZE]
            literal_push = alg_id + key_id
            total_weight += len(literal_push)
    return total_weight

def main():
    seeds_tested = 0
    violations_found = 0
    max_ratio = 0.0

    for seed in range(SEED_START, SEED_END + 1):
        seeds_tested += 1
        tapscript = generate_random_tapscript(seed)
        witness_items = generate_random_witness_frame(seed)
        total_weight = check_pq_weight_accounting(tapscript, witness_items)
        expected_weight = MAX_INPUT_WEIGHT  # Placeholder for expected weight logic
        if total_weight < expected_weight:
            violations_found += 1
        ratio = total_weight / expected_weight if expected_weight > 0 else 0
        max_ratio = max(max_ratio, ratio)

    result = {
        "shard_index": SHARD_INDEX,
        "seed_start": SEED_START,
        "seed_end": SEED_END,
        "seeds_tested": seeds_tested,
        "violations_found": violations_found,
        "max_ratio": max_ratio
    }
    print(json.dumps(result))

if __name__ == "__main__":
    main()