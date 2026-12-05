import json
import random
import hashlib

# Constants for the task
SHARD_INDEX = 11
SEED_START = 110000
SEED_END = 119999
MAX_INPUT_WEIGHT = 400
MAX_ADJACENT_LITERAL_SIZE = 50

# Placeholder for post-quantum algorithms, using SHA256 as a stand-in
def pq_hash(data):
    try:
        from oqs import OQS
        pq = OQS('Dilithium2')
        return pq.hash(data)
    except ImportError:
        return hashlib.sha256(data).digest()

def generate_random_tapscript(seed):
    random.seed(seed)
    num_ops = random.randint(1, 10)
    tapscript = []
    for _ in range(num_ops):
        op_type = random.choice(['push', 'op'])
        if op_type == 'push':
            data_size = random.randint(1, MAX_ADJACENT_LITERAL_SIZE)
            data = bytes(random.getrandbits(8) for _ in range(data_size))
            tapscript.append(('push', data))
        else:
            tapscript.append(('op', random.choice(['OP_TRUE', 'OP_FALSE', 'OP_ADD'])))
    return tapscript

def calculate_witness_weight(witness):
    return sum(len(item) for item in witness)

def check_tapscript_weight(tapscript, witness):
    input_weight = MAX_INPUT_WEIGHT
    witness_weight = calculate_witness_weight(witness)
    literal_weights = sum(len(data) for op, data in tapscript if op == 'push')
    calculated_weight = max(input_weight, witness_weight) + literal_weights
    return calculated_weight

def main():
    seeds_tested = 0
    violations_found = 0
    max_ratio = 0.0

    for seed in range(SEED_START, SEED_END + 1):
        seeds_tested += 1
        tapscript = generate_random_tapscript(seed)
        witness = [pq_hash(b'random_witness_data') for _ in range(random.randint(1, 5))]
        calculated_weight = check_tapscript_weight(tapscript, witness)
        expected_weight = random.randint(1, 1000)  # Simulate expected weight from consensus rules
        if calculated_weight < expected_weight:
            violations_found += 1
        ratio = calculated_weight / expected_weight if expected_weight > 0 else 0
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