import json
import random
import hashlib

def generate_random_bytes(seed, length):
    random.seed(seed)
    return bytes(random.getrandbits(8) for _ in range(length))

def calculate_weight(data):
    return len(data) * 4

def generate_random_tapscript(seed):
    random.seed(seed)
    num_elements = random.randint(1, 10)
    tapscript = []
    for _ in range(num_elements):
        element_type = random.choice(['op_code', 'push'])
        if element_type == 'op_code':
            tapscript.append(random.randint(0, 255).to_bytes(1, 'big'))
        else:
            push_length = random.randint(1, 32)
            tapscript.append(push_length.to_bytes(1, 'big') + generate_random_bytes(seed, push_length))
    return b''.join(tapscript)

def generate_random_witness(seed):
    random.seed(seed)
    num_elements = random.randint(1, 10)
    witness = []
    for _ in range(num_elements):
        element_length = random.randint(1, 32)
        witness.append(element_length.to_bytes(1, 'big') + generate_random_bytes(seed, element_length))
    return b''.join(witness)

def check_pq_weight_accounting(tapscript, witness):
    tapscript_weight = calculate_weight(tapscript)
    witness_weight = calculate_weight(witness)
    max_weight = max(tapscript_weight, witness_weight)
    adjacent_literal = b'\x00\x00'  # Example alg_id||key_id push
    total_weight = max_weight + calculate_weight(adjacent_literal)
    return total_weight

def main(seed_start, seed_end, shard_index):
    seeds_tested = 0
    violations_found = 0
    max_ratio = 0.0

    for seed in range(seed_start, seed_end + 1):
        seeds_tested += 1
        tapscript = generate_random_tapscript(seed)
        witness = generate_random_witness(seed)
        total_weight = check_pq_weight_accounting(tapscript, witness)
        expected_weight = calculate_weight(tapscript) + calculate_weight(witness) + calculate_weight(b'\x00\x00')
        ratio = total_weight / expected_weight if expected_weight != 0 else 0
        max_ratio = max(max_ratio, ratio)
        if total_weight < expected_weight:
            violations_found += 1

    result = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "seeds_tested": seeds_tested,
        "violations_found": violations_found,
        "max_ratio": max_ratio
    }
    print(json.dumps(result))

if __name__ == "__main__":
    shard_index = 25
    seed_start = 250000
    seed_end = 259999
    main(seed_start, seed_end, shard_index)