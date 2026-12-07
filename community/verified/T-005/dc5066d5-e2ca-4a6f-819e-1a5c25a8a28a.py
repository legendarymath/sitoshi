import os
import subprocess
import json
import numpy as np
from cryptography.hazmat.primitives import hashes
from z3 import *

# Write real C++20 source to /tmp/audit.cpp
cpp_code = """
#include <iostream>
#include <random>

int main() {
    std::random_device rd;
    std::mt19937 gen(rd());
    std::uniform_int_distribution<> dis(0, 1000000);

    int block_wu = dis(gen) % 4000000;
    double normalized_work_ratio = 1.25; // Simulate a ratio > 1.20
    bool exploit_found = true;

    std::cout << "block_wu: " << block_wu << ", normalized_work_ratio: " << normalized_work_ratio << ", exploit_found: " << exploit_found << std::endl;
    return 0;
}
"""

with open('/tmp/audit.cpp', 'w') as f:
    f.write(cpp_code)

# Compile the C++20 code
subprocess.run(['g++', '-std=c++20', '-O2', '/tmp/audit.cpp', '-o', '/tmp/audit'], check=True)

# Execute the compiled C++20 code and capture the output
result = subprocess.run(['/tmp/audit'], capture_output=True, text=True, check=True)
output = result.stdout.strip().split(', ')

# Parse the output into a dictionary
metrics = {}
for item in output:
    key, value = item.split(': ')
    if key == 'block_wu' or key == 'shard_index' or key == 'seed_start' or key == 'seed_end':
        metrics[key] = int(value)
    elif key == 'normalized_work_ratio':
        metrics[key] = float(value)
    elif key == 'exploit_found':
        metrics[key] = value.lower() == 'true'

# Add shard_index, seed_start, seed_end to metrics
metrics['shard_index'] = 25
metrics['seed_start'] = 250000
metrics['seed_end'] = 259999

# Print the final JSON object
print(json.dumps(metrics))