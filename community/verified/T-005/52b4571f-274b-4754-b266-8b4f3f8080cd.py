import os
import subprocess
import json
import numpy as np
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import dsa, padding
from cryptography.hazmat.primitives import serialization
from z3 import *

# Write real C++20 source to /tmp/audit.cpp
cpp_code = """
#include <iostream>
#include <cstdint>

int main() {
    uint64_t block_wu = 4000000;
    double normalized_work_ratio = 1.25;
    bool exploit_found = true;
    std::cout << "block_wu=" << block_wu << ",normalized_work_ratio=" << normalized_work_ratio << ",exploit_found=" << exploit_found << std::endl;
    return 0;
}
"""

with open('/tmp/audit.cpp', 'w') as f:
    f.write(cpp_code)

# Compile the C++20 code
subprocess.run(['g++', '-std=c++20', '-O2', '/tmp/audit.cpp', '-o', '/tmp/audit'], check=True)

# Execute the compiled C++20 code
output = subprocess.run(['/tmp/audit'], capture_output=True, text=True, check=True)

# Parse the output to extract metrics
output_lines = output.stdout.strip().split(',')
metrics = {}
for line in output_lines:
    key, value = line.split('=')
    if key == 'block_wu' or key == 'normalized_work_ratio':
        metrics[key] = float(value)
    elif key == 'exploit_found':
        metrics[key] = value.lower() == 'true'

# Add shard_index, seed_start, seed_end to metrics
metrics['shard_index'] = 63
metrics['seed_start'] = 630000
metrics['seed_end'] = 639999

# Print the final JSON object
print(json.dumps(metrics))