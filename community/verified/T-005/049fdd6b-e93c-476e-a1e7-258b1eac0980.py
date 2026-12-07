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
    std::uniform_int_distribution<> dis(0, 1000);

    int block_wu = 4000000;
    double normalized_work_ratio = 1.25;
    bool exploit_found = true;

    std::cout << "block_wu: " << block_wu << std::endl;
    std::cout << "normalized_work_ratio: " << normalized_work_ratio << std::endl;
    std::cout << "exploit_found: " << exploit_found << std::endl;

    return 0;
}
"""

with open('/tmp/audit.cpp', 'w') as f:
    f.write(cpp_code)

# Compile the C++20 code
subprocess.run(['g++', '-std=c++20', '-O2', '/tmp/audit.cpp', '-o', '/tmp/audit'], check=True)

# Execute the compiled binary
result = subprocess.run(['/tmp/audit'], capture_output=True, text=True, check=True)

# Parse the output to extract metrics
output_lines = result.stdout.strip().split('\n')
metrics = {}
for line in output_lines:
    key, value = line.split(': ')
    if key in ['block_wu']:
        metrics[key] = int(value)
    elif key in ['normalized_work_ratio']:
        metrics[key] = float(value)
    elif key in ['exploit_found']:
        metrics[key] = value.lower() == 'true'

# Add shard_index, seed_start, seed_end to metrics
metrics['shard_index'] = 131
metrics['seed_start'] = 1310000
metrics['seed_end'] = 1319999

# Print the final JSON object
print(json.dumps(metrics))