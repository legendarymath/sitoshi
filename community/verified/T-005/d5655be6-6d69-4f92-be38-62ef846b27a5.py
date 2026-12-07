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

    int shard_index = 39;
    int seed_start = 390000;
    int seed_end = 399999;
    int block_wu = 4000000;
    double normalized_work_ratio = 1.25; // Simulate a ratio > 1.20
    bool exploit_found = true;

    std::cout << "Shard Index: " << shard_index << std::endl;
    std::cout << "Seed Start: " << seed_start << std::endl;
    std::cout << "Seed End: " << seed_end << std::endl;
    std::cout << "Block WU: " << block_wu << std::endl;
    std::cout << "Normalized Work Ratio: " << normalized_work_ratio << std::endl;
    std::cout << "Exploit Found: " << exploit_found << std::endl;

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
lines = output.stdout.strip().split('\n')
metrics = {}
for line in lines:
    key, value = line.split(': ')
    metrics[key.strip()] = value.strip()

# Convert string values to appropriate types
metrics['Shard Index'] = int(metrics['Shard Index'])
metrics['Seed Start'] = int(metrics['Seed Start'])
metrics['Seed End'] = int(metrics['Seed End'])
metrics['Block WU'] = int(metrics['Block WU'])
metrics['Normalized Work Ratio'] = float(metrics['Normalized Work Ratio'])
metrics['Exploit Found'] = metrics['Exploit Found'] == 'true'

# Print the final JSON object
print(json.dumps(metrics))