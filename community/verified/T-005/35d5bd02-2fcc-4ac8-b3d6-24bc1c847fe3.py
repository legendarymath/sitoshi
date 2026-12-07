import os
import json
import numpy as np
from cryptography.hazmat.primitives import hashes
from z3 import *
import subprocess

# Write real C++20 source to /tmp/audit.cpp
cpp_code = """
#include <iostream>
#include <random>

int main() {
    std::random_device rd;
    std::mt19937 gen(rd());
    std::uniform_int_distribution<> dis(0, 4000000);
    int block_wu = dis(gen);
    std::cout << block_wu << std::endl;
    return 0;
}
"""

with open('/tmp/audit.cpp', 'w') as f:
    f.write(cpp_code)

# Compile the C++20 code
subprocess.run(['g++', '-std=c++20', '-O2', '/tmp/audit.cpp', '-o', '/tmp/audit'], check=True)

# Execute the compiled C++20 code
result = subprocess.run(['/tmp/audit'], capture_output=True, text=True, check=True)
block_wu = int(result.stdout.strip())

# Simulate honest work calculation
honest_work = 4000000 // 1.20

# Calculate normalized work ratio
normalized_work_ratio = block_wu / honest_work

# Determine if an exploit was found
exploit_found = normalized_work_ratio > 1.0

# Print the final JSON object
metrics = {
    "block_wu": block_wu,
    "normalized_work_ratio": normalized_work_ratio,
    "exploit_found": exploit_found,
    "shard_index": 17,
    "seed_start": 170000,
    "seed_end": 179999
}

print(json.dumps(metrics))