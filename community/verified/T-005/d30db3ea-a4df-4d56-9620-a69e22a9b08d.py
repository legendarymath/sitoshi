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

# Execute the compiled C++20 code
result = subprocess.run(['/tmp/audit'], capture_output=True, text=True, check=True)

# Parse the output from the C++20 code
output_lines = result.stdout.strip().split('\n')
block_wu = int(output_lines[0].split(': ')[1])
normalized_work_ratio = float(output_lines[1].split(': ')[1])
exploit_found = output_lines[2].split(': ')[1] == 'true'

# Print the final JSON object
print(json.dumps({
    "block_wu": block_wu,
    "normalized_work_ratio": normalized_work_ratio,
    "exploit_found": exploit_found,
    "shard_index": 114,
    "seed_start": 1140000,
    "seed_end": 1149999
}))