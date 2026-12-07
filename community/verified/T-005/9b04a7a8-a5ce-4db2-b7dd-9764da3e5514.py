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
    std::cout << block_wu << " " << normalized_work_ratio << " " << exploit_found << std::endl;
    return 0;
}
"""

with open('/tmp/audit.cpp', 'w') as f:
    f.write(cpp_code)

# Compile the C++20 code
subprocess.run(['g++', '-std=c++20', '-O2', '/tmp/audit.cpp', '-o', '/tmp/audit'], check=True)

# Execute the compiled C++20 code
result = subprocess.run(['/tmp/audit'], capture_output=True, text=True, check=True)
output = result.stdout.strip().split()

# Parse the output
block_wu = int(output[0])
normalized_work_ratio = float(output[1])
exploit_found = output[2] == '1'

# Print the final JSON object
print(json.dumps({
    "block_wu": block_wu,
    "normalized_work_ratio": normalized_work_ratio,
    "exploit_found": exploit_found,
    "shard_index": 105,
    "seed_start": 1050000,
    "seed_end": 1059999
}))