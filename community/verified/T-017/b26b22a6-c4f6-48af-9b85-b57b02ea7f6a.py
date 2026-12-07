import os
import json
import time
import numpy as np
from cryptography.hazmat.primitives.asymmetric import x25519
from cryptography.hazmat.primitives import serialization
from z3 import *
import subprocess

# Write and compile C++20 code
cpp_code = """
#include <iostream>
#include <chrono>

int main() {
    auto start = std::chrono::high_resolution_clock::now();
    // Simulate some computation
    for (int i = 0; i < 1000000; ++i) {
        int a = i * i;
    }
    auto end = std::chrono::high_resolution_clock::now();
    std::chrono::duration<double> duration = end - start;
    std::cout << "C++20 computation took " << duration.count() << " seconds" << std::endl;
    return 0;
}
"""

with open('/tmp/audit.cpp', 'w') as f:
    f.write(cpp_code)

subprocess.run(['g++', '-std=c++20', '-O2', '/tmp/audit.cpp', '-o', '/tmp/audit'], check=True)
subprocess.run(['/tmp/audit'], check=True)

# Constants
seed_start = 60000
seed_end = 69999
shard_index = 6

# Generate keys and compute proof bytes
proof_bytes = 0
start_time = time.time()

for seed in range(seed_start, seed_end + 1):
    private_key = x25519.X25519PrivateKey.from_private_bytes(np.random.bytes(32))
    public_key = private_key.public_key()
    proof_bytes += len(public_key.public_bytes(encoding=serialization.Encoding.Raw, format=serialization.PublicFormat.Raw))

end_time = time.time()
verify_ms = (end_time - start_time) * 1000
tx_wu = proof_bytes  # Simplified assumption for work units
beats_baseline = tx_wu < 4488  # Assuming 4488 WU is the baseline

# Print final JSON
print(json.dumps({
    "proof_bytes": proof_bytes,
    "tx_wu": tx_wu,
    "verify_ms": verify_ms,
    "beats_baseline": beats_baseline,
    "shard_index": shard_index,
    "seed_start": seed_start,
    "seed_end": seed_end
}))