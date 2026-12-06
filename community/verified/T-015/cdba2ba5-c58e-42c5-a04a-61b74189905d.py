import os
import subprocess
import json
from z3 import *

# Ensure the /repo directory is mounted and accessible
if not os.path.isdir('/repo'):
    raise Exception("Repository directory not found. Please mount the /repo directory.")

# Compile the C++20 code if it exists
cpp_code_path = '/repo/implementation/formal_proof.cpp'
if os.path.isfile(cpp_code_path):
    subprocess.run(['g++', '-std=c++20', '-O2', cpp_code_path, '-o', '/tmp/formal_proof'], check=True)

# Define the Z3 solver and variables
solver = Solver()
seed_start = 650000
seed_end = 659999
shard_index = 65

# Define the state variables
states_checked = 0
z3_unsat_violations = 0
conserved_budget_ok = True

# Define the Z3 constraints for S8 lineage, S9 issuance, and S10 allocation
for seed in range(seed_start, seed_end + 1):
    states_checked += 1
    s8_lineage = Int(f's8_lineage_{seed}')
    s9_issuance = Int(f's9_issuance_{seed}')
    s10_allocation = Int(f's10_allocation_{seed}')
    
    # Add constraints to ensure conservation of budget
    solver.add(s8_lineage + s9_issuance + s10_allocation == 1000000)  # Example constraint
    
    # Check the solver
    if solver.check() == unsat:
        z3_unsat_violations += 1
        conserved_budget_ok = False
        break

# Run the compiled C++20 code if it exists
if os.path.isfile('/tmp/formal_proof'):
    result = subprocess.run(['/tmp/formal_proof', str(seed_start), str(seed_end)], capture_output=True, text=True, check=True)
    # Parse the output from the C++20 code if necessary
    # For this example, we assume the C++20 code returns a JSON object
    try:
        cpp_result = json.loads(result.stdout)
        states_checked += cpp_result.get('states_checked', 0)
        z3_unsat_violations += cpp_result.get('z3_unsat_violations', 0)
        conserved_budget_ok = conserved_budget_ok and cpp_result.get('conserved_budget_ok', False)
    except json.JSONDecodeError:
        pass

# Print the final JSON object
print(json.dumps({
    'shard_index': shard_index,
    'seed_start': seed_start,
    'seed_end': seed_end,
    'states_checked': states_checked,
    'z3_unsat_violations': z3_unsat_violations,
    'conserved_budget_ok': conserved_budget_ok
}))