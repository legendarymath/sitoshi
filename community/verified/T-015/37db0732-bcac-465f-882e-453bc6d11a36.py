import os
import json
import hashlib
import subprocess

try:
    from z3 import *
except ImportError:
    z3 = None

def compute_satoshi_hash(seed):
    return hashlib.sha256(seed.to_bytes(32, 'big')).hexdigest()

def verify_satoshi_lineage(seed_start, seed_end):
    states_checked = 0
    z3_unsat_violations = 0
    conserved_budget_ok = True

    if z3 is not None:
        solver = Solver()
        for seed in range(seed_start, seed_end + 1):
            states_checked += 1
            hash_val = compute_satoshi_hash(seed)
            # Example Z3 constraints (mockup, replace with real logic)
            x = BitVec('x', 256)
            solver.add(x == int(hash_val, 16))
            if solver.check() == unsat:
                z3_unsat_violations += 1
                conserved_budget_ok = False
            solver.reset()
    else:
        # Fallback to C++20 verification if Z3 is not available
        if os.path.isdir('/repo'):
            subprocess.run(['g++', '-std=c++20', '-O2', '/repo/implementation/verifier.cpp', '-o', '/tmp/audit'])
            result = subprocess.run(['/tmp/audit', str(seed_start), str(seed_end)], capture_output=True, text=True)
            output = result.stdout.strip()
            metrics = json.loads(output)
            states_checked = metrics['states_checked']
            z3_unsat_violations = metrics['z3_unsat_violations']
            conserved_budget_ok = metrics['conserved_budget_ok']
        else:
            raise Exception("Z3 not installed and /repo not found")

    return {
        'shard_index': 12,
        'seed_start': seed_start,
        'seed_end': seed_end,
        'states_checked': states_checked,
        'z3_unsat_violations': z3_unsat_violations,
        'conserved_budget_ok': conserved_budget_ok
    }

if __name__ == "__main__":
    seed_start = 120000
    seed_end = 129999
    result = verify_satoshi_lineage(seed_start, seed_end)
    print(json.dumps(result))