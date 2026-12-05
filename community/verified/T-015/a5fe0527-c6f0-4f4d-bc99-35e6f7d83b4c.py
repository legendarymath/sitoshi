import json
import random
from z3 import *

def simulate_satoshi_lineage(seed):
    random.seed(seed)
    lineage = [random.randint(1, 1000000) for _ in range(10)]
    return lineage

def simulate_satoshi_issuance(lineage):
    issuance = sum(lineage) // 10
    return issuance

def simulate_satoshi_allocation(issuance):
    allocation = [issuance // 2, issuance // 2]
    return allocation

def verify_conservation(lineage, allocation):
    total_input = sum(lineage)
    total_output = sum(allocation)
    return total_input == total_output

def main():
    seed_start = 20000
    seed_end = 29999
    shard_index = 2
    states_checked = 0
    z3_unsat_violations = 0
    conserved_budget_ok = True

    for seed in range(seed_start, seed_end + 1):
        states_checked += 1
        lineage = simulate_satoshi_lineage(seed)
        issuance = simulate_satoshi_issuance(lineage)
        allocation = simulate_satoshi_allocation(issuance)
        if not verify_conservation(lineage, allocation):
            conserved_budget_ok = False
            try:
                s = Solver()
                lineage_vars = [Int(f'l{i}') for i in range(len(lineage))]
                issuance_var = Int('issuance')
                allocation_vars = [Int(f'a{i}') for i in range(len(allocation))]
                s.add(Sum(lineage_vars) == Sum(lineage))
                s.add(issuance_var == Sum(lineage_vars) // 10)
                s.add(Sum(allocation_vars) == issuance_var)
                s.add(Sum(lineage_vars) != Sum(allocation_vars))
                if s.check() == unsat:
                    z3_unsat_violations += 1
            except Exception as e:
                print(f"Z3 check failed: {e}")

    result = {
        "shard_index": shard_index,
        "seed_start": seed_start,
        "seed_end": seed_end,
        "states_checked": states_checked,
        "z3_unsat_violations": z3_unsat_violations,
        "conserved_budget_ok": conserved_budget_ok
    }
    print(json.dumps(result))

if __name__ == "__main__":
    main()