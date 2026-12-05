import json
import random
from z3 import *

def simulate_satoshi_lineage(seed):
    random.seed(seed)
    lineage = [random.randint(1, 1000000) for _ in range(10)]
    return lineage

def simulate_satoshi_issuance(lineage):
    issuance = sum(lineage) // 2
    return issuance

def simulate_satoshi_allocation(issuance):
    allocation = [issuance // 3, issuance // 3, issuance - (issuance // 3) * 2]
    return allocation

def verify_conservation(lineage, allocation):
    return sum(lineage) == sum(allocation)

def main():
    shard_index = 6
    seed_start = 60000
    seed_end = 69999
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
            break

        # Optional: Use Z3 to formally verify the conservation
        try:
            s = Solver()
            lineage_vars = [Int(f'lineage_{i}') for i in range(len(lineage))]
            issuance_var = Int('issuance')
            allocation_vars = [Int(f'allocation_{i}') for i in range(len(allocation))]

            s.add(Sum(lineage_vars) == issuance_var)
            s.add(issuance_var == Sum(allocation_vars))
            s.add([lineage_vars[i] == lineage[i] for i in range(len(lineage))])
            s.add([allocation_vars[i] == allocation[i] for i in range(len(allocation))])

            if s.check() == unsat:
                z3_unsat_violations += 1
        except Exception as e:
            print(f"Z3 verification failed: {e}")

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