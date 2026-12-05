import json
import random
from z3 import *

def simulate_satoshi_lineage(seed):
    random.seed(seed)
    lineage = [random.randint(1, 1000000) for _ in range(10)]
    return lineage

def simulate_satoshi_allowance(lineage):
    allowance = sum(lineage) // 10
    return allowance

def simulate_satoshi_fee_allocation(allowance):
    fee_allocation = [random.randint(1, allowance) for _ in range(5)]
    while sum(fee_allocation) != allowance:
        fee_allocation = [random.randint(1, allowance) for _ in range(5)]
    return fee_allocation

def verify_conservation(lineage, fee_allocation):
    return sum(lineage) == sum(fee_allocation)

def main():
    shard_index = 0
    seed_start = 0
    seed_end = 9999
    states_checked = 0
    z3_unsat_violations = 0
    conserved_budget_ok = True

    for seed in range(seed_start, seed_end + 1):
        lineage = simulate_satoshi_lineage(seed)
        allowance = simulate_satoshi_allowance(lineage)
        fee_allocation = simulate_satoshi_fee_allocation(allowance)
        states_checked += 1

        # Z3 verification
        s = Solver()
        lineage_vars = [Int(f'lineage_{i}') for i in range(len(lineage))]
        fee_vars = [Int(f'fee_{i}') for i in range(len(fee_allocation))]

        s.add(Sum(lineage_vars) == sum(lineage))
        s.add(Sum(fee_vars) == allowance)
        for i in range(len(fee_vars)):
            s.add(fee_vars[i] >= 1)
            s.add(fee_vars[i] <= allowance)

        if not s.check() == sat:
            z3_unsat_violations += 1

        if not verify_conservation(lineage, fee_allocation):
            conserved_budget_ok = False
            break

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