import hashlib
import itertools
import json
from pathlib import Path


SAT_PER_BTC = 100_000_000
HOLDING = 50 * SAT_PER_BTC
DAY = 144
YEAR = 365 * DAY
INITIAL_CAP = 500_000
CONTINUING_FLOOR = 50_000
WAKE_YEARS = (0, 6, 12, 25)
VERIFY = 'python3 implementation/crypto/legacy_p2pk_dormant_exit_capacity.py'


def caps(height, epoch_blocks, initial, floor, per_output):
    epoch = height // epoch_blocks
    global_cap = max(floor, initial >> epoch)
    output_cap = global_cap
    if per_output and global_cap:
        output_cap = max(1, global_cap // 4)
    return global_cap, output_cap


def project(amount, outputs, wake, epoch_blocks, initial, floor, per_output, horizon=None):
    '''Return amount moved and elapsed blocks. None elapsed means completion is impossible or outside the horizon.'''
    if amount <= 0 or outputs <= 0 or amount % outputs:
        raise ValueError('positive, equally funded original outputs required')
    if min(wake, initial, floor) < 0 or epoch_blocks <= 0 or (horizon is not None and horizon < 0):
        raise ValueError('invalid schedule')
    height = wake
    left = amount
    # At this epoch the shifted initial allowance is zero and every future cap equals the floor.
    constant_from = initial.bit_length() * epoch_blocks
    while left:
        global_cap, output_cap = caps(height, epoch_blocks, initial, floor, per_output)
        # Distribute the debit as evenly as possible across the original balances. They stay
        # within one satoshi, so this rate is attainable until the final partial block.
        rate = min(global_cap, outputs * output_cap)
        if rate == 0:
            break
        needed = (left + rate - 1) // rate
        span = needed if height >= constant_from else epoch_blocks - height % epoch_blocks
        if horizon is not None:
            span = min(span, wake + horizon - height)
        if span <= 0:
            break
        if needed <= span:
            return amount, height - wake + needed
        left -= rate * span
        height += span
    return amount - left, None


def enumerate_small_wallet(balances, wake, blocks, epoch_blocks, initial, floor, per_output):
    '''Independent oracle enumerating legal debits for each original coin, one block at a time.'''
    states = {tuple(balances)}
    for height in range(wake, wake + blocks):
        # Deliberately calculate allowances here independently of the projection helper.
        aggregate = max(floor, initial // (2 ** (height // epoch_blocks)))
        individual = aggregate
        if per_output and aggregate > 0:
            individual = max(1, aggregate // 4)
        after = set()
        for state in states:
            choices = [range(min(balance, individual) + 1) for balance in state]
            for debits in itertools.product(*choices):
                if sum(debits) <= aggregate:
                    residuals = (balance - debit for balance, debit in zip(state, debits))
                    after.add(tuple(sorted(residuals)))
        states = after
    return sum(balances) - min(sum(state) for state in states)


def verify_projection():
    checks = 0
    for outputs, wake, floor, per_output in itertools.product((1, 2, 3), (0, 1, 4, 9), (0, 2), (False, True)):
        balances = (4,) * outputs
        first_complete = None
        for horizon in range(6):
            attainable = enumerate_small_wallet(balances, wake, horizon, 2, 9, floor, per_output)
            if attainable == sum(balances) and first_complete is None:
                first_complete = horizon
            projected = project(sum(balances), outputs, wake, 2, 9, floor, per_output, horizon)
            if projected != (attainable, first_complete):
                raise AssertionError((balances, wake, floor, per_output, horizon, attainable, projected))
            checks += 1
    # Exact last usable block, one satoshi too much, and a positive constant tail.
    if project(1, 1, 3, 2, 2, 0, False) != (1, 1):
        raise AssertionError('lost the last usable block')
    if project(2, 1, 3, 2, 2, 0, False) != (1, None):
        raise AssertionError('created capacity after the last usable block')
    if project(7, 1, 100, 2, 2, 1, True) != (7, 7):
        raise AssertionError('lost the continuing floor')
    return checks


def scenario(outputs, year, floor, per_output):
    wake = year * YEAR
    args = (HOLDING, outputs, wake, YEAR, INITIAL_CAP, floor, per_output)
    moved, elapsed = project(*args)
    day_one, _ = project(*args, horizon=DAY)
    if elapsed is not None:
        before, _ = project(*args, horizon=elapsed - 1)
        at, exact = project(*args, horizon=elapsed)
        if not (before < HOLDING == at and exact == elapsed):
            raise AssertionError('completion boundary')
    if floor:
        if moved != HOLDING or elapsed is None:
            raise AssertionError('positive perpetual allowance lost principal')
    else:
        # Sum the entire finite tail directly, independently of the projection loop.
        budget = 0
        for epoch in range(year, INITIAL_CAP.bit_length()):
            cap = INITIAL_CAP // (2 ** epoch)
            individual = max(1, cap // 4) if per_output else cap
            budget += YEAR * min(cap, outputs * individual)
        if moved != min(HOLDING, budget):
            raise AssertionError('finite future capacity')
    return {
        'original_outputs': outputs,
        'owner_returns_year': year,
        'continuing_global_floor_sat_per_block': floor,
        'per_original_output_cap_enabled': per_output,
        'migratable_in_first_144_blocks_sat': day_one,
        'maximum_ever_migratable_sat': moved,
        'permanently_stranded_sat': HOLDING - moved,
        'earliest_completion_blocks_from_return': elapsed,
    }


def main():
    checks = verify_projection()
    rows = [scenario(outputs, year, floor, per_output)
            for year, floor, per_output, outputs in itertools.product(
                WAKE_YEARS, (0, CONTINUING_FLOOR), (False, True), (1, 10))]
    indexed = {(r['owner_returns_year'], r['continuing_global_floor_sat_per_block'],
                r['per_original_output_cap_enabled'], r['original_outputs']): r for r in rows}
    for year, floor in itertools.product(WAKE_YEARS, (0, CONTINUING_FLOOR)):
        global_one = indexed[year, floor, False, 1]
        global_ten = indexed[year, floor, False, 10]
        for field in ('migratable_in_first_144_blocks_sat', 'maximum_ever_migratable_sat',
                      'earliest_completion_blocks_from_return'):
            if global_one[field] != global_ten[field]:
                raise AssertionError('global allowance depends on original wallet layout')
    print(json.dumps({
        'schema': 'sitoshi/legacy-p2pk-dormant-exit-capacity/1',
        'result': 'PASS', 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'exhaustive_small_wallet_comparisons': checks, 'holding_sat': HOLDING,
        'blocks_per_modeled_year': YEAR, 'initial_global_cap_sat_per_block': INITIAL_CAP,
        'schedule': 'Each modeled year halves the initial global cap with integer rounding. The stated floor applies forever. Unused capacity expires each block. Where enabled, each original output can use one quarter of that block cap rounded down, with one satoshi allowed whenever the global cap is positive.',
        'scope': 'Best-case principal migration with exclusive use of available capacity, fee funding outside the protected holding, and no dust or transaction-size restrictions. Each partial withdrawal returns its residue to the same protected lineage. Splitting change creates no new allowances. The two layouts exist before activation. A completion time counts the first eligible block as block one. A null completion time in the scenario rows denotes permanent shortfall. This simulator does not implement R22 or authenticate historical ownership. Anyone holding the same raw private key faces the same allowance.',
        'scenarios': rows, 'verify_cmd': VERIFY,
    }, sort_keys=True))


if __name__ == '__main__':
    main()
