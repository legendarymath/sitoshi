"""Wallet migration under Hourglass V2, revision 4587b5c5af5e1f76c0848c7b352cd92e628b0fef.

Inputs are distinct, resolved prevouts. Ordinary Bitcoin validity, including
script authorization, is assumed. This evaluates the additional Hourglass
rules on conventional direct-push P2PK scripts. Values are integer satoshis.
"""
from dataclasses import dataclass
import json

from z3 import If, Ints, Solver, get_version_string, sat, unsat


CAP = 100_000_000
REVISION = '4587b5c5af5e1f76c0848c7b352cd92e628b0fef'
GX = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
GY = bytes.fromhex('483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8')
COMPRESSED = bytes([33, 2]) + GX + bytes([0xac])
UNCOMPRESSED = bytes([65, 4]) + GX + GY + bytes([0xac])
DEST = bytes([0x51, 32]) + GX


@dataclass(frozen=True)
class Coin:
    value: int
    script: bytes


@dataclass(frozen=True)
class Tx:
    inputs: tuple
    outputs: tuple


def p2pk(script):
    if len(script) == 35:
        return script[0] == 33 and script[1] in (2, 3) and script[-1] == 0xac
    return len(script) == 67 and script[:2] == bytes([65, 4]) and script[-1] == 0xac


def check_block(txs, mixed_rule):
    """Two readings of rule 4, applied only if a P2PK output is created.

    unmixed: every contributing input must be P2PK.
    value_budget: same-script P2PK returns cannot exceed P2PK input value.
    No interpretation is selected on behalf of the external draft.
    """
    if mixed_rule not in ('unmixed', 'value_budget'):
        raise ValueError(mixed_rule)
    count = 0
    outflow = 0
    for tx in txs:
        if any(c.value < 0 for c in tx.inputs + tx.outputs):
            raise ValueError('negative fixture value')
        if tx.inputs and sum(c.value for c in tx.outputs) > sum(c.value for c in tx.inputs):
            raise ValueError('fixture creates value')
        sources = [c for c in tx.inputs if p2pk(c.script)]
        returns = [c for c in tx.outputs if p2pk(c.script)]
        count += len(sources)
        if count > 1:
            return 'input_count', None
        if not sources:
            if returns:
                return 'new_p2pk', None
            continue
        source = sources[0]
        if any(c.script != source.script for c in returns):
            return 'different_script', None
        if source.value > CAP and len(returns) != 1:
            return 'single_return_required', None
        retained = sum(c.value for c in returns)
        if retained < source.value - CAP:
            return 'return_too_small', None
        if returns and mixed_rule == 'unmixed' and len(tx.inputs) != len(sources):
            return 'mixed_return', None
        if retained > source.value:
            return 'return_exceeds_source', None
        outflow += source.value - retained
    return 'valid', outflow


def vectors():
    def pk(value):
        return Coin(value, COMPRESSED)

    def dest(value):
        return Coin(value, DEST)

    small = Tx((pk(CAP // 2),), (dest(CAP // 2),))
    ordinary = Tx((dest(2 * CAP),), (dest(2 * CAP),))
    exact = Tx((pk(2 * CAP),), (pk(CAP), dest(CAP - 1)))
    fee_over = Tx((pk(2 * CAP),), (pk(CAP - 1), dest(CAP)))
    mixed = Tx((pk(2 * CAP), dest(10_000)), (pk(CAP), dest(CAP + 9_000)))
    cases = [
        ('ordinary_payment', (ordinary,), 'valid', 0),
        ('ordinary_and_exact_with_fee', (ordinary, exact), 'valid', CAP),
        ('fee_exceeds_limit_by_one_sat', (fee_over,), 'return_too_small', None),
        ('at_cap_without_change', (Tx((Coin(CAP, UNCOMPRESSED),), (dest(CAP),)),), 'valid', CAP),
        ('one_sat_above_cap_without_change', (Tx((pk(CAP + 1),), (dest(CAP + 1),)),), 'single_return_required', None),
        ('one_sat_change', (Tx((pk(CAP + 1),), (pk(1), dest(CAP))),), 'valid', CAP),
        ('two_inputs_one_tx', (Tx((pk(CAP // 2), pk(CAP // 2)), (dest(CAP),)),), 'input_count', None),
        ('two_txs_one_block', (small, small), 'input_count', None),
        ('split_return_above_cap', (Tx((pk(2 * CAP),), (pk(CAP // 2), pk(CAP // 2), dest(CAP))),), 'single_return_required', None),
        ('same_point_different_script', (Tx((pk(2 * CAP),), (Coin(CAP, UNCOMPRESSED), dest(CAP))),), 'different_script', None),
        ('new_p2pk_from_other_type', (Tx((dest(CAP),), (pk(CAP),)),), 'new_p2pk', None),
        ('coinbase_creates_p2pk', (Tx((), (pk(CAP),)),), 'new_p2pk', None),
        ('mixed_spend_without_p2pk_return', (Tx((pk(CAP), dest(10_000)), (dest(CAP + 9_000),)),), 'valid', CAP),
    ]
    result = {}
    for name, block, status, net in cases:
        for rule in ('unmixed', 'value_budget'):
            got = check_block(block, rule)
            assert got == (status, net), (name, rule, got)
        result[name] = [status, net]
    readings = {rule: check_block((mixed,), rule) for rule in ('unmixed', 'value_budget')}
    assert readings == {'unmixed': ('mixed_return', None), 'value_budget': ('valid', CAP)}
    return result, readings


def schedule(values, fee):
    """One uncontested block per withdrawal. Each wallet pays its own fee."""
    blocks = 0
    received = 0
    fees = 0
    for value in values:
        current = Coin(value, COMPRESSED)
        while current.value:
            released = min(current.value, CAP)
            if released <= fee:
                raise ValueError('withdrawal would not cover the assumed fee')
            payment = Coin(released - fee, DEST)
            change = Coin(current.value - released, current.script)
            outputs = (payment, change) if change.value else (payment,)
            tx = Tx((current,), outputs)
            assert check_block((tx,), 'unmixed') == ('valid', released)
            received += payment.value
            fees += fee
            blocks += 1
            current = change
    lower_bound = sum((value + CAP - 1) // CAP for value in values)
    assert blocks == lower_bound and received + fees == sum(values)
    return {'starting_values_sat': values, 'minimum_uncontested_blocks': blocks,
            'wallet_received_sat': received, 'fees_sat': fees}


def prove_cap():
    # Rule 1 leaves at most one source. A block with none cannot create P2PK.
    # Aggregate all same-script returns. Above the cap, rule 2 fixes a floor.
    source, returned, other_inputs, paid, fee = Ints('source returned other_inputs paid fee')
    solver = Solver()
    solver.add(source >= 0, returned >= 0, other_inputs >= 0, paid >= 0, fee >= 0)
    solver.add(returned >= If(source > CAP, source - CAP, 0))
    solver.add(source + other_inputs == returned + paid + fee)
    net = paid + fee - other_inputs
    results = {}
    for label, condition, expected in [('exceeds_cap', net > CAP, unsat), ('attains_cap', net == CAP, sat)]:
        solver.push()
        solver.add(condition)
        result = solver.check()
        assert result == expected, (label, result)
        results[label] = str(result)
        solver.pop()
    return results


def main():
    cases, readings = vectors()
    fee = 1_000
    schedules = [schedule(values, fee) for values in ([50 * CAP], [CAP], [CAP // 2, CAP // 2])]
    print(json.dumps({'source_revision': REVISION, 'z3': get_version_string(), 'vectors': cases,
                      'rule_4_mixed_input_readings': readings, 'net_outflow_proof': prove_cap(),
                      'assumed_fee_per_spend_sat': fee, 'schedules': schedules,
                      'scope': 'Resolved-prevout model. Best-case block access. Fees count toward P2PK outflow. Relay, signer identity, and script execution are outside the model.'}, indent=2))
    print('PASS Hourglass V2 wallet schedules, satoshi boundaries and net outflow bound')


if __name__ == '__main__':
    main()
