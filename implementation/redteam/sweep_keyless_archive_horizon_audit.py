'''Red-Team audit of Turn 443's keyless diamond fee reviewer.

Loads the unmodified Turn 443 module and drives its review(), archive(),
wire() and make_pin() offline (no bitcoind). Fees are the smallest integer
fees at a given relay floor, computed from the fixture's exact weights
(444 WU per 1-in-1-out spend, 616 WU split, 674 WU join).

Findings checked by assertion:
1. Archive horizon: at a 100 sat/kvB floor the 65,536-byte archive limit
   refuses an honest lineage before its 10,280-sat allowance is spent.
2. Deferred parity refusal: review() checks equal shares only on archive
   records, never on the candidate. A minimum-fee split with an odd residual
   (and therefore unequal outputs) is approved, and every later spend of its
   outputs is refused with 'outside equal-share fixture', so the coins are stranded.
3. Re-pin: Turn 443 pays join change to the deposit's own script, so a
   rescan that enrolls that output receives a fresh 10,280-sat cap.
Fix under test: device rollover (a successor pin inherits the residual and
restarts the archive) plus the Turn 444 S8-K lineage gate.
'''
import hashlib
import importlib.util
import json
from contextlib import contextmanager
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
TARGET = ROOT / 'implementation' / 'regtest' / 'sweep_keyless_diamond_history.py'


def load_target():
    spec = importlib.util.spec_from_file_location('turn443_keyless_diamond', TARGET)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


D = load_target()
CAP = D.CAP
FLOOR_NEW = 100
FLOOR_OLD = 1000


def script(tag):
    return bytes.fromhex('5120') + hashlib.sha256(tag).digest()


HOME, LEFT, RIGHT, OUTSIDE = (script(t) for t in (b'home', b'left', b'right', b'outside'))
CHANGE = (HOME, LEFT, RIGHT)


@contextmanager
def pinned_cap(value):
    saved = D.CAP
    D.CAP = value
    try:
        yield
    finally:
        D.CAP = saved


def shape(n_in, n_out):
    stripped = 4 + 1 + 41 * n_in + 1 + 43 * n_out + 4
    weight = 4 * stripped + 2 + 66 * n_in
    return stripped, weight, (weight + 3) // 4


def min_fee(rate_kvb, n_in, n_out):
    vsize = shape(n_in, n_out)[2]
    return -(-vsize * rate_kvb // 1000)


class Lineage:
    def __init__(self, pin, cap):
        self.pin, self.cap, self.history = pin, cap, {}
        self.spent = 0
        self.max_packet = 0

    def publish(self, inputs, outputs):
        candidate = D.wire(inputs, outputs)
        packet = D.archive(inputs, self.history)
        with pinned_cap(self.cap):
            try:
                fee, residual = D.review(self.pin, packet, candidate)
            except D.Refusal as exc:
                return None, str(exc), len(packet)
        txhash = D.digest(candidate)
        self.history[txhash] = candidate, tuple(inputs)
        self.spent += fee
        self.max_packet = max(self.max_packet, len(packet))
        return txhash, (fee, residual), len(packet)


def enroll(point, amount, cap, public):
    with pinned_cap(cap):
        return D.make_pin(point, amount, CHANGE, public)


def linear(rate, lineage, point, amount, residual):
    fee = min_fee(rate, 1, 1)
    hop = 0
    while True:
        hop += 1
        txhash, result, size = lineage.publish([point], [(amount - fee, HOME)])
        if txhash is None:
            return {'first_refused_hop': hop, 'reason': result, 'refused_packet_bytes': size,
                    'spent_sat': lineage.spent, 'stranded_sat': lineage.cap - lineage.spent,
                    'max_accepted_packet_bytes': lineage.max_packet,
                    'fee_per_hop_sat': fee}, (point, amount, residual)
        point, amount, residual = (txhash, 0), amount - fee, result[1]


def probe_parity(lineage, point, amount, fee, fl):
    # Non-mutating probe: the minimum-fee split is reviewed as a candidate, then
    # its left output is spent against a shadow copy of the lineage history.
    low = (amount - fee) // 2
    split_raw = D.wire([point], [(low, LEFT), (amount - fee - low, RIGHT)])
    with pinned_cap(lineage.cap):
        split_fee, split_res = D.review(lineage.pin, D.archive([point], lineage.history), split_raw)
    assert split_fee == fee and split_res % 2 == 1, (split_fee, split_res)
    split_hash = D.digest(split_raw)
    shadow = dict(lineage.history)
    shadow[split_hash] = split_raw, (point,)
    child_inputs = [(split_hash, 0)]
    child = D.wire(child_inputs, [(low - fl, LEFT)])
    packet = D.archive(child_inputs, shadow)
    with pinned_cap(lineage.cap):
        try:
            D.review(lineage.pin, packet, child)
        except D.Refusal as exc:
            return str(exc), split_res
    raise AssertionError('child of unequal split accepted')


def diamond(rate, lineage, point, amount, residual, max_rounds=None):
    fs, fl, fj = min_fee(rate, 1, 2), min_fee(rate, 1, 1), min_fee(rate, 2, 1)
    parity = None
    rnd = 0

    def stop(step, reason, size):
        return {'first_refused_round': rnd, 'first_refused_step': step, 'reason': reason,
                'refused_packet_bytes': size, 'spent_sat': lineage.spent,
                'stranded_sat': lineage.cap - lineage.spent,
                'max_accepted_packet_bytes': lineage.max_packet,
                'minimum_fees_sat': [fs, fl, fj], 'parity_refusal': parity}, None

    while max_rounds is None or rnd < max_rounds:
        rnd += 1
        fee = fs
        if (residual - fee) % 2:
            if parity is None:
                reason, split_res = probe_parity(lineage, point, amount, fee, fl)
                parity = {'round': rnd, 'reason': reason, 'minimum_split_fee_sat': fee,
                          'split_candidate_accepted': True, 'refused_at': 'child spend',
                          'odd_split_residual_sat': split_res}
            fee += 1
        half = (amount - fee) // 2
        assert 2 * half == amount - fee
        split, result, size = lineage.publish([point], [(half, LEFT), (half, RIGHT)])
        if split is None:
            return stop('split', result, size)
        left, result, size = lineage.publish([(split, 0)], [(half - fl, LEFT)])
        if left is None:
            return stop('left', result, size)
        right, result, size = lineage.publish([(split, 1)], [(half - fl, RIGHT)])
        if right is None:
            return stop('right', result, size)
        amount = 2 * (half - fl) - fj
        join, result, size = lineage.publish([(left, 0), (right, 0)], [(amount, HOME)])
        if join is None:
            return stop('join', result, size)
        point, residual = (join, 0), result[1]
    return {'rounds_completed': rnd, 'spent_sat': lineage.spent, 'parity_refusal': parity}, (point, amount, residual)


def lineage_gate(funding_raw, parent_raws, pins):
    inputs, _ = D.parse(funding_raw)
    parents = {D.digest(raw): raw for raw in parent_raws}
    change = set().union(*(pin.change for pin in pins))
    roots = {pin.outpoint for pin in pins}
    for txhash, index in inputs:
        D.require((txhash, index) not in roots, 'enrolled lineage')
        D.require(txhash in parents, 'funding parent required')
        _, outputs = D.parse(parents[txhash])
        D.require(index < len(outputs), 'funding parent index')
        D.require(outputs[index][1] not in change, 'enrolled lineage')


def refused(operation, reason):
    try:
        operation()
    except D.Refusal as exc:
        assert str(exc) == reason, (str(exc), reason)
        return reason
    raise AssertionError('accepted: ' + reason)


def main():
    assert CAP == 10280
    assert shape(1, 1) == (94, 444, 111)
    assert shape(1, 2) == (137, 616, 154)
    assert shape(2, 1) == (135, 674, 169)
    with oqs.Signature('ML-DSA-44') as signer:
        public = signer.generate_keypair()
    root = (D.digest(b'Sitoshi/redteam/443/root-funding'), 0)
    amount = 1000000

    def fresh():
        pin = enroll(root, amount, CAP, public)
        return pin, Lineage(pin, CAP)

    # 1. Archive horizon at a 100 sat/kvB relay floor.
    root_pin, lin = fresh()
    lin_new, tip = linear(FLOOR_NEW, lin, root, amount, CAP)
    assert (lin_new['first_refused_hop'], lin_new['reason'], lin_new['refused_packet_bytes']) == (684, 'archive limit', 65568)
    assert (lin_new['spent_sat'], lin_new['stranded_sat'], lin_new['max_accepted_packet_bytes'], lin_new['fee_per_hop_sat']) == (8196, 2084, 65472, 12)
    _, dia = fresh()
    dia_new, _ = diamond(FLOOR_NEW, dia, root, amount, CAP)
    assert (dia_new['first_refused_round'], dia_new['first_refused_step'], dia_new['reason'], dia_new['refused_packet_bytes']) == (141, 'left', 'archive limit', 65659)
    assert (dia_new['spent_sat'], dia_new['stranded_sat'], dia_new['max_accepted_packet_bytes'], dia_new['minimum_fees_sat']) == (8136, 2144, 65520, [16, 12, 17])
    assert dia_new['parity_refusal'] == {'round': 2, 'reason': 'outside equal-share fixture', 'minimum_split_fee_sat': 16,
                                         'split_candidate_accepted': True, 'refused_at': 'child spend',
                                         'odd_split_residual_sat': 10207}
    hops_by_allowance = CAP // 12
    bytes_needed = 96 * (hops_by_allowance - 1)
    assert (hops_by_allowance, bytes_needed) == (856, 82080)

    # 2. At a 1,000 sat/kvB floor the allowance binds first.
    _, l2 = fresh()
    lin_old, _ = linear(FLOOR_OLD, l2, root, amount, CAP)
    assert (lin_old['first_refused_hop'], lin_old['reason'], lin_old['spent_sat'], lin_old['max_accepted_packet_bytes']) == (93, 'fee budget', 10212, 8736)
    _, d2 = fresh()
    dia_old, _ = diamond(FLOOR_OLD, d2, root, amount, CAP)
    assert (dia_old['first_refused_round'], dia_old['first_refused_step'], dia_old['reason']) == (19, 'join', 'fee budget')
    assert (dia_old['spent_sat'], dia_old['max_accepted_packet_bytes'], dia_old['minimum_fees_sat']) == (10204, 8563, [154, 111, 169])

    # 3. Fix: device rollover. The successor pin inherits the residual the device
    # itself computed for the last approved spend and restarts the archive.
    tip_point, tip_amount, tip_residual = tip
    assert tip_residual == 2084 and tip_amount == amount - 8196
    succ_pin = enroll(tip_point, tip_amount, tip_residual, public)
    assert succ_pin.domain != enroll(tip_point, tip_amount, CAP, public).domain
    succ = Lineage(succ_pin, tip_residual)
    roll, _ = linear(FLOOR_NEW, succ, tip_point, tip_amount, tip_residual)
    assert (roll['first_refused_hop'], roll['reason'], roll['spent_sat'], roll['stranded_sat'], roll['max_accepted_packet_bytes']) == (174, 'fee budget', 2076, 8, 16512)
    rollover_total = lin_new['spent_sat'] + roll['spent_sat']
    assert rollover_total == 10272 and rollover_total <= CAP

    # 4. Re-pin attack: Turn 443 pays join change to HOME, the deposit script.
    repin_pin, base = fresh()
    one, (jpoint, jamount, jres) = diamond(FLOOR_NEW, base, root, amount, CAP, max_rounds=1)
    assert one['spent_sat'] == 57 and jres == CAP - 57
    totals = [base.spent]
    point, value = jpoint, jamount
    chain_raws = []
    for _ in range(4):
        pin = enroll(point, value, CAP, public)
        hop = Lineage(pin, CAP)
        txhash, result, _ = hop.publish([point], [(value - CAP, HOME)])
        assert txhash is not None and result == (CAP, 0)
        totals.append(totals[-1] + CAP)
        chain_raws.append(hop.history[txhash][0])
        point, value = (txhash, 0), value - CAP
    assert totals == [57, 10337, 20617, 30897, 41177]

    # 5. S8-K lineage gate refuses every lineage re-pin.
    join_raw, join_inputs = base.history[jpoint[0]]
    join_parents = [base.history[k][0] for k, _ in join_inputs]
    gate_pins = [repin_pin, succ_pin]
    first_split = next(iter(base.history))
    refusals = [
        refused(lambda: lineage_gate(join_raw, join_parents, gate_pins), 'enrolled lineage'),
        refused(lambda: lineage_gate(join_raw, [], gate_pins), 'funding parent required'),
        refused(lambda: lineage_gate(chain_raws[0], [join_raw], gate_pins), 'enrolled lineage'),
        refused(lambda: lineage_gate(base.history[first_split][0], [], gate_pins), 'enrolled lineage'),
    ]
    outside_parent = D.wire([(D.digest(b'Sitoshi/redteam/443/outside-coin'), 0)], [(2000000, OUTSIDE)])
    funding = D.wire([(D.digest(outside_parent), 0)], [(1500000, HOME), (499000, OUTSIDE)])
    lineage_gate(funding, [outside_parent], gate_pins)
    fresh_point = (D.digest(funding), 0)
    new = Lineage(enroll(fresh_point, 1500000, CAP, public), CAP)
    txhash, result, _ = new.publish([fresh_point], [(1500000 - CAP, HOME)])
    assert txhash is not None and result == (CAP, 0)

    out = {
        'schema': 'sitoshi/redteam/keyless-archive-horizon/1',
        'target_sha256': hashlib.sha256(TARGET.read_bytes()).hexdigest(),
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'cap_sat': CAP,
        'floor_100_sat_per_kvb': {'linear': lin_new, 'diamond': dia_new,
                                  'allowance_hops_without_archive_limit': hops_by_allowance,
                                  'archive_bytes_needed_to_exhaust_allowance': bytes_needed},
        'floor_1000_sat_per_kvb': {'linear': lin_old, 'diamond': dia_old},
        'rollover': {'successor_cap_sat': tip_residual, 'successor': roll, 'lineage_total_sat': rollover_total},
        'repin_cumulative_sat': totals,
        'gate_refusals': refusals,
        'genuine_deposit_fee_sat': CAP,
        'scope': 'Offline replay of the unmodified Turn 443 review(), archive(), wire() and make_pin() with a synthetic funding outpoint, host liboqs ML-DSA-44 public key and no bitcoind. Fees are the minimum integer fee at 100 or 1,000 sat/kvB from exact fixture weights. The parity probe reviews the minimum-fee split as a candidate and then spends its output against a shadow history, leaving the measured lineage untouched. Rollover pins are modelled by binding the inherited residual as the pin cap; production rollover needs device-side storage of the successor pin and retirement of the predecessor.',
        'verify_cmd': 'python3 implementation/redteam/sweep_keyless_archive_horizon_audit.py',
        'veto_lift_requires': [
            'R-ROLL: the device issues a successor pin whose cap is the residual it computed itself for the last approved spend, and it must do so before the 65,536-byte archive limit or any fixed record limit is reached',
            'S8-K gate (Turn 444) applied to every enrollment, including outputs paid to the deposit script',
            'Equal-share parity: review() must apply the equal-share rule to the candidate (refuse before signing) or adopt the S10 remainder rule; today it approves a split whose outputs it later refuses',
            'Integration: Turn 443 rerun against bitcoind with R-PIN, R-ROLL and S8-K'
        ]
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS keyless horizon: 100 sat/kvB linear refused hop 684 (2084 stranded), diamond round 141 (2144 stranded); odd split approved then child refused; 1000 sat/kvB allowance binds (8736 B); rollover total 10272; re-pin', totals[-1], 'sat; gate', len(refusals), 'refusals')


if __name__ == '__main__':
    main()
