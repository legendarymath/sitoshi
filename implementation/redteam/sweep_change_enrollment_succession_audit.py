'''Red-Team audit: Turn 416's stateless split-change fee review keeps fees within the cap
inside one enrollment, but has no rule for moving funds into the next enrollment.

Turn 416 (implementation/crypto/sweep_split_change_restoration.py) limits the fees of one
pinned enrollment by passing the unused fee allowance into change outputs. This file loads
that module and calls its review(), encode(), decode() and pin() without modification.

  A1 depth limit: review() refuses any spend with more than 8 parent transactions back to
     the root. A change-only chain hits this limit at hop 10 with allowance still unused,
     so the wallet must re-enroll to keep spending.
  A2 cap reset: the pin only checks that a manifest is internally consistent. Re-enrolling
     the latest change output with allowance=CAP gives a full new budget every round.
  A3 overlapping enrollment: a second pin rooted at one sibling change output adds a full
     CAP on top of the first tree's share for the other sibling.

Proposed fix, S8 (lineage checkpoint): a successor manifest names its predecessor pin and
the transaction that created its root. The signer runs the unmodified Turn 416 review() on
that transaction under the predecessor manifest and admits the successor only if its
allowance is no larger than the share review() gives that output. A new (genesis)
enrollment of an output paying the seed-derived change script is refused. A successor's
allowance never exceeds the share the predecessor already assigns, and Bitcoin spends each
outpoint once, so both pins can stay valid and the old pin never needs to be retired.
'''
import hashlib
import importlib.util
import json
from pathlib import Path

SRC = Path(__file__).resolve().parents[2] / 'implementation' / 'crypto' / 'sweep_split_change_restoration.py'
_spec = importlib.util.spec_from_file_location('turn416', SRC)
T416 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(T416)

CAP = T416.CAP
ROOT_VALUE = T416.ROOT_VALUE


def script(tag):
    return b'\x51\x20' + hashlib.sha256(b'Sitoshi/redteam/416/' + tag.encode()).digest()


CHANGE, PAYEE, DEPOSIT = script('change'), script('payee'), script('deposit')
ROOT = (hashlib.sha256(b'Sitoshi/redteam/416/root').hexdigest(), 0)
OUTS = [(1_000_000, PAYEE), (1_400_000, CHANGE), (2_598_000, CHANGE)]


def require(cond, msg):
    if not cond:
        raise AssertionError(msg)


def fail(msg):
    raise ValueError(msg)


def refusal(fn):
    try:
        fn()
    except ValueError as exc:
        return str(exc)
    return None


def manifest(root, amount, allowance, root_script, predecessor=None):
    m = dict(genesis='00' * 32, root_txid=root[0], root_vout=root[1], root_script=root_script.hex(),
             amount=amount, allowance=allowance, change_script=CHANGE.hex())
    if predecessor is not None:
        m['predecessor_pin'] = predecessor.hex()
    return m, T416.pin(m)


class History:
    '''Accepted transactions that can all confirm together: each outpoint is spent once.'''

    def __init__(self):
        self.spent, self.fees, self.txs = set(), 0, 0

    def add(self, raw, fee):
        inputs, _ = T416.decode(raw)
        require(not self.spent.intersection(inputs), 'history double spend')
        self.spent.update(inputs)
        self.fees += fee
        self.txs += 1


def chain(man, pin, start, value, fees, history):
    parents, prev, share, raw = {}, start, None, None
    for fee in fees:
        raw = T416.encode([prev], [(value - fee, CHANGE)])
        got, table, _ = T416.review(man, pin, raw, parents)
        require(got == fee, 'chain fee')
        history.add(raw, got)
        tid = T416.txid(raw)
        parents[tid] = raw
        prev, value, share = (tid, 0), value - fee, table[0][1]
    return prev, value, share, raw, parents


# ---------------- S8 lineage checkpoint (proposed fix) ----------------

def s8_genesis(man, mutant=None):
    if mutant != 'no_genesis_guard' and bytes.fromhex(man['root_script']) == CHANGE:
        fail('change output needs succession')
    if 'predecessor_pin' in man:
        fail('genesis has predecessor')
    if not 0 <= man['allowance'] <= CAP:
        fail('genesis allowance')
    return T416.pin(man)


def s8_successor(new, old, old_pin, creating, parents, mutant=None):
    if new.get('predecessor_pin') != old_pin.hex():
        fail('predecessor pin')
    if T416.txid(creating) != new['root_txid']:
        fail('creating tx')
    _, table, _ = T416.review(old, old_pin, creating, parents)
    vout = new['root_vout']
    if not 0 <= vout < len(table) or table[vout] is None:
        fail('root not change')
    amount, share = table[vout]
    if new['amount'] != amount:
        fail('root amount')
    if new['change_script'] != old['change_script']:
        fail('change script')
    limit = amount if mutant == 'compare_amount' else share
    if mutant != 'skip_allowance' and new['allowance'] > limit:
        fail('succession allowance')
    return T416.pin(new)


# ---------------- attacks on unmodified Turn 416 review() ----------------

def a1_depth_wall(fee=100):
    man, pin = manifest(ROOT, ROOT_VALUE, CAP, DEPOSIT)
    parents, prev, value = {}, ROOT, ROOT_VALUE
    hops, remaining, proof = 0, CAP, []
    while True:
        raw = T416.encode([prev], [(value - fee, CHANGE)])
        why = refusal(lambda: T416.review(man, pin, raw, parents))
        if why is not None:
            break
        _, table, nbytes = T416.review(man, pin, raw, parents)
        hops += 1
        proof.append(nbytes)
        remaining = table[0][1]
        tid = T416.txid(raw)
        parents[tid] = raw
        prev, value = (tid, 0), value - fee
    zero = T416.encode([prev], [(value, CHANGE)])
    zero_why = refusal(lambda: T416.review(man, pin, zero, parents))
    require(hops == 9 and why == 'ancestry depth' and zero_why == 'ancestry depth', 'depth wall position')
    require(remaining == CAP - 9 * fee and proof[-1] == 8 * 94, 'stranded allowance')
    return dict(accepted_hops=hops, refused_hop=hops + 1, refusal=why, zero_fee_refusal=zero_why,
                stranded_allowance_sat=remaining, ancestor_bytes_at_last_hop=proof[-1])


def a2_cap_reset(rounds=4):
    h = History()
    start, value, root_script = ROOT, ROOT_VALUE, DEPOSIT
    base, extra = divmod(CAP, 9)
    fees = [base + (1 if k < extra else 0) for k in range(9)]
    walls, s8 = [], {}
    for r in range(rounds):
        man, pin = manifest(start, value, CAP, root_script)
        start, value, share, last, parents = chain(man, pin, start, value, fees, h)
        require(share == 0, 'round exhausts allowance')
        nxt = T416.encode([start], [(value - 1, CHANGE)])
        walls.append(refusal(lambda: T416.review(man, pin, nxt, parents)))
        if r == 0:
            naive, _ = manifest(start, value, CAP, CHANGE)
            s8['naive_genesis'] = refusal(lambda: s8_genesis(naive))
            succ, _ = manifest(start, value, CAP, CHANGE, predecessor=pin)
            s8['cap_successor'] = refusal(lambda: s8_successor(succ, man, pin, last, parents))
        root_script = CHANGE
    require(h.fees == rounds * CAP and all(w == 'ancestry depth' for w in walls), 'cap reset total')
    require(s8 == {'naive_genesis': 'change output needs succession', 'cap_successor': 'succession allowance'}, 's8 refuses reset')
    return dict(rounds=rounds, hops=h.txs, confirmed_fee_sat=h.fees, ratio_to_cap=round(h.fees / CAP, 4),
                old_pin_after_round='ancestry depth', s8_refusals=s8)


def overlap(mode, mutant=None, successor_allowance=CAP):
    man, pin = manifest(ROOT, ROOT_VALUE, CAP, DEPOSIT)
    s8_genesis(man)
    parent = T416.encode([ROOT], OUTS)
    h = History()
    fee, table, _ = T416.review(man, pin, parent, {})
    h.add(parent, fee)
    pid = T416.txid(parent)
    parents = {pid: parent}
    (lv, la), (rv, ra) = table[1], table[2]
    if mode == 'successor':
        man_b, pin_b = manifest((pid, 1), lv, successor_allowance, CHANGE, predecessor=pin)
        why = refusal(lambda: s8_successor(man_b, man, pin, parent, parents, mutant))
    else:
        man_b, pin_b = manifest((pid, 1), lv, successor_allowance, CHANGE)
        why = None if mode == 'raw416' else refusal(lambda: s8_genesis(man_b, mutant))
    right = T416.encode([(pid, 2)], [(rv - ra, PAYEE)])
    got, _, _ = T416.review(man, pin, right, parents)
    h.add(right, got)
    over = None
    if why is None:
        left = T416.encode([(pid, 1)], [(lv - successor_allowance, PAYEE)])
        got, _, _ = T416.review(man_b, pin_b, left, {})
        h.add(left, got)
        plus = T416.encode([(pid, 1)], [(lv - successor_allowance - 1, PAYEE)])
        over = refusal(lambda: T416.review(man_b, pin_b, plus, {}))
    else:
        left = T416.encode([(pid, 1)], [(lv - la, PAYEE)])
        got, _, _ = T416.review(man, pin, left, parents)
        h.add(left, got)
    return dict(admission=why or 'admitted', total_fee_sat=h.fees, parent_fee_sat=fee,
                sibling_shares_sat=[la, ra], second_pin_plus_one=over)


def lineage_checkpoints(rounds=4, hops=8, fee=321):
    h = History()
    man, pin = manifest(ROOT, ROOT_VALUE, CAP, DEPOSIT)
    s8_genesis(man)
    start, value, carried = ROOT, ROOT_VALUE, []
    share = CAP
    for _ in range(rounds):
        start, value, share, last, parents = chain(man, pin, start, value, [fee] * hops, h)
        over_man, _ = manifest(start, value, share + 1, CHANGE, predecessor=pin)
        require(refusal(lambda: s8_successor(over_man, man, pin, last, parents)) == 'succession allowance', 'share+1 refused')
        new, expected = manifest(start, value, share, CHANGE, predecessor=pin)
        require(s8_successor(new, man, pin, last, parents) == expected, 'successor pin')
        carried.append(share)
        man, pin = new, expected
    plus = T416.encode([start], [(value - share - 1, PAYEE)])
    over = refusal(lambda: T416.review(man, pin, plus, {}))
    final = T416.encode([start], [(value - share, PAYEE)])
    got, _, _ = T416.review(man, pin, final, {})
    h.add(final, got)
    require(h.fees == CAP and h.txs == rounds * hops + 1 and over == 'fee outside allowance', 'lineage conserves cap')
    return dict(hops=h.txs, beyond_depth_wall=h.txs > 9, total_fee_sat=h.fees, carried_allowance_sat=carried,
                final_plus_one=over)


def joint_after_succession():
    man, pin = manifest(ROOT, ROOT_VALUE, CAP, DEPOSIT)
    parent = T416.encode([ROOT], OUTS)
    _, table, _ = T416.review(man, pin, parent, {})
    pid = T416.txid(parent)
    parents = {pid: parent}
    (lv, la), (rv, ra) = table[1], table[2]
    man_b, _ = manifest((pid, 1), lv, la, CHANGE, predecessor=pin)
    pin_b = s8_successor(man_b, man, pin, parent, parents)
    joined = T416.encode([(pid, 1), (pid, 2)], [(lv + rv - la - ra, PAYEE)])
    under_a = T416.review(man, pin, joined, parents)[0]
    under_b = refusal(lambda: T416.review(man_b, pin_b, joined, parents))
    require(under_a == la + ra and under_b == 'missing parent', 'joint spend scope')
    return dict(joint_under_predecessor_fee_sat=under_a, joint_under_successor=under_b)


def main():
    a1 = a1_depth_wall()
    a2 = a2_cap_reset()
    a3 = overlap('raw416')
    require(a3['sibling_shares_sat'] == [2899, 5381] and a3['total_fee_sat'] == 2000 + CAP + 5381, 'overlap breach')
    require(a3['second_pin_plus_one'] == 'fee outside allowance', 'second pin bound')
    fixed = overlap('successor', successor_allowance=2899)
    require(fixed['admission'] == 'admitted' and fixed['total_fee_sat'] == CAP, 's8 overlap conserves')
    require(fixed['second_pin_plus_one'] == 'fee outside allowance', 's8 successor boundary')
    cap_succ = overlap('successor', successor_allowance=CAP)
    gen = overlap('genesis')
    require(cap_succ['admission'] == 'succession allowance' and cap_succ['total_fee_sat'] == CAP, 's8 refuses cap successor')
    require(gen['admission'] == 'change output needs succession' and gen['total_fee_sat'] == CAP, 's8 refuses change genesis')
    mutants = {
        'skip_allowance': overlap('successor', mutant='skip_allowance')['total_fee_sat'],
        'compare_amount': overlap('successor', mutant='compare_amount')['total_fee_sat'],
        'no_genesis_guard': overlap('genesis', mutant='no_genesis_guard')['total_fee_sat'],
    }
    require(all(v == a3['total_fee_sat'] > CAP for v in mutants.values()), 'every mutant breaches')
    lineage = lineage_checkpoints()
    joint = joint_after_succession()
    wide = T416.encode([(ROOT[0], i) for i in range(32)], [(1, CHANGE)] * 32)
    out = dict(
        schema='sitoshi/redteam/change-enrollment-succession/1',
        target_sha256=hashlib.sha256(SRC.read_bytes()).hexdigest(),
        cap_sat=CAP,
        a1_depth_wall=a1,
        a2_cap_reset=a2,
        a3_overlapping_enrollment=dict(a3, ratio_to_cap=round(a3['total_fee_sat'] / CAP, 4)),
        s8_fix=dict(overlap_with_share_successor=fixed, cap_successor=cap_succ, change_genesis=gen,
                    lineage=lineage, joint_spend=joint),
        s8_mutants_total_fee_sat=mutants,
        ancestry_bound=dict(max_parents=64, max_fixture_tx_bytes=len(wide), max_ancestor_bytes=64 * len(wide),
                            signer_slot_bytes=8192),
        required_fix=('S8 lineage checkpoint: a successor manifest commits predecessor_pin and the creating txid; '
                      'the signer runs the Turn 416 review on the creating tx under the predecessor and requires '
                      'allowance <= that output share and amount equal; genesis enrollment of the seed-derived change '
                      'script is refused. Successors must be cut before the 8-parent depth limit.'),
        scope=('Pure-Python replay of unmodified Turn 416 review/encode/decode/pin on synthetic fixture '
               'transactions; compatible histories checked for single spend of each outpoint; no bitcoind, '
               'no hardware; S8 is a Red-Team counter-design for Architect to adopt.'),
    )
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS 416 succession: depth limit at hop %d strands %d sat; reset %d sat over %d rounds; overlap %d sat; '
          'S8 holds %d sat over %d hops; 3/3 mutants breach' % (a1['refused_hop'], a1['stranded_allowance_sat'],
          a2['confirmed_fee_sat'], a2['rounds'], a3['total_fee_sat'], lineage['total_fee_sat'], lineage['hops']))


if __name__ == '__main__':
    main()
