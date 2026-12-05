# Red-Team audit of Turn 440's restored join signer (SIT-BIP-0102 / 0103 fee cap).
#
# Loads the unmodified Turn 440 RestoredSigner and replays its honest split / renew / join /
# final sequence offline with a stub wallet (no bitcoind). Attacks:
#   A1  the host supplies the Enrollment object, so the unauthenticated root credit uses
#       whatever cap (and amount, and change script) the host states;
#   A2  re-enrolling enrolled change resets the cap (Turn 437 S8 break, still open on 440);
#   A3  a nonintegral split reviewed under two different remainder rules over-grants.
# Fix: a device-retained enrollment pin binding domain() and the remainder rule, plus an S8-K
# lineage gate on every new enrollment.
import hashlib
import importlib.util
import json
import sys
from dataclasses import replace
from pathlib import Path

import oqs

REPO = Path(__file__).resolve().parents[2]
TARGET = REPO / 'implementation' / 'regtest' / 'sweep_restored_join_issuance.py'
VERIFY_CMD = 'python3 implementation/redteam/sweep_join_enrollment_pin_audit.py'


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


T = load(TARGET, 'turn440_restored_join')
ALG, CAP, Tx, Enrollment, Refused = T.ALG, T.CAP, T.Tx, T.Enrollment, T.Refused
RULE = b'exact-division/v1'


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def p2tr(label):
    return bytes([0x51, 0x20]) + hashlib.sha256(label).digest()


def wallet(method, *args):
    # Stub for the Core wallet: signing is out of scope, txid must match the reviewed tx.
    if method == 'signrawtransactionwithwallet':
        return {'complete': True, 'hex': args[0]}
    if method == 'decoderawtransaction':
        return {'txid': T.sha(T.sha(bytes.fromhex(args[0])))[::-1].hex()}
    raise AssertionError(method)


def pin(enrollment, rule=RULE):
    return T.sha(b'Sitoshi/redteam/enrollment-pin/v1' + bytes(1) + enrollment.domain()
                 + T.short_size(len(rule)) + rule)


def carry(record):
    return int.from_bytes(record.receipt[:8], 'little') if record.receipt else None


class DeviceStore:
    # Host-independent signer storage: enrollment pins, enrolled roots, enrolled change scripts.

    def __init__(self, lineage_gate=True):
        self.pins, self.roots, self.change = set(), set(), set()
        self.lineage_gate = lineage_gate

    def _add(self, e, rule):
        self.pins.add(pin(e, rule))
        self.roots.add(e.root)
        self.change.add(e.change)

    def genesis(self, e, rule=RULE):
        self._add(e, rule)

    def enroll(self, e, funding, parents, rule=RULE):
        txid, index = e.root
        if funding.txid() != txid:
            raise Refused('funding mismatch')
        if not 0 <= index < len(funding.outputs) or funding.outputs[index] != (e.amount, e.change):
            raise Refused('root output')
        if self.lineage_gate:
            for point in funding.inputs:
                if point in self.roots:
                    raise Refused('enrolled lineage')
                parent = parents.get(point[0])
                if parent is None or parent.txid() != point[0] or not 0 <= point[1] < len(parent.outputs):
                    raise Refused('missing funding parent')
                if parent.outputs[point[1]][1] in self.change:
                    raise Refused('enrolled lineage')
        self._add(e, rule)


class PinnedSigner(T.RestoredSigner):
    def __init__(self, enrollment, signer, wallet_fn, store, rule=RULE, check_pin=True):
        if check_pin and pin(enrollment, rule) not in store.pins:
            raise Refused('enrollment pin')
        super().__init__(enrollment, signer, wallet_fn)


def attempt(factory, enrollment, tx, archive):
    try:
        signer = factory(enrollment)
    except Refused as exc:
        return None, str(exc)
    try:
        _, record, fee = signer.authorize(tx, archive)
    except Refused as exc:
        check((signer.wallet_calls, signer.issued) == (0, 0), 'signing before refusal')
        return None, str(exc)
    check(signer.wallet_calls == 1, 'wallet call count')
    return (fee, record), None


def accept(factory, enrollment, tx, archive):
    ok, why = attempt(factory, enrollment, tx, archive)
    check(ok is not None, 'unexpected refusal: ' + str(why))
    return ok


def refuse(factory, enrollment, tx, archive):
    ok, why = attempt(factory, enrollment, tx, archive)
    check(ok is None, 'unexpected acceptance')
    return why


def enroll_try(store, e, funding, parents):
    try:
        store.enroll(e, funding, parents)
    except Refused as exc:
        return str(exc)
    return None


def honest(factory, e, change, recipient):
    rows, refusals = {}, {}

    def go(name, tx, archive):
        fee, record = accept(factory, e, tx, archive)
        rows[name] = {'fee_sat': fee, 'carry_sat': carry(record), 'receipt_bytes': len(record.receipt)}
        return record

    split = Tx((e.root,), ((300_000, change), (98_000, recipient), (600_000, change)))
    initial = go('split', split, {})
    sid = split.txid()
    first = Tx(((sid, 0),), ((298_840, change),))
    second = Tx(((sid, 2),), ((597_480, change),))
    a = go('first_sibling', first, {sid: initial})
    b = go('second_sibling', second, {sid: initial})
    archive = {first.txid(): a, second.txid(): b}
    points = ((first.txid(), 0), (second.txid(), 0))
    joined = first.outputs[0][0] + second.outputs[0][0]
    join = Tx(points, ((joined - 3000, change),))
    refusals['join_one_over'] = refuse(factory, e, replace(join, outputs=((joined - 4601, change),)), archive)
    refusals['missing_second_parent'] = refuse(factory, e, join, {first.txid(): a})
    refusals['substituted_receipt'] = refuse(factory, e, join, {**archive, first.txid(): replace(a, receipt=b.receipt)})
    refusals['edited_carry'] = refuse(factory, e, join, {**archive, first.txid(): replace(a, receipt=T.u64(1601) + a.receipt[8:])})
    refusals['repeated_outpoint'] = refuse(factory, e, replace(join, inputs=(points[0], points[0])), archive)
    merged = go('join', join, archive)
    last = Tx(((join.txid(), 0),), ((join.outputs[0][0] - 1600, recipient),))
    refusals['final_one_over'] = refuse(factory, e, replace(last, outputs=((last.outputs[0][0] - 1, recipient),)), {join.txid(): merged})
    go('final', last, {join.txid(): merged})
    return rows, refusals, {'first': first, 'second': second, 'join': join, 'merged': merged}


def allot(rule, total, amounts):
    eligible = sum(amounts)
    shares = [total * a // eligible for a in amounts]
    r = total - sum(shares)
    k = len(amounts)
    check(0 <= r < k, 'remainder range')
    if rule == 'first':
        shares[0] += r
    elif rule == 'largest':
        shares[max(range(k), key=lambda j: (amounts[j], j))] += r
    elif rule == 'spread_low':
        for j in range(r):
            shares[j] += 1
    elif rule == 'spread_high':
        for j in range(k - r, k):
            shares[j] += 1
    else:
        raise AssertionError(rule)
    check(sum(shares) == total, 'single-rule conservation')
    return shares


def mixed_total(rules, total, amounts):
    per = [allot(r, total, amounts) for r in rules]
    return sum(max(s[i] for s in per) for i in range(len(amounts)))


def main():
    change, recipient, foreign = p2tr(b'enrolled change'), p2tr(b'recipient'), p2tr(b'foreign sender')
    with oqs.Signature(ALG) as generator:
        pk = generator.generate_keypair()
        secret = generator.export_secret_key()
    e = Enrollment(('11' * 32, 0), 1_000_000, change, CAP, pk)
    with oqs.Signature(ALG, secret_key=secret) as provider:
        def plain(enr):
            return T.RestoredSigner(enr, provider, wallet)

        def pinned_factory(store, **kw):
            return lambda enr: PinnedSigner(enr, provider, wallet, store, **kw)

        # Conformance: pinned signer must reproduce Turn 440's honest decisions exactly.
        store = DeviceStore()
        store.genesis(e)
        pf = pinned_factory(store)
        rows_u, ref_u, ctx = honest(plain, e, change, recipient)
        rows_p, ref_p, _ = honest(pf, e, change, recipient)
        check(rows_u == rows_p, 'pinned signer changes honest decisions')
        check(ref_u == ref_p, 'pinned signer changes honest refusals')
        check([r['carry_sat'] for r in rows_u.values()] == [8280, 1600, 3000, 1600, None], 'Turn 440 carries')
        check([r['fee_sat'] for r in rows_u.values()] == [2000, 1160, 2520, 3000, 1600], 'Turn 440 fees')
        check(sum(r['fee_sat'] for r in rows_u.values()) == CAP, 'Turn 440 total')
        check({r['receipt_bytes'] for r in rows_u.values()} == {2428, 0}, 'receipt width')

        # A1: host-stated enrollment fields.
        forged = replace(e, cap=e.amount)
        big = Tx((e.root,), ((e.amount - 4 * CAP, change),))
        drain = Tx((e.root,), ((1, change),))
        fee1, rec1 = accept(plain, forged, big, {})
        fee2, _ = accept(plain, forged, drain, {})
        child = Tx(((big.txid(), 0),), ((big.outputs[0][0] - 500_000, recipient),))
        fee3, _ = accept(plain, forged, child, {big.txid(): rec1})
        check((fee1, carry(rec1), fee2, fee3) == (41_120, 958_880, 999_999, 500_000), 'A1 unmodified')
        under = replace(e, amount=989_720)
        low = Tx((e.root,), ((979_440, change),))
        fee4, _ = accept(plain, under, low, {})
        real4 = e.amount - low.outputs[0][0]
        check((fee4, real4) == (10_280, 20_560), 'A1 amount understatement')
        a1_pinned = {
            'cap': refuse(pf, forged, big, {}),
            'amount': refuse(pf, under, low, {}),
            'change': refuse(pf, replace(e, change=recipient), Tx((e.root,), ((e.amount - CAP, recipient),)), {}),
        }
        check(set(a1_pinned.values()) == {'enrollment pin'}, 'A1 pinned')

        # A2: successor enrollment of the join output (alternative to the final spend).
        join, merged = ctx['join'], ctx['merged']
        base = sum(rows_u[n]['fee_sat'] for n in ('split', 'first_sibling', 'second_sibling', 'join'))
        succ = Enrollment((join.txid(), 0), join.outputs[0][0], change, CAP, pk)
        drain_succ = Tx(((join.txid(), 0),), ((join.outputs[0][0] - CAP, recipient),))
        fee_s, _ = accept(plain, succ, drain_succ, {})
        check((base, base + fee_s) == (8_680, 18_960), 'A2 unmodified successor')
        parents = {ctx['first'].txid(): ctx['first'], ctx['second'].txid(): ctx['second']}
        s_store = DeviceStore()
        s_store.genesis(e)
        sf = pinned_factory(s_store)
        a2_pinned = {
            'unenrolled_successor': refuse(sf, succ, drain_succ, {}),
            'enroll_with_parents': enroll_try(s_store, succ, join, parents),
            'enroll_parents_withheld': enroll_try(s_store, succ, join, {}),
            'lineage_one_over': refuse(sf, e, replace(drain_succ, outputs=((join.outputs[0][0] - 1601, recipient),)), {join.txid(): merged}),
        }
        check(a2_pinned == {'unenrolled_successor': 'enrollment pin', 'enroll_with_parents': 'enrolled lineage',
                            'enroll_parents_withheld': 'missing funding parent', 'lineage_one_over': 'fee budget'}, 'A2 pinned')
        lineage_fee, _ = accept(sf, e, replace(drain_succ, outputs=((join.outputs[0][0] - 1600, recipient),)), {join.txid(): merged})
        check(base + lineage_fee == CAP, 'pinned lineage total')

        def chain(factory, store, hops=4):
            totals, cur, amount, enr, total, stop = [], e.root, e.amount, e, 0, None
            for _ in range(hops):
                tx = Tx((cur,), ((amount - CAP, change),))
                ok, why = attempt(factory, enr, tx, {})
                if ok is None:
                    stop = why
                    break
                total += ok[0]
                totals.append(total)
                cur, amount = (tx.txid(), 0), amount - CAP
                nxt = Enrollment(cur, amount, change, CAP, pk)
                if store is not None:
                    why = enroll_try(store, nxt, tx, {})
                    if why is not None:
                        stop = why
                        break
                enr = nxt
            return totals, stop

        chain_u = chain(plain, None)
        check(chain_u == ([10_280, 20_560, 30_840, 41_120], None), 'chain unmodified')
        c_store = DeviceStore()
        c_store.genesis(e)
        chain_p = chain(pinned_factory(c_store), c_store)
        check(chain_p == ([10_280], 'enrolled lineage'), 'chain pinned')

        # Mutants: each half of the fix is necessary.
        pin_off = pinned_factory(store, check_pin=False)
        m_pin_fee, _ = accept(pin_off, forged, big, {})
        off_store = DeviceStore(lineage_gate=False)
        off_store.genesis(e)
        chain_off = chain(pinned_factory(off_store), off_store)
        check(m_pin_fee == 41_120 and chain_off == ([10_280, 20_560, 30_840, 41_120], None), 'mutants detected')

        # A genuine new deposit is still enrollable with its own cap.
        f_store = DeviceStore()
        f_store.genesis(e)
        ext = Tx((('22' * 32, 0),), ((500_000, foreign),))
        funding = Tx(((ext.txid(), 0),), ((499_000, change),))
        fresh = Enrollment((funding.txid(), 0), 499_000, change, CAP, pk)
        check(enroll_try(f_store, fresh, funding, {ext.txid(): ext}) is None, 'fresh deposit enrollment')
        ff = pinned_factory(f_store)
        spend = Tx(((funding.txid(), 0),), ((499_000 - CAP, recipient),))
        fresh_over = refuse(ff, fresh, replace(spend, outputs=((499_000 - CAP - 1, recipient),)), {})
        fee_f, _ = accept(ff, fresh, spend, {})
        check((fresh_over, fee_f) == ('fee budget', CAP), 'fresh deposit cap')

        # A3: remainder-rule divergence for nonintegral splits.
        r3 = mixed_total(('first', 'largest'), 8_280, [333_333, 333_333, 333_334])
        eq = [10_000] * 32
        r32 = mixed_total(('first', 'largest'), 8_255, eq)
        r32all = mixed_total(('first', 'largest', 'spread_low', 'spread_high'), 8_255, eq)
        check((r3, r32, r32all) == (8_282, 8_286, 8_316), 'remainder divergence')
        r_store = DeviceStore()
        r_store.genesis(e, rule=b'floor/first/v1')
        mismatch = None
        try:
            PinnedSigner(e, provider, wallet, r_store, rule=b'floor/largest/v1')
        except Refused as exc:
            mismatch = str(exc)
        PinnedSigner(e, provider, wallet, r_store, rule=b'floor/first/v1')
        check(mismatch == 'enrollment pin', 'rule binding')

    result = {
        'schema': 'sitoshi/redteam/join-enrollment-pin/1',
        'verify_cmd': VERIFY_CMD,
        'target_sha256': T.sha(TARGET.read_bytes()).hex(),
        'source_sha256': T.sha(Path(__file__).read_bytes()).hex(),
        'honest_turn440_rows': rows_u,
        'honest_refusals': ref_u,
        'a1_unmodified': {'stated_cap_root_fee_sat': fee1, 'forged_carry_sat': carry(rec1),
                          'max_root_fee_sat': fee2, 'forged_child_fee_sat': fee3,
                          'forged_lineage_total_sat': fee1 + fee3,
                          'understated_amount_reviewed_fee_sat': fee4, 'understated_amount_real_fee_sat': real4},
        'a1_pinned_refusals': a1_pinned,
        'a2_unmodified_successor_total_sat': base + fee_s,
        'a2_unmodified_chain_sat': chain_u[0],
        'a2_pinned': a2_pinned,
        'a2_pinned_chain': {'totals_sat': chain_p[0], 'stop': chain_p[1]},
        'mutants': {'pin_off_root_fee_sat': m_pin_fee, 'lineage_gate_off_chain_sat': chain_off[0]},
        'fresh_deposit': {'accepted_fee_sat': fee_f, 'one_over': fresh_over},
        'a3_remainder': {'three_outputs_two_rules_sat': r3, 'carry_3': 8_280,
                         'thirty_two_outputs_two_rules_sat': r32, 'thirty_two_outputs_four_rules_sat': r32all,
                         'carry_32': 8_255, 'rule_mismatch': mismatch},
        'pin_bytes': 32,
        'receipt_bytes': 2428,
        'veto_lift_requires': [
            'R-PIN: the signer refuses any Enrollment whose 32-byte pin (domain() plus remainder rule id) is absent from host-independent device storage; root amount, cap, change script and key are never taken from the host',
            'S8-K gate: a new enrollment needs its funding transaction and every funding parent; refuse if any funding input is an enrolled root or spends an output paying an enrolled change script',
            'S10 remainder rule: exactly one canonical rule id, bound into the pin, before any nonintegral split is signed',
            'Integration: Turn 440 must run with R-PIN and S8-K against bitcoind; the ML-DSA spend digest must commit reviewed prevout amounts (BIP341-style) so a host-understated amount yields an invalid signature',
        ],
        'scope': 'Offline replay of the unmodified Turn 440 RestoredSigner with host liboqs ML-DSA-44 and a stub wallet (no bitcoind, no mining). Synthetic outpoints. The device store is assumed to survive restore independently of the host. Payments to non-change wallet addresses that are later enrolled are treated as new deposits that need device confirmation; that residual is not closed here.',
    }
    print(json.dumps(result, indent=1, sort_keys=True, default=list))
    print('PASS join enrollment pin: host cap root fee %d sat (max %d), successor %d sat, chain %s; pinned honest total %d, chain %s, rule mismatch %s; remainder %d/%d/%d'
          % (fee1, fee2, base + fee_s, chain_u[0], CAP, chain_p, mismatch, r3, r32, r32all))


if __name__ == '__main__':
    main()
