'''Red-Team: re-enrollment and split-equivocation attacks on the Turn 430 and Turn 431 sweep fee reviewers.

Loads the unmodified Turn 430 reverse-stream reviewer and the unmodified Turn 431
mixed-branch reviewer and asserts three results.
A. Turn 430 is keyless and linear, so it is immune to the S9 receipt-key attack and
   refuses split change, but a change output re-enrolled as a fresh enrollment resets
   the cap: 4 successive enrollments pay 41,120 sat against 10,280.
B. Turn 431 signs a carry per outpoint. Two issuances that each pass the S9 sum rule
   let a restored reviewer pay 2,000 + 2 x 8,280 = 18,560 sat from one split parent.
C. Fixes. S8-K walks through successor roots to the genesis enrollment and a
   funding-parent gate refuses fresh enrollment of enrolled change. S10 receipts sign
   only the parent remaining total and the reviewer recomputes each share. Both hold
   10,280 sat and reproduce the original honest decisions. S10 without the S9 issuer
   gate still admits 12,280 sat, so S8, S9 and S10 are all required.
Run from the repository root. Needs liboqs-python.
'''
import hashlib
import importlib.util
import io
import itertools
import json
import struct
import sys
from functools import lru_cache
from pathlib import Path

import oqs

REPO = Path(__file__).resolve().parents[2]
T430 = REPO / 'implementation/crypto/sweep_reverse_stream_recovery.py'
T431 = REPO / 'implementation/consensus/sweep_mixed_branch_restore.py'
S10_TAG = b'Sitoshi/redteam/s10-parent-total/v1\x00'
WHOLE = 0xFFFFFFFF


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def refusal(action):
    try:
        action()
    except ValueError as exc:
        return str(exc)
    raise AssertionError('accepted a case that must be refused')


def expect(action, reason):
    got = refusal(action)
    assert got == reason, (got, reason)
    return got


# ---------------- Part A: Turn 430 reverse-stream reviewer ----------------

def review_succession(m, manifest, candidate, archive, limit):
    # S8-K: manifest maps root outpoint -> (Enrollment, predecessor root or None).
    # Successor roots are walked through; only a genesis root ends the walk.
    R = m.Refused
    current = m.parse(candidate, m.CHANGE)
    max_cap = max(e.cap for e, _ in manifest.values())
    total = parents = archive_bytes = crossed = 0
    while True:
        entry = manifest.get(current.prevout)
        genesis = entry is not None and entry[1] is None
        if genesis:
            input_value = entry[0].amount
        else:
            if parents >= limit:
                raise R('review work limit')
            size = int.from_bytes(m.exact(archive, 2), 'little')
            if not 1 <= size <= m.MAX_RECORD:
                raise R('parent record size')
            raw = m.exact(archive, size)
            if m.txid(raw) != current.prevout[:32]:
                raise R('parent txid')
            parent = m.parse(raw, m.CHANGE)
            if parent.change_index != int.from_bytes(current.prevout[32:], 'little'):
                raise R('prevout is not enrolled change')
            if entry is not None:
                if entry[0].amount != parent.change_value:
                    raise R('successor amount')
                crossed += 1
            input_value = parent.change_value
            parents += 1
            archive_bytes += 2 + size
        fee = input_value - current.total_out
        if fee < 0:
            raise R('negative fee')
        total += fee
        if total > max_cap:
            raise R('lineage fee cap')
        if genesis:
            break
        current = parent
    if archive.read(1):
        raise R('extra evidence')
    if total > entry[0].cap:
        raise R('lineage fee cap')
    return {'parents': parents, 'archive_bytes': archive_bytes, 'compatible_fee_sat': total, 'successor_roots_crossed': crossed}


def enroll_fresh(m, manifest, funding_raw, funding_parent_raw):
    # Gate: an outpoint may be enrolled with a fresh cap only if its funding
    # transaction does not spend an enrolled root or enrolled change.
    spent = m.parse(funding_raw, m.CHANGE).prevout
    if spent in manifest:
        raise m.Refused('successor required')
    if funding_parent_raw is None:
        raise m.Refused('missing funding parent')
    if m.txid(funding_parent_raw) != spent[:32]:
        raise m.Refused('parent txid')
    if m.parse(funding_parent_raw, m.CHANGE).change_index == int.from_bytes(spent[32:], 'little'):
        raise m.Refused('successor required')
    return True


def part_a(m):
    e1 = m.ROOT
    cap = e1.cap

    def empty():
        return io.BytesIO(b'')

    def outpoint(raw, index):
        return m.txid(raw) + struct.pack('<I', index)

    def hop(enr, fee):
        change = enr.amount - 1200 - fee
        raw = m.encode(enr.outpoint, [(1200, m.PAY), (change, m.CHANGE)])
        return raw, m.Enrollment(outpoint(raw, 1), change, cap, m.CHANGE)

    # A1: unmodified Turn 430, each change output re-enrolled with a fresh cap.
    chain, hops, fees = [e1], [], []
    for _ in range(4):
        raw, nxt = hop(chain[-1], cap)
        result = m.review(chain[-1], raw, empty(), 0)
        assert result['compatible_fee_sat'] == cap and result['candidate_fee_sat'] == cap
        fees.append(result['candidate_fee_sat'])
        hops.append(raw)
        chain.append(nxt)
    cumulative = [sum(fees[:k + 1]) for k in range(4)]
    assert cumulative == [10280, 20560, 30840, 41120]
    genesis_refusal = expect(lambda: m.review(e1, hops[1], io.BytesIO(m.record(hops[0])), 1), 'lineage fee cap')

    split = m.encode(e1.outpoint, [(2000, m.CHANGE), (e1.amount - 2003, m.CHANGE)])
    split_child = m.encode(outpoint(split, 0), [(1999, m.PAY)])
    split_refusal = expect(lambda: m.review(e1, split_child, io.BytesIO(m.record(split)), 1), 'split change')

    # A2: boundary. 10,000 sat spent under genesis, then a successor enrollment.
    raw_b, e2b = hop(e1, 10000)

    def cand(fee):
        return m.encode(e2b.outpoint, [(e2b.amount - fee, m.PAY)])

    unmodified = m.review(e2b, cand(cap), empty(), 0)
    assert unmodified['compatible_fee_sat'] == cap
    unmodified_total = 10000 + unmodified['candidate_fee_sat']
    assert unmodified_total == 20280

    succ = {e1.outpoint: (e1, None), e2b.outpoint: (e2b, e1.outpoint)}

    def arc():
        return io.BytesIO(m.record(raw_b))

    ok = review_succession(m, succ, cand(280), arc(), 1)
    assert ok['compatible_fee_sat'] == 10280 and ok['successor_roots_crossed'] == 1
    s8k = {
        'exact_280_total_sat': ok['compatible_fee_sat'],
        'one_over_281': expect(lambda: review_succession(m, succ, cand(281), arc(), 1), 'lineage fee cap'),
        'fresh_cap_10280': expect(lambda: review_succession(m, succ, cand(cap), arc(), 1), 'lineage fee cap'),
        'host_withholds_parent': expect(lambda: review_succession(m, succ, cand(280), empty(), 1), 'truncated evidence'),
    }

    chain_manifest = {chain[0].outpoint: (chain[0], None)}
    for k in range(1, 4):
        chain_manifest[chain[k].outpoint] = (chain[k], chain[k - 1].outpoint)
    first = review_succession(m, chain_manifest, hops[0], empty(), 0)
    assert first['compatible_fee_sat'] == cap
    s8k['chain_hop2'] = expect(lambda: review_succession(m, chain_manifest, hops[1], io.BytesIO(m.record(hops[0])), 1), 'lineage fee cap')
    s8k['chain_max_total_sat'] = first['compatible_fee_sat']

    # Mutant: successor recorded as a fresh genesis. The breach returns, so the gate is required.
    fresh_mutant = {e1.outpoint: (e1, None), e2b.outpoint: (e2b, None)}
    mutant = review_succession(m, fresh_mutant, cand(cap), empty(), 0)
    assert mutant['compatible_fee_sat'] == cap
    mutant_total = 10000 + mutant['compatible_fee_sat']
    assert mutant_total == 20280

    gate_manifest = {e1.outpoint: (e1, None)}
    ext_parent = m.encode(hashlib.sha256(b'redteam external coin').digest() + bytes(4), [(3000000, m.PAY)])
    deposit = m.encode(m.txid(ext_parent) + bytes(4), [(2999000, m.CHANGE)])
    gate = {
        'root_change': expect(lambda: enroll_fresh(m, gate_manifest, hops[0], None), 'successor required'),
        'deeper_change': expect(lambda: enroll_fresh(m, gate_manifest, hops[1], hops[0]), 'successor required'),
        'missing_parent': expect(lambda: enroll_fresh(m, gate_manifest, deposit, None), 'missing funding parent'),
        'wrong_parent': expect(lambda: enroll_fresh(m, gate_manifest, deposit, hops[0]), 'parent txid'),
        'external_deposit_accepted': enroll_fresh(m, gate_manifest, deposit, ext_parent),
    }

    equivalence = []
    for depth in (0, 9, 33):
        candidate, one_over, payload = m.fixture(depth)
        base = m.review(e1, candidate, io.BytesIO(payload), depth)
        mine = review_succession(m, gate_manifest, candidate, io.BytesIO(payload), depth)
        assert (mine['parents'], mine['archive_bytes'], mine['compatible_fee_sat']) == (base['parents'], base['archive_bytes'], base['compatible_fee_sat'])
        expect(lambda: review_succession(m, gate_manifest, one_over, io.BytesIO(payload), depth), 'lineage fee cap')
        equivalence.append(depth)

    return {
        'unmodified_reenrollment_cumulative_sat': cumulative,
        'unmodified_genesis_review_of_hop2': genesis_refusal,
        'unmodified_split_change': split_refusal,
        'unmodified_boundary_total_sat': unmodified_total,
        's8k': s8k,
        'fresh_manifest_mutant_total_sat': mutant_total,
        'fresh_enrollment_gate': gate,
        'turn430_fixture_equivalence_depths': equivalence,
    }


# ---------------- Part B: Turn 431 mixed-branch reviewer ----------------

def reviewer_s10(m, data, pk, verifier):
    records, receipts = m.unpack(data)
    pin = m.enrollment(pk)
    width = verifier.details['length_signature']

    @lru_cache(maxsize=None)
    def whole(ident):
        raw = records.get(ident)
        m.check(raw is not None, 'missing parent')
        inputs, amounts = m.decode_tx(raw)
        key = (ident, WHOLE)
        if key in receipts:
            receipt = receipts[key]
            m.check(len(receipt) == 8 + width, 'receipt width')
            m.check(verifier.verify(S10_TAG + pin + ident + receipt[:8], receipt[8:], pk), 'checkpoint signature')
            total = int.from_bytes(receipt[:8], 'little')
            m.check(total <= min(m.BUDGET, sum(amounts)), 'checkpoint range')
            return tuple(amounts), total
        return tuple(amounts), m.remaining([state(p) for p in inputs], amounts)

    def state(point):
        if point == m.ROOT:
            return m.FUNDING_VALUE, m.BUDGET
        amounts, total = whole(point[0])
        m.check(point[1] < len(amounts), 'output index')
        m.check(len(set(amounts)) == 1 and total % len(amounts) == 0, 'noncanonical split')
        return amounts[point[1]], total // len(amounts)

    return state


def review_s10(m, data, child, pk, verifier):
    state = reviewer_s10(m, data, pk, verifier)
    inputs, amounts = m.decode_tx(child)
    return m.remaining([state(p) for p in inputs], amounts)


def s10_packet(m, records, tips, receipts):
    needed = {}

    def visit(point):
        if point == m.ROOT:
            return
        needed[point[0]] = records[point[0]]
        if (point[0], WHOLE) not in receipts:
            for previous in m.decode_tx(records[point[0]])[0]:
                visit(previous)

    for point in tips:
        visit(point)
    return m.packet(needed, receipts)


def part_b(m):
    records, tips = m.fixture()
    split_raw = m.encode_tx([m.ROOT], [1000000, 1000000])
    split = m.txid(split_raw)
    assert split in records
    with oqs.Signature(m.ALG) as signer, oqs.Signature(m.ALG) as verifier:
        pk = signer.generate_keypair()
        pin = m.enrollment(pk)
        history = m.reviewer(m.packet(records, {}), pk, verifier)
        share = history((split, 0))[1]
        parent_total = 2 * share
        assert (share, parent_total) == (4140, 8280)

        def per_output(shares):
            assert sum(shares) == parent_total  # passes the S9 total-residual rule
            out = {}
            for index, value in enumerate(shares):
                field = struct.pack('<Q', value)
                out[(split, index)] = field + signer.sign(m.receipt_message(pin, (split, index), field))
            return out

        issuances = [per_output([parent_total, 0]), per_output([0, parent_total])]
        children = [m.encode_tx([(split, i)], [1000000 - parent_total]) for i in range(2)]
        for i in range(2):
            data = m.packet({split: split_raw}, {(split, i): issuances[i][(split, i)]})
            assert m.review(data, children[i], pk, verifier) == 0
        equivocation_total = 2000 + 2 * parent_total
        assert equivocation_total == 18560
        bare = m.packet({split: split_raw}, {})
        history_refusals = [expect(lambda c=c: m.review(bare, c, pk, verifier), 'fee outside allowance') for c in children]

        def s10_sign(ident, total):
            field = struct.pack('<Q', total)
            return field + signer.sign(S10_TAG + pin + ident + field)

        def s10_issue(ident, total, history_total):
            m.check(total == history_total, 'S9 issuer conformance')
            return s10_sign(ident, total)

        honest = s10_issue(split, parent_total, parent_total)
        s10_data = m.packet({split: split_raw}, {(split, WHOLE): honest})
        s10_refusals = [expect(lambda c=c: review_s10(m, s10_data, c, pk, verifier), 'fee outside allowance') for c in children]
        fair = [m.encode_tx([(split, i)], [1000000 - share]) for i in range(2)]
        assert all(review_s10(m, s10_data, c, pk, verifier) == 0 for c in fair)
        s10_total = 2000 + 2 * share
        assert s10_total == 10280
        over_share = m.encode_tx([(split, 0)], [1000000 - share - 1])
        over_share_refusal = expect(lambda: review_s10(m, s10_data, over_share, pk, verifier), 'fee outside allowance')

        gate_refusal = expect(lambda: s10_issue(split, m.BUDGET, parent_total), 'S9 issuer conformance')
        loose = m.packet({split: split_raw}, {(split, WHOLE): s10_sign(split, m.BUDGET)})
        loose_children = [m.encode_tx([(split, i)], [1000000 - m.BUDGET // 2]) for i in range(2)]
        assert all(review_s10(m, loose, c, pk, verifier) == 0 for c in loose_children)
        loose_total = 2000 + m.BUDGET
        assert loose_total == 12280
        oversized = m.packet({split: split_raw}, {(split, WHOLE): s10_sign(split, 2 * parent_total)})
        range_refusal = expect(lambda: review_s10(m, oversized, children[0], pk, verifier), 'checkpoint range')
        foreign = m.packet({split: split_raw}, {(split, WHOLE): issuances[0][(split, 0)]})
        domain_refusal = expect(lambda: review_s10(m, foreign, fair[0], pk, verifier), 'checkpoint signature')

        paid = 2000 + 44 * 50
        limit = m.BUDGET - paid
        joined = m.FUNDING_VALUE - paid
        exact = m.encode_tx(tips, [joined - limit])
        under = m.encode_tx(tips, [joined - limit + 1])
        over = m.encode_tx(tips, [joined - limit - 1])
        per_point, whole_tx, tip_carries = {}, {}, []
        for tip in tips:
            carry = history(tip)[1]
            tip_carries.append(carry)
            field = struct.pack('<Q', carry)
            per_point[tip] = field + signer.sign(m.receipt_message(pin, tip, field))
            whole_tx[(tip[0], WHOLE)] = s10_issue(tip[0], carry, carry)
        assert tip_carries == [3940, 2140] and limit == 6080
        rows = []
        for flags in itertools.product((False, True), repeat=2):
            chosen = [t for t, f in zip(tips, flags) if f]
            old = m.recovery_packet(records, tips, {t: per_point[t] for t in chosen})
            new = s10_packet(m, records, tips, {(t[0], WHOLE): whole_tx[(t[0], WHOLE)] for t in chosen})
            assert len(old) == len(new)
            assert m.review(old, exact, pk, verifier) == 0
            assert review_s10(m, new, exact, pk, verifier) == 0
            assert review_s10(m, new, under, pk, verifier) == 1
            expect(lambda: review_s10(m, new, over, pk, verifier), 'fee outside allowance')
            rows.append({'short_checkpoint': flags[0], 'long_checkpoint': flags[1], 'packet_bytes_turn431': len(old), 'packet_bytes_s10': len(new)})
        sig_bytes = verifier.details['length_signature']

    return {
        'split_share_sat': share,
        'split_parent_total_sat': parent_total,
        'unmodified_equivocation_total_sat': equivocation_total,
        'history_path_refusals': history_refusals,
        's10_total_sat': s10_total,
        's10_full_carry_refusals': s10_refusals,
        's10_one_over_share': over_share_refusal,
        's10_without_s9_total_sat': loose_total,
        's9_issuer_gate': gate_refusal,
        's10_oversized_total': range_refusal,
        's10_domain_separation': domain_refusal,
        'join_limit_sat': limit,
        'tip_carries_sat': tip_carries,
        'conformance_rows': rows,
        'receipt_bytes': 8 + sig_bytes,
    }


def main():
    m430 = load('turn430_reverse_stream', T430)
    m431 = load('turn431_mixed_branch', T431)
    a = part_a(m430)
    b = part_b(m431)
    matrix = {
        'turn430_unmodified': {'reenrollment_4x_sat': a['unmodified_reenrollment_cumulative_sat'][-1], 'boundary_sat': a['unmodified_boundary_total_sat'], 'split_change': a['unmodified_split_change'], 'receipt_key': 'not applicable (keyless)'},
        'turn430_s8k_plus_gate': {'max_total_sat': a['s8k']['exact_280_total_sat'], 'fresh_manifest_without_gate_sat': a['fresh_manifest_mutant_total_sat']},
        'turn431_unmodified': {'split_equivocation_sat': b['unmodified_equivocation_total_sat']},
        'turn431_s10_with_s9': {'max_total_sat': b['s10_total_sat']},
        'turn431_s10_without_s9': {'max_total_sat': b['s10_without_s9_total_sat']},
    }
    out = {
        'schema': 'sitoshi/redteam/succession-split-reviewers/1',
        'cap_sat': 10280,
        'turn430': a,
        'turn431': b,
        'matrix': matrix,
        'veto_lift_requires': [
            'S8: successor enrollments inherit the predecessor residual; keyless form S8-K walks successor roots to genesis and the signer refuses fresh enrollment of an outpoint whose funding parent output is enrolled change or an enrolled root',
            'S9: receipts signed only by the in-signer enrolled key, and the issuer reproduces the keyless history total before signing',
            'S10: receipts sign one remaining total per parent transaction; the reviewer recomputes each output share',
        ],
        'scope': 'Pure-Python replay of unmodified Turn 430 review/parse/encode/fixture and Turn 431 fixture/packet/unpack/reviewer/review/recovery_packet with host liboqs ML-DSA-44. Synthetic stripped transactions; compatibility means each outpoint is spent once. The enrollment gate covers single-input funding transactions only. Value routed to an outside address and returned is a payment and a new deposit, outside the fee cap. No bitcoind, no hardware.',
        'source_sha256': sha(Path(__file__)),
        'targets': {'turn430': sha(T430), 'turn431': sha(T431)},
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS succession/split: Turn 430 re-enrollment %s sat, boundary %s; S8-K holds %s (fresh mutant %s); Turn 431 equivocation %s sat; S10+S9 holds %s, S10 alone %s; %d conformance rows byte-equal' % (
        a['unmodified_reenrollment_cumulative_sat'], a['unmodified_boundary_total_sat'], a['s8k']['exact_280_total_sat'], a['fresh_manifest_mutant_total_sat'],
        b['unmodified_equivocation_total_sat'], b['s10_total_sat'], b['s10_without_s9_total_sat'], len(b['conformance_rows'])))


if __name__ == '__main__':
    main()
