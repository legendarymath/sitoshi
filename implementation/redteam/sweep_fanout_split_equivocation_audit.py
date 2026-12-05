'''Red-Team audit: Turn 427 signs per-output fee allowances, but nothing pins HOW the
parent's carry is divided among its change outputs.

Turn 427 (implementation/consensus/sweep_checkpoint_fanout.py) issue() only requires that the
signed shares sum to the carry. A stateless reviewer accepts any validly signed receipt. So one
enrolled key (even inside the signer, as S9 requires) can sign several conserving partitions of
the same parent, and a restored signer claims the largest share per output:

  E1 two conforming builds: Turn 427's rank-weighted rule and Turn 416's amount-proportional
     split_allowance() both conserve the carry and both pass Turn 424's S9(b) gate, which checks
     only the transaction-level residual. Mixed receipts exceed the carry.
  E2 host-directed split: a signer that lets the host choose the allocation signs
     [carry, 0, ...], [0, carry, ...], ... ; n compatible children pay n x carry.

Proposed fix S10 (canonical derived split): the receipt signs only the parent's residual R;
the reviewer recomputes every output's share as Turn 416 split_allowance(R, outputs, change).
Vector receipts are accepted only if they equal that canonical split. Per-output signed values
cannot be checked for canonicality and are retired. Turn 427 and Turn 416 are loaded and called
unmodified.
'''
import dataclasses
import hashlib
import importlib.util
import json
import statistics
import struct
import time
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


F, F_SHA = load('turn427', 'implementation/consensus/sweep_checkpoint_fanout.py')
S, S_SHA = load('turn416', 'implementation/crypto/sweep_split_change_restoration.py')
CARRY, CHANGE, PAYEE, PIN = F.CARRY, F.CHANGE, F.PAYEE, F.PIN
FANOUTS = (2, 8, 32)
COMPACT = b'Sitoshi/redteam/s10/residual/v1\x00'


def check(cond, msg):
    if not cond:
        raise AssertionError(msg)


def refusal(fn):
    try:
        fn()
    except ValueError as exc:
        return str(exc)
    return None


def canonical(parent, residual):
    shares = S.split_allowance(residual, list(parent.outputs), CHANGE)
    return {i: shares[i] for i in parent.change_indices()}


def vector_values(parent, payload):
    idx = parent.change_indices()
    return {i: struct.unpack_from('<Q', payload, 8 * p)[0] for p, i in enumerate(idx)}


# ---------------- reviewers over the Turn 427 vector format ----------------

def r_turn427(verifier, pk, sb, parent, selected, payload):
    return F.review(verifier, pk, parent, PIN, selected, payload, 'per_parent', sb)[0]


def r_amount_capped(verifier, pk, sb, parent, selected, payload):
    F.review(verifier, pk, parent, PIN, selected, payload, 'per_parent', sb)
    vals = vector_values(parent, payload)
    if any(vals[i] > parent.outputs[i][0] for i in vals):
        raise ValueError('amount cap')
    return tuple(vals[i] for i in selected)


def r_position_index(verifier, pk, sb, parent, selected, payload):
    F.review(verifier, pk, parent, PIN, selected, payload, 'per_parent', sb)
    vals = vector_values(parent, payload)
    full = S.split_allowance(sum(vals.values()), list(parent.outputs), CHANGE)
    want = {i: full[p] for p, i in enumerate(parent.change_indices())}
    if vals != want:
        raise ValueError('noncanonical split')
    return tuple(vals[i] for i in selected)


def r_s10_strict(verifier, pk, sb, parent, selected, payload):
    F.review(verifier, pk, parent, PIN, selected, payload, 'per_parent', sb)
    vals = vector_values(parent, payload)
    want = canonical(parent, sum(vals.values()))
    if vals != want:
        raise ValueError('noncanonical split')
    return tuple(want[i] for i in selected)


REVIEWERS = {'turn427_unchecked': r_turn427, 'amount_capped': r_amount_capped,
             'position_index': r_position_index, 's10_strict': r_s10_strict}
MUTANTS = ('turn427_unchecked', 'amount_capped', 'position_index')


# ---------------- S10 compact receipt: residual only ----------------

def issue_compact(signer, parent, residual):
    body = F.u64(residual)
    return body + signer.sign(COMPACT + F.context(parent, PIN) + body)


def s10_compact(verifier, pk, sb, parent, selected, payload):
    idx = parent.change_indices()
    if not selected or tuple(sorted(set(selected))) != tuple(selected):
        raise ValueError('selection order or duplicate')
    if any(i not in idx for i in selected):
        raise ValueError('ineligible output')
    if len(payload) != 8 + sb:
        raise ValueError('receipt length')
    if not verifier.verify(COMPACT + F.context(parent, PIN) + payload[:8], payload[8:], pk):
        raise ValueError('receipt signature')
    shares = canonical(parent, struct.unpack('<Q', payload[:8])[0])
    return tuple(shares[i] for i in selected)


def boundary(amounts):
    fee = sum(amounts)
    check(F.fee_allowed(amounts, fee) and not F.fee_allowed(amounts, fee + 1), 'exact boundary')
    return fee


def best_total(fn, verifier, pk, sb, parent, payloads):
    total, spent = 0, set()
    for v in parent.change_indices():
        best = 0
        for payload in payloads:
            try:
                amounts = fn(verifier, pk, sb, parent, (v,), payload)
            except ValueError:
                continue
            best = max(best, boundary(amounts))
        check(v not in spent, 'children compatible')
        spent.add(v)
        total += best
    return total


def main():
    attacks, s10_rows, mutants = {}, {}, {m: {'totals': {}, 'honest_refused_at': []} for m in MUTANTS}
    with oqs.Signature(F.ALGORITHM) as signer, oqs.Signature(F.ALGORITHM) as verifier:
        pk = signer.generate_keypair()
        sb = verifier.details['length_signature']
        for n in FANOUTS:
            parent, rank = F.fixture(n)
            idx = parent.change_indices()
            prop = canonical(parent, CARRY)
            check(sum(prop.values()) == CARRY and prop != rank, 'two conserving splits differ')
            issued = {'rank_rule_turn427': F.issue(signer, parent, rank),
                      'amount_rule_turn416': F.issue(signer, parent, prop)}
            for j in idx:
                issued['directed_%d' % j] = F.issue(signer, parent, {i: (CARRY if i == j else 0) for i in idx})
            residuals = {sum(vector_values(parent, vec).values()) for _, vec in issued.values()}
            check(residuals == {CARRY}, 'every issuance has the tx-level residual an S9(b) gate checks')
            row = {}
            pools = {'two_conforming_builds': ['rank_rule_turn427', 'amount_rule_turn416'],
                     'host_directed': [k for k in issued if k.startswith('directed_')]}
            for label, pool in pools.items():
                for mode in ('per_output', 'per_parent'):
                    total = 0
                    for v in idx:
                        best = 0
                        for k in pool:
                            records, vector = issued[k]
                            payload = records[v] if mode == 'per_output' else vector
                            amounts, _ = F.review(verifier, pk, parent, PIN, (v,), payload, mode, sb)
                            best = max(best, boundary(amounts))
                        total += best
                    row['%s/%s' % (label, mode)] = total
            for mode in ('per_output', 'per_parent'):
                check(row['host_directed/' + mode] == n * CARRY, 'host-directed n x carry')
                check(row['two_conforming_builds/' + mode] > CARRY, 'conforming builds exceed carry')
            check(row['two_conforming_builds/per_output'] == row['two_conforming_builds/per_parent'], 'modes agree')
            if n == 2:
                check(row['two_conforming_builds/per_parent'] == 9658, 'n=2 mixed builds 9658 sat')
            attacks[str(n)] = dict(row, ratio_host_directed=n, ratio_two_builds=round(row['two_conforming_builds/per_parent'] / CARRY, 4))

            vectors = [vec for _, vec in issued.values()]
            totals = {}
            for name, fn in REVIEWERS.items():
                totals[name] = best_total(fn, verifier, pk, sb, parent, vectors)
                honest_ok = True
                for v in idx:
                    try:
                        honest_ok &= fn(verifier, pk, sb, parent, (v,), issued['amount_rule_turn416'][1])[0] == prop[v]
                    except ValueError:
                        honest_ok = False
                if name in MUTANTS:
                    mutants[name]['totals'][str(n)] = totals[name]
                    if not honest_ok:
                        mutants[name]['honest_refused_at'].append(n)
                else:
                    check(honest_ok, 's10 accepts canonical receipt')
            check(totals['s10_strict'] == CARRY, 's10 strict holds carry')
            compact = issue_compact(signer, parent, CARRY)
            got = s10_compact(verifier, pk, sb, parent, idx, compact)
            check(dict(zip(idx, got)) == prop and boundary(got) == CARRY, 's10 compact holds carry')
            s10_rows[str(n)] = dict(strict_vector_total_sat=totals['s10_strict'], compact_total_sat=sum(got),
                                   rank_rule_refusal=refusal(lambda: r_s10_strict(verifier, pk, sb, parent, (idx[-1],), issued['rank_rule_turn427'][1])),
                                   directed_refusal=refusal(lambda: r_s10_strict(verifier, pk, sb, parent, (idx[0],), issued['directed_%d' % idx[0]][1])),
                                   bytes=dict(s10_compact=len(compact), turn427_per_parent=len(issued['amount_rule_turn416'][1]),
                                              turn427_per_output_all=n * (8 + sb)))
            check(s10_rows[str(n)]['rank_rule_refusal'] == 'noncanonical split' and
                  s10_rows[str(n)]['directed_refusal'] == 'noncanonical split', 's10 refusals')

        for name in MUTANTS:
            m = mutants[name]
            m['breach'] = any(t > CARRY for t in m['totals'].values())
            m['detected'] = m['breach'] or bool(m['honest_refused_at'])
            check(m['detected'], name + ' detected')
        check(mutants['turn427_unchecked']['totals'] == {str(n): n * CARRY for n in FANOUTS}, 'unchecked breach')
        check(mutants['amount_capped']['breach'], 'amount cap insufficient')

        p8, _ = F.fixture(8)
        c8 = issue_compact(signer, p8, CARRY)
        payee = next(i for i, (_, s) in enumerate(p8.outputs) if s == PAYEE)
        p1, s1 = F.fixture(1)
        _, v1 = F.issue(signer, p1, s1)
        check(len(v1) == 8 + sb, 'n=1 vector has compact length')
        controls = dict(
            altered_residual=refusal(lambda: s10_compact(verifier, pk, sb, p8, (p8.change_indices()[0],), bytes([c8[0] ^ 1]) + c8[1:])),
            replacement_parent=refusal(lambda: s10_compact(verifier, pk, sb, dataclasses.replace(p8, locktime=1), (p8.change_indices()[0],), c8)),
            external_payee=refusal(lambda: s10_compact(verifier, pk, sb, p8, (payee,), c8)),
            vector_receipt_as_compact=refusal(lambda: s10_compact(verifier, pk, sb, p1, p1.change_indices(), v1)),
            truncated=refusal(lambda: s10_compact(verifier, pk, sb, p8, (p8.change_indices()[0],), c8[:-1])))
        check(controls == dict(altered_residual='receipt signature', replacement_parent='receipt signature',
                               external_payee='ineligible output', vector_receipt_as_compact='receipt signature',
                               truncated='receipt length'), 'compact controls')

        p416 = F.Parent(((1_000_000, PAYEE), (1_400_000, CHANGE), (2_598_000, CHANGE)))
        got416 = s10_compact(verifier, pk, sb, p416, (1, 2), issue_compact(signer, p416, CARRY))
        check(got416 == (2899, 5381), 'reproduces Turn 416 measured sibling shares')
        edge = F.Parent(((0, CHANGE), (5000, CHANGE), (90000, PAYEE)))
        got_edge = s10_compact(verifier, pk, sb, edge, (0, 1), issue_compact(signer, edge, CARRY))
        check(got_edge == (0, 5000), 'zero-value change gets 0; carry capped by change value')

        p32, _ = F.fixture(32)
        idx32 = p32.change_indices()
        c32 = issue_compact(signer, p32, CARRY)
        _, vec32 = F.issue(signer, p32, canonical(p32, CARRY))
        timing = {'s10_compact': [], 's10_strict_vector': []}
        for it in range(22):
            for name, fn, payload in (('s10_compact', s10_compact, c32), ('s10_strict_vector', r_s10_strict, vec32)):
                t0 = time.perf_counter_ns()
                fn(verifier, pk, sb, p32, idx32, payload)
                if it:
                    timing[name].append(time.perf_counter_ns() - t0)
        timing = {k: int(statistics.median(v)) for k, v in timing.items()}

    out = dict(
        schema='sitoshi/redteam/fanout-split-equivocation/1',
        targets={'turn427': F_SHA, 'turn416': S_SHA},
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        liboqs=oqs.oqs_version(), carry_sat=CARRY, signature_bytes=sb,
        attacks_unmodified_turn427=attacks,
        s9_gap='every equivocating issuance has tx-level residual %d sat, the only quantity the Turn 424 S9(b) gate compares' % CARRY,
        s10=dict(rows=s10_rows, controls=controls, turn416_cross_check_sat=list(got416), edge_case_sat=list(got_edge),
                 median_review_ns_32_outputs=timing),
        s10_mutants=mutants,
        required_fix=('S10: a sweep fee receipt signs only the parent residual R (8 bytes) under a dedicated domain tag; the '
                      'reviewer derives every change output share as split_allowance(R, outputs, change) from the txid-checked '
                      'stripped parent (largest remainder by amount, index tie-break, capped by change value, zero-value change '
                      'gets 0). Signed per-output values are retired; vector receipts are accepted only if equal to the canonical split. '
                      'S9(b) gate must add per-output vectors (the 2899/5381 and zero-value edge rows here).'),
        scope=('Pure-Python replay of unmodified Turn 427 fixture/issue/review and Turn 416 split_allowance with host liboqs '
               'ML-DSA-44; synthetic stripped parents; one key (S9 in-signer key assumed honest-format, issuance rule varies); '
               'compatibility = distinct outpoints of one parent. No bitcoind, no hardware.'))
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS 427 split equivocation: host-directed %s sat; two S9-passing builds %s sat; S10 holds %d sat at fanouts %s; '
          'mutants detected %s; Turn 416 shares %s; S10 32-output receipt %d B vs %d B' % (
              [attacks[str(n)]['host_directed/per_parent'] for n in FANOUTS],
              [attacks[str(n)]['two_conforming_builds/per_parent'] for n in FANOUTS], CARRY, list(FANOUTS),
              {k: v['detected'] for k, v in mutants.items()}, list(got416),
              s10_rows['32']['bytes']['s10_compact'], s10_rows['32']['bytes']['turn427_per_parent']))


if __name__ == '__main__':
    main()
