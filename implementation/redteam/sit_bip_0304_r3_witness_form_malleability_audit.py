#!/usr/bin/env python3
'''SIT-BIP-0304 R3 witness-form malleability audit (Red-Team).

Attack model. A third party (relay node, coinjoin coordinator, miner) holds a valid
transaction. It may change any input's witness between FE-1 disclosure form and
reference form for the same key. It cannot change the input order, because the txid
commits to it. It reuses every signature unchanged, which assumes the worst case: a
sighash that does not commit to the witness form. It has no secret keys.

Question. Can the attacker build a second valid witness for the same txid? That would
be wtxid malleation. If the second witness carries extra disclosures, it is heavier,
so the feerate falls and a relay pinning lever opens up.

R3 rule (FE-1.4.2', per-transaction table D, as in Turn 1120's mirror):
  disclosure: the slot must be new, otherwise the transaction is invalid
  reference : the slot must already exist (an earlier disclosure in the same transaction)
Keep-first control (rejected design): a duplicate disclosure is ignored, not rejected.

Checks
  1. Exhaustive: every key sequence over 4 typed keys (0xc2/0xc4 x 2 commitments) with
     1..7 inputs, and every 2^n witness-form vector. For each sequence, count the valid
     form vectors under R3 and under keep-first.
     R3 must give exactly 1. Keep-first must equal prod_k 2^(occ_k - 1).
  2. Z3, symbolic keys, n = 8, 12, 16: two different form vectors both valid under R3
     -> must be unsat. The same query under keep-first -> must be sat (control).
  3. Liveness: every key sequence has a valid R3 form, namely the first use discloses
     and later uses reference. A wallet never has to re-sign to satisfy R3 when the
     sighash does not bind the witness form.
Scope: table semantics only. No Falcon arithmetic, relay or timing claim.
'''
import hashlib
import itertools
import json
import sys
import time
from collections import Counter
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
R3 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r3_insert_or_reject_table.py'
FLOOR_WU, W_FE_MIN, MAX_OPERAND_B = 1446, 1483, 1730
DISC, REF = 0, 1
KEYS = [(v, c) for v in (0, 1) for c in (0, 1)]
MAX_N = 7


def require(cond, msg):
    if not cond:
        print('FAIL: ' + msg, flush=True)
        sys.exit(2)


def log(msg, t0):
    print('[r3-mall %6.2fs] %s' % (time.monotonic() - t0, msg), file=sys.stderr, flush=True)


def valid(keys, forms, keep_first):
    d = set()
    for k, f in zip(keys, forms):
        if f == DISC:
            if k in d:
                if keep_first:
                    continue
                return False
            d.add(k)
        elif k not in d:
            return False
    return True


def canonical(keys):
    seen, out = set(), []
    for k in keys:
        out.append(REF if k in seen else DISC)
        seen.add(k)
    return tuple(out)


def exhaustive(t0):
    stats = {'sequences': 0, 'form_vectors_checked': 0, 'r3_malleable_sequences': 0,
             'r3_unsatisfiable_sequences': 0, 'r3_noncanonical_accepts': 0,
             'keep_first_malleable_sequences': 0, 'keep_first_closed_form_mismatches': 0,
             'keep_first_max_variants': 0, 'keep_first_max_extra_disclosures': 0,
             'per_n': {}}
    for n in range(1, MAX_N + 1):
        r3_m = kf_m = 0
        forms_all = list(itertools.product((DISC, REF), repeat=n))
        for keys in itertools.product(KEYS, repeat=n):
            stats['sequences'] += 1
            canon = canonical(keys)
            r3_ok, kf_ok, kf_extra = 0, 0, 0
            for forms in forms_all:
                stats['form_vectors_checked'] += 1
                if valid(keys, forms, False):
                    r3_ok += 1
                    if forms != canon:
                        stats['r3_noncanonical_accepts'] += 1
                if valid(keys, forms, True):
                    kf_ok += 1
                    kf_extra = max(kf_extra, forms.count(DISC) - canon.count(DISC))
            occ = Counter(keys)
            expect_kf = 1
            for c in occ.values():
                expect_kf *= 2 ** (c - 1)
            if r3_ok == 0:
                stats['r3_unsatisfiable_sequences'] += 1
            if r3_ok > 1:
                stats['r3_malleable_sequences'] += 1
                r3_m += 1
            if kf_ok != expect_kf:
                stats['keep_first_closed_form_mismatches'] += 1
            if kf_ok > 1:
                stats['keep_first_malleable_sequences'] += 1
                kf_m += 1
            stats['keep_first_max_variants'] = max(stats['keep_first_max_variants'], kf_ok)
            stats['keep_first_max_extra_disclosures'] = max(stats['keep_first_max_extra_disclosures'], kf_extra)
        stats['per_n'][str(n)] = {'sequences': len(KEYS) ** n, 'r3_malleable': r3_m, 'keep_first_malleable': kf_m}
        log('n=%d done (%d sequences so far)' % (n, stats['sequences']), t0)
    return stats


def z3_valid(k, d, i, keep_first):
    prior = [z3.And(k[j] == k[i], d[j]) for j in range(i)]
    has_prior = z3.Or(prior) if prior else z3.BoolVal(False)
    if keep_first:
        return z3.If(d[i], z3.BoolVal(True), has_prior)
    return z3.If(d[i], z3.Not(has_prior), has_prior)


def z3_two_forms(n, keep_first):
    s = z3.Solver()
    k = [z3.Int('k%d' % i) for i in range(n)]
    d = [z3.Bool('d%d' % i) for i in range(n)]
    e = [z3.Bool('e%d' % i) for i in range(n)]
    for i in range(n):
        s.add(k[i] >= 0, k[i] < 2 * n)
        s.add(z3_valid(k, d, i, keep_first), z3_valid(k, e, i, keep_first))
    s.add(z3.Or([d[i] != e[i] for i in range(n)]))
    return str(s.check())


def main():
    t0 = time.monotonic()
    ex = exhaustive(t0)
    require(ex['r3_malleable_sequences'] == 0, 'R3 admits a second witness form for some key sequence')
    require(ex['r3_noncanonical_accepts'] == 0, 'R3 accepted a non-canonical form vector')
    require(ex['r3_unsatisfiable_sequences'] == 0, 'R3 strands a key sequence with no valid form')
    require(ex['keep_first_closed_form_mismatches'] == 0, 'keep-first count != prod 2^(occ-1)')
    require(ex['keep_first_malleable_sequences'] > 0, 'keep-first control should be malleable')
    z = {}
    for n in (8, 12, 16):
        z[str(n)] = {'r3_two_valid_forms': z3_two_forms(n, False),
                     'keep_first_two_valid_forms': z3_two_forms(n, True)}
        require(z[str(n)]['r3_two_valid_forms'] == 'unsat', 'Z3 found R3 malleation at n=%d' % n)
        require(z[str(n)]['keep_first_two_valid_forms'] == 'sat', 'Z3 keep-first control at n=%d' % n)
        log('z3 n=%d done' % n, t0)
    out = {
        'spec': "SIT-BIP-0304 R3 FE-1.4.2' witness-form malleability (third party, no keys, fixed input order)",
        'r3_source_sha256': hashlib.sha256(R3.read_bytes()).hexdigest() if R3.exists() else None,
        'typed_keys': len(KEYS), 'max_inputs_exhaustive': MAX_N,
        'exhaustive': ex,
        'z3': z, 'z3_version': z3.get_version_string(),
        'keep_first_inflation_per_converted_input': {
            'charged_wu_lower_bound': W_FE_MIN - FLOOR_WU,
            'operand_bytes_upper_bound': MAX_OPERAND_B},
        'b6_status': 'closed at Turn 1137: 16 extra shards, 168,106 cases, 105,145 opened-E checks, 0 divergences',
        'red_team_reading': 'Under R3 each key sequence has exactly one valid witness form (first use discloses, later uses reference), so a keyless third party cannot change the wtxid or inflate witness weight by switching between disclosure and reference forms. A keep-first rule would allow 2^(uses-1) forms per key and expose a heavier-witness pinning lever. The same rule lets a wallet derive the valid form without re-signing.',
        'scope': 'Abstract table semantics with all signatures assumed valid and a sighash assumed not to bind the witness form (worst case). Falcon encoding malleability is covered separately by Turns 1037/1133.',
        'status': 'PASS',
        'elapsed_s': round(time.monotonic() - t0, 2),
    }
    print(json.dumps(out, indent=1, sort_keys=True), flush=True)
    print('PASS: R3 witness form is unique on %d key sequences (n<=%d) and Z3 n=8/12/16 unsat; keep-first control malleable on %d'
          % (ex['sequences'], MAX_N, ex['keep_first_malleable_sequences']), flush=True)


if __name__ == '__main__':
    main()
