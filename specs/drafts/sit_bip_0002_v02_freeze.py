#!/usr/bin/env python3
'''SIT-BIP-0002 v0.2 freeze: one canonical rule set (R6.5-R6.12).

No consensus change relative to R6.12. This file
  1. re-derives the frozen per-algorithm charges and proves, with exact
     rational arithmetic, that every mix of PQ checks stays within 1.2x
     baseline verification work,
  2. shows why the integer-minimum charges must NOT be adopted
     (Red-Team mixed block 595 SLH + 1 ML-DSA),
  3. pins 14 R6.12 signer-policy vectors,
  4. defines the single native-replay receipt that moves SIT-BIP-0002
     from UNDER_REVIEW to ADOPTED,
  5. writes a hashed manifest for the v0.2 PDF.
'''
import hashlib
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..'))
BLOCK = 4_000_000
MARGIN = Fraction(6, 5)

ALGS = {
    'ML-DSA-44': {'H': 1024, 'charge': 3256, 'pk': 1312, 'sig': 2420},
    'Falcon-padded-512': {'H': 2306, 'charge': 1446, 'pk': 897, 'sig': 666},
    'SLH-DSA-SHA2-128s': {'H': 496, 'charge': 6721, 'pk': 32, 'sig': 7856},
}
INT_MIN = {'ML-DSA-44': 3255, 'Falcon-padded-512': 1446, 'SLH-DSA-SHA2-128s': 6712}

RULES = {
    'R6.5': 'Each OP_CHECKSIGPQ execution debits a per-algorithm charge from the single block weight budget; charge = ceil(5*4,000,000/(6*H_alg)). No second block resource.',
    'R6.7': 'The algorithm identifier is committed with the tapleaf key; OP_CHECKSIGPQ verifies only under the committed algorithm.',
    'R6.8': 'PQ public keys and signatures are typed witness operands consumed by OP_CHECKSIGPQ without being copied onto the stack; they are exempt from the 520-byte element limit only in that typed position and are paid for by R6.5.',
    'R6.9': 'A PQ key disclosed once in a transaction may be referenced by later inputs of the same transaction; references never cross transactions.',
    'R6.10': 'Signing digest = BIP-341 SigMsg with a distinct spend_type value and a 70-byte PQ extension; it cannot equal a key-path or tapscript digest.',
    'R6.11': 'All 7 BIP-341 hash types x 2 annex states (14 cells) are normative; the annex is committed via sha_annex. Conformance corpus: 77 vectors, 32 accept, 45 reject.',
    'R6.12': 'Signer policy (non-consensus): sign only if U = own input amount minus the approved outputs the hash type commits <= approved fee cap A; NONE modes also require an explicit release acknowledgement.',
}


def ceil_charge(h):
    return -(-(5 * BLOCK) // (6 * h))


def single_alg_ok(c, h):
    return Fraction(BLOCK // c, h) <= MARGIN


def int_min_charge(h):
    c = 1
    while not single_alg_ok(c, h):
        c += 1
    return c


def worst_work_any_mix(charges):
    # LP bound: sum(n_a*c_a) <= BLOCK implies sum(n_a/H_a) <= max_a BLOCK/(H_a*c_a)
    return max(Fraction(BLOCK, ALGS[a]['H'] * c) for a, c in charges.items())


def check_charges():
    rows = {}
    for name, a in ALGS.items():
        c = ceil_charge(a['H'])
        assert c == a['charge'], (name, c)
        assert single_alg_ok(c, a['H']), name
        m = int_min_charge(a['H'])
        assert m == INT_MIN[name], (name, m)
        rows[name] = {
            'baseline_checks_H': a['H'],
            'frozen_charge_wu': c,
            'max_single_alg_checks': BLOCK // c,
            'cap_checks_1p2H': float(MARGIN * a['H']),
            'integer_minimum_wu': m,
            'ceiling_minus_minimum_wu': c - m,
            'full_block_work_x': round(float(Fraction(BLOCK, a['H'] * c)), 6),
        }
    assert not single_alg_ok(1445, 2306)
    frozen = {n: a['charge'] for n, a in ALGS.items()}
    w_frozen = worst_work_any_mix(frozen)
    assert w_frozen <= MARGIN
    w_min = worst_work_any_mix(INT_MIN)
    n_slh, n_ml = 595, 1
    used_min = n_slh * INT_MIN['SLH-DSA-SHA2-128s'] + n_ml * INT_MIN['ML-DSA-44']
    assert used_min == 3_996_895 and used_min <= BLOCK
    work = Fraction(n_slh, ALGS['SLH-DSA-SHA2-128s']['H']) + Fraction(n_ml, ALGS['ML-DSA-44']['H'])
    assert work > MARGIN
    used_frozen = n_slh * frozen['SLH-DSA-SHA2-128s'] + n_ml * frozen['ML-DSA-44']
    assert used_frozen > BLOCK
    return {
        'per_algorithm': rows,
        'any_mix_worst_work_frozen_x': round(float(w_frozen), 6),
        'any_mix_worst_work_integer_min_x': round(float(w_min), 6),
        'redteam_mix_under_integer_min': {'slh': n_slh, 'ml': n_ml, 'wu': used_min, 'work_x': round(float(work), 6), 'fits': True},
        'redteam_mix_under_frozen': {'wu': used_frozen, 'fits': False},
        'decision': 'keep ceiling charges; integer minimum breaks the 1.2x mixed-block bound',
    }


COMMITS = {0x00: 'ALL', 0x01: 'ALL', 0x02: 'NONE', 0x03: 'SINGLE', 0x81: 'ALL', 0x82: 'NONE', 0x83: 'SINGLE'}


def decide(ht, own_in, approved, idx, cap, ack=False):
    mode = COMMITS.get(ht)
    if mode is None:
        return 'REFUSE', 'invalid_hash_type', None
    if mode == 'ALL':
        committed = sum(approved.values())
    elif mode == 'SINGLE':
        if idx not in approved:
            return 'REFUSE', 'no_matched_output', None
        committed = approved[idx]
    else:
        if not ack:
            return 'REFUSE', 'release_ack_required', None
        committed = 0
    u = max(0, own_in - committed)
    if u > cap:
        return 'REFUSE', 'uncommitted_exceeds_approval', u
    return 'SIGN', 'ok', u


BASE = {0: 700_000, 1: 280_000}
CAP = 20_000
VECTORS = [
    ('V01_all_default', 0x00, 1_000_000, BASE, 0, False, 'SIGN', 'ok', 20_000),
    ('V02_all', 0x01, 1_000_000, BASE, 0, False, 'SIGN', 'ok', 20_000),
    ('V03_acp_all_fee_unbound_display', 0x81, 1_000_000, BASE, 0, False, 'SIGN', 'ok', 20_000),
    ('V04_single_payment_leaves_change', 0x03, 1_000_000, BASE, 0, False, 'REFUSE', 'uncommitted_exceeds_approval', 300_000),
    ('V05_acp_single_payment_leaves_change', 0x83, 1_000_000, BASE, 0, False, 'REFUSE', 'uncommitted_exceeds_approval', 300_000),
    ('V06_none_without_ack', 0x02, 1_000_000, BASE, 0, False, 'REFUSE', 'release_ack_required', None),
    ('V07_acp_none_with_ack_full_input', 0x82, 1_000_000, BASE, 0, True, 'REFUSE', 'uncommitted_exceeds_approval', 1_000_000),
    ('V08_all_one_sat_over_cap', 0x01, 1_000_001, BASE, 0, False, 'REFUSE', 'uncommitted_exceeds_approval', 20_001),
    ('V09_acp_single_change_input', 0x83, 290_000, BASE, 1, False, 'SIGN', 'ok', 10_000),
    ('V10_acp_none_fee_input_with_ack', 0x82, 15_000, {}, 0, True, 'SIGN', 'ok', 15_000),
    ('V11_acp_none_fee_input_no_ack', 0x82, 15_000, {}, 0, False, 'REFUSE', 'release_ack_required', None),
    ('V12_single_no_matched_output', 0x03, 1_000_000, BASE, 5, False, 'REFUSE', 'no_matched_output', None),
    ('V13_invalid_0x04', 0x04, 1_000_000, BASE, 0, False, 'REFUSE', 'invalid_hash_type', None),
    ('V14_invalid_0x80', 0x80, 1_000_000, BASE, 0, False, 'REFUSE', 'invalid_hash_type', None),
]


def check_signer():
    out = []
    for name, ht, own, appr, idx, ack, want_v, want_r, want_u in VECTORS:
        v, r, u = decide(ht, own, appr, idx, CAP, ack)
        assert (v, r, u) == (want_v, want_r, want_u), (name, v, r, u)
        out.append({'name': name, 'hash_type': '0x%02x' % ht, 'own_in_sat': own, 'input_index': idx, 'release_ack': ack, 'cap_sat': CAP, 'U_sat': u, 'verdict': v, 'reason': r})
    assert sum(1 for x in out if x['verdict'] == 'SIGN') == 5
    return out


RECEIPT_NAME = 'sit_bip_0002_native_replay_receipt.json'
GATE_REQUIRED = {
    'schema': 'sit-bip-0002-native-replay/1',
    'native_build': True,
    'r611_vectors': 77,
    'r611_expected_accept': 32,
    'r611_expected_reject': 45,
    'r611_verdict_matches': 77,
    'r610_cells_matched': 14,
    'mutation_suite_kills': 23,
}


def gate_status():
    dirs = [os.path.join(ROOT, 'benchmarks'), os.path.join(ROOT, 'implementation', 'consensus'), ROOT, os.getcwd()]
    seen = []
    for d in dirs:
        p = os.path.join(d, RECEIPT_NAME)
        if p in seen or not os.path.isfile(p):
            continue
        seen.append(p)
        try:
            with open(p) as f:
                rec = json.load(f)
        except Exception as e:
            return {'status': 'PENDING', 'path': os.path.relpath(p, ROOT), 'error': repr(e)}
        bad = {k: [w, rec.get(k)] for k, w in GATE_REQUIRED.items() if rec.get(k) != w}
        return {'status': 'CLOSED' if not bad else 'PENDING', 'path': os.path.relpath(p, ROOT), 'mismatches': bad}
    return {'status': 'PENDING', 'reason': 'receipt not yet emitted', 'expected_name': RECEIPT_NAME}


PRIOR = ['sit_bip_0002_r6_canonical_charge.py', 'sit_bip_0002_r67_alg_binding.py', 'sit_bip_0002_r68_static_charge.py', 'sit_bip_0002_r69_scoped_key_vectors.py', 'sit_bip_0002_r610_tx_digest_vectors.py', 'sit_bip_0002_r611_cell_vectors.py', 'sit_bip_0002_r612_signer_hash_type_policy.py', 'sit_bip_0002_r7_uniform_margin.py']


def prior_hashes():
    out = {}
    for n in PRIOR:
        p = os.path.join(HERE, n)
        if os.path.isfile(p):
            with open(p, 'rb') as f:
                out[n] = hashlib.sha256(f.read()).hexdigest()
        else:
            out[n] = None
    return out


def main():
    charges = check_charges()
    signer = check_signer()
    wire = {n: {'pubkey_bytes': a['pk'], 'sig_bytes': a['sig']} for n, a in ALGS.items()}
    manifest = {
        'spec': 'SIT-BIP-0002',
        'freeze': 'v0.2',
        'consensus_change_vs_r612': False,
        'rules': RULES,
        'charges': charges,
        'wire': wire,
        'signer_vectors': signer,
        'gate_required': GATE_REQUIRED,
        'gate_receipt_name': RECEIPT_NAME,
    }
    blob = json.dumps(manifest, sort_keys=True, separators=(',', ':')).encode()
    msha = hashlib.sha256(blob).hexdigest()
    with open(os.path.join(HERE, 'sit_bip_0002_v02_freeze.json'), 'w') as f:
        json.dump(dict(manifest, manifest_sha256=msha), f, indent=1, sort_keys=True)
    gate = gate_status()
    with open(os.path.abspath(__file__), 'rb') as f:
        src = hashlib.sha256(f.read()).hexdigest()
    report = {
        'charges': charges,
        'signer_vectors': len(signer),
        'signer_sign': sum(1 for x in signer if x['verdict'] == 'SIGN'),
        'gate': gate,
        'prior_draft_sha256': prior_hashes(),
        'manifest_sha256': msha,
        'source_sha256': src,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0002 v0.2 freeze: charges %s; any-mix work %.6fx <= 1.2x; integer-min control %.6fx > 1.2x; %d signer vectors; gate %s; manifest %s' % (
        '/'.join(str(a['charge']) for a in ALGS.values()),
        charges['any_mix_worst_work_frozen_x'],
        charges['redteam_mix_under_integer_min']['work_x'],
        len(signer), gate['status'], msha[:16]))
    return 0


if __name__ == '__main__':
    sys.exit(main())
