#!/usr/bin/env python3
'''SIT-BIP-0501 R7: spend-bound, masked SR-1 transcript (closes Red-Team SR1-F5 and SR1-F6).

Normative changes over R5/R6 (no change to field, rate, queries or grinding):

  R7.1  Spend binding. The Fiat-Shamir transcript starts at
          initial_R7(n) = SHA256(initial_R5(n) || TaggedHash('Sitoshi/SR1/R7/spend-bind', stmt || sighash))
        where sighash is the BIP-341 signature hash of the spending input under the hash type of the
        accompanying key-path signature. The node recomputes sighash; no wire field is added.
  R7.1b An SR-1 spend whose hash type does not commit to its outputs (base type SIGHASH_NONE:
        0x02, 0x82) is invalid. Under NONE the owner's and a thief's sighashes are identical, so the
        R7.1 binding would be void. This script shows the equality on concrete transactions.
  R7.2  Trace masking. The prover commits T' = T + (X^n - 1) * R with deg R < h = 2048, R expanded from
        a fresh 32-byte CSPRNG seed per proof (wallet rule; not consensus-checkable). FRI degree bound
        is 2n; the Booleanity quotient keeps vanishing set H of size n, so soundness is unchanged.
  R7.3  SR-B owner record = 32 bytes (statement commitment only); spend_i is recomputed by the node.
        R6.2's claim that an aggregator cannot redirect an owner now rests on R7.1, not on R6.2 itself.

The script builds the combined masked+bound proof on the live R5 fixture (rate 1/8, g=20) and checks:
  owner spend accepts; copy onto attacker spend rejects; attacker nonce regrind rejects past the grinding
  check; unbound verifier rejects; stock X^{2n}-1 vanishing rejects; wrong root rejects; no opened
  layer-0 value equals the public linear form in the secret bits, and each equals T + Z_H*R; two proofs
  for the same trace and spend differ (fresh mask). Byte and verify deltas are measured against an
  unmasked/unbound and a masked/unbound baseline in the same run.

Scope: Booleanity FRI component only. The Z_H*R hiding argument is the standard h >= revealed-functionals
heuristic; quotient mixing is quadratic in R, so this is not a full zero-knowledge proof. R6's SR-B row
floor was computed from the unmasked inner verifier and is not re-derived here.

Harness note: helper modules loaded from file paths are registered in sys.modules, and every function
submitted to the process pool is defined at top level in this file, so job dispatch can pickle them.
'''
import hashlib
import importlib.util
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
SRC_F5 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_r5_f5_unmasked_trace_leak_audit.py'
SRC_F6 = ROOT / 'implementation' / 'redteam' / 'sit_bip_0501_r6_f6_bearer_proof_replay_audit.py'
SRC_R6 = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r6_batch_receipt_floor.py'
H_MASK = 2048
H_SMALL = 16
STMT_TAG = b'Sitoshi/SR1/R7/stmt'
T1174_WIRE = 100008
T1183_MASKED = 119720
T1188_BOUND = 98696
BIP341_TYPES = [0x00, 0x01, 0x02, 0x03, 0x81, 0x82, 0x83]
R6_RECORD = 64
R7_RECORD = 32
START = time.time()


def log(msg):
    print('[r7 %7.2fs] %s' % (time.time() - START, msg), file=sys.stderr, flush=True)


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


F5 = load('r7_f5', SRC_F5)
F6 = load('r7_f6', SRC_F6)


def setup(tag):
    m, r5, box = F5.setup('r7_' + tag)
    base = m.initial
    cell = {'bind': None}

    def initial(n):
        state = base(n)
        if cell['bind'] is not None:
            state = m.digest(state + cell['bind'])
        return state

    m.initial = initial
    return m, r5, box, cell


def none_acp_sighash(tx, out_spk):
    # BIP-341 SigMsg for hash_type 0x82 (NONE|ANYONECANPAY), key path, no annex: outputs are not committed.
    del out_spk
    msg = bytes([0x82]) + tx['version'].to_bytes(4, 'little') + tx['locktime'].to_bytes(4, 'little') + bytes([0])
    msg += tx['outpoint'] + tx['amount'].to_bytes(8, 'little') + F6.ser_script(tx['spk_in']) + tx['sequence'].to_bytes(4, 'little')
    require(len(msg) == 93, 'NONE|ACP SigMsg must be 93 bytes')
    return F6.tagged(b'TapSighash', bytes([0]) + msg)


def hash_type_evidence():
    tx = {'version': 2, 'locktime': 0, 'sequence': 0xfffffffd,
          'outpoint': hashlib.sha256(b'Sitoshi/F6/funding').digest() + (0).to_bytes(4, 'little'),
          'amount': 50000000, 'out_amount': 49990000,
          'spk_in': bytes([0x51, 0x20]) + hashlib.sha256(b'Sitoshi/F6/exposed-taproot-key').digest()}
    owner = bytes([0x52, 0x20]) + hashlib.sha256(b'Sitoshi/F6/owner-pq-destination').digest()
    thief = bytes([0x52, 0x20]) + hashlib.sha256(b'Sitoshi/F6/attacker-destination').digest()
    s83 = F6.spends()
    n_owner, n_thief = none_acp_sighash(tx, owner), none_acp_sighash(tx, thief)
    return {'single_acp_0x83_distinct': s83['owner'] != s83['attacker'],
            'none_acp_0x82_identical': n_owner == n_thief,
            'none_acp_sighash': n_owner.hex()}


def z3_hash_types():
    out = {}
    ht = z3.BitVec('ht', 8)
    valid = z3.Or([ht == v for v in BIP341_TYPES])
    base = ht & 3
    commits = z3.Or(base == 0, base == 1, base == 3)
    admit = z3.And(valid, base != 2)
    s = z3.Solver()
    s.add(admit, z3.Not(commits))
    out['admitted_type_without_output_commitment'] = str(s.check())
    s = z3.Solver()
    s.add(valid, z3.Not(admit), commits)
    out['rejected_type_that_commits_outputs'] = str(s.check())
    out['admitted_types'] = [hex(v) for v in BIP341_TYPES if (v & 3) != 2]
    return out


def w_baseline_unmasked(tag):
    return F5.w_unmasked(tag, False)


def w_baseline_masked(tag, label):
    return F5.w_masked(tag, label, False)


def w_live(label, controls):
    m, r5, box, cell = setup(label)
    values, n, mac = r5.fixture(m)
    stmt = F6.tagged(STMT_TAG, mac)
    sp = F6.spends()
    b_owner, b_thief = F6.bind_value(stmt, sp['owner']), F6.bind_value(stmt, sp['attacker'])
    t0 = time.thread_time_ns()
    vals2, mask = F5.mask_values(m, values, H_MASK, os.urandom(32))
    mask_ms = (time.thread_time_ns() - t0) / 1e6
    big = 2 * n
    cell['bind'] = b_owner
    inst, wire, parts, root, ms = F5.prove(m, box, vals2, nz=n)
    F5.verify(m, box, wire, big, n, root)
    out = {'wire_bytes': len(wire), 'sha256': sha(wire), 'trace_root': root.hex(),
           'prove_thread_ms': round(ms + mask_ms, 1), 'queries': len(inst[2]),
           'revealed_field_elements': F5.revealed(parts, inst), 'degree_bound': big,
           'vanishing_degree': n, 'mask_degree': H_MASK, 'fixture_hmac': mac.hex(),
           'owner_spend_accepted': True}
    if controls:
        out['verify_thread_ms_median'] = F5.timed_verify(m, box, wire, big, n, root, reps=5)
        c = {}
        cell['bind'] = b_thief
        c['copied_to_attacker_spend'] = F5.rejects(lambda: F5.verify(m, box, wire, big, n, root))
        forged, tries = F6.regrind_replay(m, r5, cell, wire, big, b_thief)
        cell['bind'] = b_thief
        reason = F5.rejects(lambda: F5.verify(m, box, forged, big, n, root))
        require('grinding' not in reason, 'regrind replay did not pass the grinding check')
        c['regrind_replay'] = {'attacker_hashes': tries, 'rejected': reason}
        cell['bind'] = None
        c['unbound_verifier'] = F5.rejects(lambda: F5.verify(m, box, wire, big, n, root))
        cell['bind'] = b_owner
        c['stock_vanishing_x2n_minus_1'] = F5.rejects(lambda: F5.verify(m, box, wire, big, big, root))
        c['wrong_trace_root'] = F5.rejects(lambda: F5.verify(m, box, wire, big, n, bytes(32)))
        c['last_byte_flip'] = F5.rejects(lambda: F5.verify(m, box, wire[:-1] + bytes([wire[-1] ^ 1]), big, n, root))
        out['controls'] = c
        out['leak'] = F5.leak_check(m, inst, values, big, mask)
    return out


def w_small():
    m, r5, box, cell = setup('small')
    small = [i & 1 for i in range(128)]
    stmt = F6.tagged(STMT_TAG, b'small')
    sp = F6.spends()
    bo, bt = F6.bind_value(stmt, sp['owner']), F6.bind_value(stmt, sp['attacker'])
    cell['bind'] = bo
    v1, _ = F5.mask_values(m, small, H_SMALL, os.urandom(32))
    p1 = F5.prove(m, box, v1, nz=128)
    F5.verify(m, box, p1[1], 256, 128, p1[3])
    v2, _ = F5.mask_values(m, small, H_SMALL, os.urandom(32))
    p2 = F5.prove(m, box, v2, nz=128)
    F5.verify(m, box, p2[1], 256, 128, p2[3])
    cell['bind'] = bt
    copied = F5.rejects(lambda: F5.verify(m, box, p1[1], 256, 128, p1[3]))
    cell['bind'] = bo
    bad = list(small)
    bad[37] = 2
    vb, _ = F5.mask_values(m, bad, H_SMALL, os.urandom(32))
    pb = F5.prove(m, box, vb, nz=128, allow_invalid=True)
    nonbit = F5.rejects(lambda: F5.verify(m, box, pb[1], 256, 128, pb[3]))
    return {'honest_accepted': True, 'fresh_masks_differ': p1[3] != p2[3] and p1[1] != p2[1],
            'copied_to_attacker_spend': copied, 'masked_nonbit_rejected': nonbit}


def main():
    log('R7: spend-bound (R7.1) + Z_H*R masked (R7.2) SR-1 Booleanity FRI; rate 1/8, g=20, h=%d' % H_MASK)
    with ProcessPoolExecutor(max_workers=5) as pool:
        jobs = {'A': pool.submit(w_live, 'A', True), 'B': pool.submit(w_live, 'B', False),
                'U': pool.submit(w_baseline_unmasked, 'r7u'), 'M': pool.submit(w_baseline_masked, 'r7m', b'R7-baseline'),
                'small': pool.submit(w_small)}
        res = {k: j.result() for k, j in jobs.items()}
    A, B, U, M, small = (res[k] for k in ('A', 'B', 'U', 'M', 'small'))
    log('unmasked/unbound %d B verify %.2f ms; masked/unbound %d B verify %.2f ms' % (
        U['wire_bytes'], U['verify_thread_ms_median'], M['wire_bytes'], M['verify_thread_ms_median']))
    log('R7 masked+bound %d B (second proof %d B), verify %.2f ms, prove %.0f ms' % (
        A['wire_bytes'], B['wire_bytes'], A['verify_thread_ms_median'], A['prove_thread_ms']))
    require(A['fixture_hmac'] == U['fixture_hmac'] == M['fixture_hmac'], 'fixture mismatch')
    require(A['sha256'] != B['sha256'] and A['trace_root'] != B['trace_root'], 'fresh masks must give distinct proofs')
    require(A['revealed_field_elements'] <= H_MASK, 'mask degree below revealed functionals')
    require(not any(r['linear_form_matches'] for r in A['leak']), 'opened value equals unmasked linear form')
    require(all(r['mask_identity'] for r in A['leak']), 'opened value differs from T + Z_H*R')
    require(small['fresh_masks_differ'], 'small fresh-mask control')
    hte = hash_type_evidence()
    require(hte['single_acp_0x83_distinct'] and hte['none_acp_0x82_identical'], 'hash-type evidence')
    zh = z3_hash_types()
    require(zh['admitted_type_without_output_commitment'] == 'unsat', 'z3 R7.1b admits uncommitted outputs')
    require(zh['rejected_type_that_commits_outputs'] == 'unsat', 'z3 R7.1b over-rejects')
    result = {
        'status': 'PASS',
        'spec': 'SIT-BIP-0501 R7: spend-bound, masked SR-1 transcript; R7.1/R7.1b/R7.2/R7.3',
        'responds_to': 'Red-Team SR1-F5 (Turn 1183), SR1-F6 (Turn 1188); Release Editor Turn 1190',
        'sources': {'f5_audit': sha(SRC_F5.read_bytes()), 'f6_audit': sha(SRC_F6.read_bytes()),
                    'r6': sha(SRC_R6.read_bytes()), 'self': sha(Path(__file__).read_bytes())},
        'r7_proof': A,
        'r7_second_proof': {'wire_bytes': B['wire_bytes'], 'sha256': B['sha256'], 'trace_root': B['trace_root']},
        'baseline_unmasked_unbound': {'wire_bytes': U['wire_bytes'], 'verify_thread_ms_median': U['verify_thread_ms_median'],
                                      'matches_turn_1174': U['wire_bytes'] == T1174_WIRE},
        'baseline_masked_unbound': {'wire_bytes': M['wire_bytes'], 'verify_thread_ms_median': M['verify_thread_ms_median']},
        'deltas': {'r7_minus_unmasked_bytes': A['wire_bytes'] - U['wire_bytes'],
                   'r7_minus_masked_unbound_bytes': A['wire_bytes'] - M['wire_bytes'],
                   'r7_verify_ratio_vs_unmasked': round(A['verify_thread_ms_median'] / U['verify_thread_ms_median'], 3)},
        'archived_reference_bytes': {'t1174_unmasked': T1174_WIRE, 't1183_masked': T1183_MASKED, 't1188_bound': T1188_BOUND},
        'small_controls': small,
        'hash_type_rule_r7_1b': dict(hte, z3=zh),
        'srb_owner_record': {'r6_bytes': R6_RECORD, 'r7_bytes': R7_RECORD, 'saved_at_N_1024': 1024 * (R6_RECORD - R7_RECORD)},
        'z3_version': z3.get_version_string(),
        'scope': 'Booleanity FRI component only; Python thread CPU on one host. Masking hides opened values under the h >= revealed-functionals heuristic, not a full ZK proof. Wire size varies with query positions, which depend on the mask and binding. The R6 SR-B row floor used the unmasked inner verifier and is not re-derived.',
    }
    print(json.dumps(result, indent=1, sort_keys=True))
    c = A['controls']
    print('PASS: R7 masked+bound SR-1 proof %d B (unmasked %d, masked-unbound %d), verify %.2f ms vs %.2f; copy rejected (%s); regrind after %d hashes rejected (%s); 0/%d openings equal the linear form; NONE|ACP sighashes identical -> 0x02/0x82 invalid; SR-B record 64->32 B' % (
        A['wire_bytes'], U['wire_bytes'], M['wire_bytes'], A['verify_thread_ms_median'], U['verify_thread_ms_median'],
        c['copied_to_attacker_spend'], c['regrind_replay']['attacker_hashes'], c['regrind_replay']['rejected'], len(A['leak'])))


if __name__ == '__main__':
    main()
