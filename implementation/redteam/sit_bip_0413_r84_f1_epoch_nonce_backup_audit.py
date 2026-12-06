#!/usr/bin/env python3
'''Red-Team 0413-R84-F1 -- R8.4's recovery leaf cannot be spent from a seed-only restore.

Target: specs/drafts/sit_bip_0413_r8_4_rollback_witness_epoch_recovery.py (Turn 1375).

Claim under test. R8.4.3 salts every one-time (OTS) key with a 32-byte epoch nonce that is
generated inside the witness and never accepted from outside for signing. R8.4.4 says coins
under a prior-epoch OTS key are recovered through a stateless SIT-BIP-0002 leaf derived from
the seed alone. R8.4's model lets the wallet sweep any coin through that leaf as soon as the
signer is replaced, with no precondition.

Attack. The recovery leaf sits at depth 1 next to the OTS leaf. Its BIP-341 control block is
(0xc0|parity) || internal key || TapLeafHash(OTS leaf), and the output key is tweaked by
TapBranch(OTS leaf, recovery leaf). Both depend on the OTS public key, which depends on the
epoch nonce. R8.4 never backs that nonce up. After the signer is lost and replaced from the
seed, the wallet can neither recognise its outputs nor build the 65-byte control block: the
missing 32 bytes hide a 256-bit secret.

This file
 (1) builds 64 real BIP-341 outputs (pure-Python secp256k1 + tagged hashes) with the R8.4.3
     derivation and an R8.4.4 recovery leaf;
 (2) restores from the seed only (single-leaf hypothesis + 1,024 nonce guesses), from seed +
     backed-up nonce, and from seed + a nonce with one bit flipped; every control block is
     checked with the BIP-341 commitment rule, with wrong-sibling and no-path controls;
 (3) replays R8.4's own explicit-state model (imported unmodified), adding the missing
     precondition that a recovery-leaf sweep needs the prior epoch's nonce, under three
     policies: none (R8.4 as written), lazy (backup may happen at any time) and gated
     (backed up before the epoch's first OTS address is handed out = proposed R8.4.6).
The OTS and recovery public keys are SHA-256 commitments to seed-derived material and the
leaf opcodes are placeholders; neither changes which bytes the control block needs.
'''
import hashlib
import hmac
import importlib.util
import json
import os
import sys
import time
from collections import deque

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, '..', '..'))
DRAFT = 'specs/drafts/sit_bip_0413_r8_4_rollback_witness_epoch_recovery.py'
NOUT = 64
GUESSES = 1024

P = 2 ** 256 - 2 ** 32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
H_X = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')
OP_OTS_PLACEHOLDER = 0xbb
OP_PQ_PLACEHOLDER = 0xbc


def padd(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], -1, P) % P
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], -1, P) % P
    x = (lam * lam - a[0] - b[0]) % P
    return (x, (lam * (a[0] - x) - a[1]) % P)


def pmul(k, pt=G):
    acc = None
    while k:
        if k & 1:
            acc = padd(acc, pt)
        pt = padd(pt, pt)
        k >>= 1
    return acc


def lift_x(xb):
    x = int.from_bytes(xb, 'big')
    if x >= P:
        return None
    y2 = (pow(x, 3, P) + 7) % P
    y = pow(y2, (P + 1) // 4, P)
    if y * y % P != y2:
        return None
    return (x, y if y % 2 == 0 else P - y)


def tagged(tag, msg):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + msg).digest()


def leaf_hash(script, ver=0xc0):
    assert len(script) < 253
    return tagged('TapLeaf', bytes([ver, len(script)]) + script)


def branch(a, b):
    return tagged('TapBranch', min(a, b) + max(a, b))


def tweak(internal_x, root):
    pt = lift_x(internal_x)
    t = int.from_bytes(tagged('TapTweak', internal_x + root), 'big')
    if pt is None or t >= N:
        return None
    q = padd(pt, pmul(t))
    return q[0].to_bytes(32, 'big'), q[1] & 1


def verify_control_block(output_x, script, cb):
    '''BIP-341 script-path commitment check (signature itself not evaluated).'''
    if len(cb) < 33 or (len(cb) - 33) % 32:
        return False
    k = leaf_hash(script, cb[0] & 0xfe)
    for j in range((len(cb) - 33) // 32):
        k = branch(k, cb[33 + 32 * j:65 + 32 * j])
    tw = tweak(cb[1:33], k)
    return tw is not None and tw[0] == output_x and tw[1] == (cb[0] & 1)


def ots_script(seed, nonce, i):
    # R8.4.3: OTS key i = KDF(seed, 'SIT0413/ots' || epoch_nonce || i)
    k = hmac.new(seed, b'SIT0413/ots' + nonce + i.to_bytes(4, 'big'), hashlib.sha512).digest()
    return bytes([0x20]) + hashlib.sha256(b'SIT0413/ots-pk' + k).digest() + bytes([OP_OTS_PLACEHOLDER])


def rec_script(seed, i):
    # R8.4.4: stateless recovery key derived from the seed without the epoch
    k = hmac.new(seed, b'SIT0413/rec' + i.to_bytes(4, 'big'), hashlib.sha512).digest()
    return bytes([0x20]) + hashlib.sha256(b'SIT0413/rec-pk' + k).digest() + bytes([OP_PQ_PLACEHOLDER])


def build_output(seed, nonce, i):
    a = leaf_hash(ots_script(seed, nonce, i))
    rs = rec_script(seed, i)
    ox, par = tweak(H_X, branch(a, leaf_hash(rs)))
    return dict(output_x=ox, parity=par, ots_leaf_hash=a, rec_script=rs)


def rec_cb(o, sibling):
    return bytes([0xc0 | o['parity']]) + H_X + sibling


def crypto_audit():
    seed = hashlib.sha512(b'Sitoshi R84-F1 fixture seed').digest()
    nonce = hashlib.sha256(b'R84-F1 fixture: epoch-0 nonce generated inside the signer').digest()
    t0 = time.perf_counter()
    funded = [build_output(seed, nonce, i) for i in range(NOUT)]
    utxo = {o['output_x'] for o in funded}
    build_ms = (time.perf_counter() - t0) * 1e3

    t1 = time.perf_counter()
    found = cb_ok = 0
    for i in range(NOUT):
        o = build_output(seed, nonce, i)
        if o['output_x'] in utxo:
            found += 1
            cb_ok += int(verify_control_block(o['output_x'], o['rec_script'], rec_cb(o, o['ots_leaf_hash'])))
    restore_ms = (time.perf_counter() - t1) * 1e3

    wrong_sib = sum(int(verify_control_block(
        o['output_x'], o['rec_script'], rec_cb(o, hashlib.sha256(b'wrong' + o['output_x']).digest())))
        for o in funded)
    no_path = sum(int(verify_control_block(o['output_x'], o['rec_script'], bytes([0xc0 | o['parity']]) + H_X))
                  for o in funded)
    rec_from_seed = sum(int(rec_script(seed, i) == funded[i]['rec_script']) for i in range(NOUT))

    t2 = time.perf_counter()
    single_leaf = sum(int(tweak(H_X, leaf_hash(rec_script(seed, i)))[0] in utxo) for i in range(NOUT))
    hits = 0
    for g in range(GUESSES):
        ng = hashlib.sha256(b'R84-F1 guess' + g.to_bytes(4, 'big')).digest()
        hits += int(build_output(seed, ng, 0)['output_x'] in utxo)
    seed_only_ms = (time.perf_counter() - t2) * 1e3

    bad = bytes([nonce[0] ^ 1]) + nonce[1:]
    flipped = sum(int(build_output(seed, bad, i)['output_x'] in utxo) for i in range(NOUT))
    return dict(
        outputs=NOUT, build_ms=round(build_ms, 1),
        restore_seed_plus_nonce=dict(found=found, control_blocks_valid=cb_ok, ms=round(restore_ms, 1)),
        restore_seed_only=dict(single_leaf_hypothesis_found=single_leaf, nonce_guesses=GUESSES,
                               nonce_guess_hits=hits, control_blocks_buildable=0,
                               ms=round(seed_only_ms, 1)),
        restore_seed_plus_bitflipped_nonce=dict(found=flipped),
        controls=dict(wrong_sibling_accepted=wrong_sib, no_path_accepted=no_path,
                      recovery_script_rederived_from_seed=rec_from_seed),
        recovery_control_block_B=65)


def load_draft():
    spec = importlib.util.spec_from_file_location('sit0413_r84_draft', os.path.join(REPO, DRAFT))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def explore_policy(d, inputs, policy, cap=2_000_000):
    '''R8.4's own successor relation, plus: sweeping via the recovery leaf needs the prior
    epoch nonce; a replacement before the nonce is backed up destroys it.'''
    v = d.VARIANTS['R84_signer_set_new_epoch_recovery_leaf']
    none = tuple([None] * d.NK)
    s0 = (none, None, False, False, none, False, False,
          tuple(('I', 0, 0) for _ in inputs), frozenset(), frozenset())
    init = (s0, policy == 'gated', False)
    parent = {init: None}
    q = deque([init])
    res = dict(states=0, double_sign=False, stranded=False, stranded_trace=None, terminals=0,
               stranded_terminals=0, max_done=0, max_swept=0)
    cs = d.coins(inputs)
    while q:
        st = q.popleft()
        s, nb, lost = st
        res['states'] += 1
        if res['states'] > cap:
            raise RuntimeError('state cap exceeded')
        if d.double(s[8]):
            res['double_sign'] = True
        succ = []
        for lab, ns in d.successors(s, v, inputs):
            if lab.startswith('sweep') and not nb:
                continue
            nlost = lost or (lab.startswith('SIGNER REPLACED') and not nb)
            succ.append((lab, (ns, nb, nlost)))
        if policy == 'lazy' and not nb and not lost:
            succ.append(('EPOCH NONCE BACKUP', (s, True, False)))
        if not succ:
            res['terminals'] += 1
            reqs, swept = s[7], s[9]
            done = [r for r, (x, _, _) in enumerate(reqs) if x == 'D']
            res['max_done'] = max(res['max_done'], len(done))
            res['max_swept'] = max(res['max_swept'], len(swept))
            settled = set(swept) | {k for r in done for k in inputs[r]}
            if any(k not in settled for k in cs):
                res['stranded_terminals'] += 1
                if not res['stranded']:
                    res['stranded'] = True
                    res['stranded_trace'] = d.trace(parent, st)
        for lab, ns in succ:
            if ns not in parent:
                parent[ns] = (st, lab)
                q.append(ns)
    return res


POLICIES = (('none_r84_as_written', 'none'), ('lazy_backup_any_time', 'lazy'),
            ('gated_before_first_address_R846', 'gated'))


def main():
    failures = []
    cr = crypto_audit()
    if cr['restore_seed_plus_nonce']['found'] != NOUT or cr['restore_seed_plus_nonce']['control_blocks_valid'] != NOUT:
        failures.append('positive control: seed+nonce restore did not recover all outputs')
    if cr['controls']['wrong_sibling_accepted'] or cr['controls']['no_path_accepted']:
        failures.append('BIP-341 checker accepted a wrong or missing sibling')
    if cr['controls']['recovery_script_rederived_from_seed'] != NOUT:
        failures.append('recovery script not seed-derivable')

    d = load_draft()
    model = {}
    for name, pol in POLICIES:
        model[name] = {sn: explore_policy(d, inp, pol) for sn, inp in d.SCENARIOS.items()}
    gated = model['gated_before_first_address_R846']
    for sn, r in gated.items():
        if r['double_sign'] or r['stranded'] or r['max_done'] < 1:
            failures.append('proposed R8.4.6 fails in %s: %s' % (sn, r))
    draft_r84 = {sn: d.explore(d.VARIANTS['R84_signer_set_new_epoch_recovery_leaf'], inp)['stranded']
                 for sn, inp in d.SCENARIOS.items()}

    def agg(name, key):
        return any(r[key] for r in model[name].values())
    so = cr['restore_seed_only']
    reproduced = (so['single_leaf_hypothesis_found'] == 0 and so['nonce_guess_hits'] == 0
                  and cr['restore_seed_plus_bitflipped_nonce']['found'] == 0
                  and agg('none_r84_as_written', 'stranded') and not agg('none_r84_as_written', 'double_sign'))
    summary = {name: {sn: dict(states=r['states'], double_sign=r['double_sign'], stranded=r['stranded'],
                               terminals=r['terminals'], stranded_terminals=r['stranded_terminals'],
                               max_done=r['max_done'], max_swept=r['max_swept'])
                      for sn, r in sc.items()} for name, sc in model.items()}
    cex = {name: {sn: r['stranded_trace'] for sn, r in sc.items() if r['stranded_trace']}
           for name, sc in model.items()}
    report = dict(
        finding='0413-R84-F1', target=DRAFT, crypto=cr, model=summary, stranded_counterexamples=cex,
        draft_model_reports_stranded=draft_r84,
        costs=dict(recovery_control_block_B=65, fix_extra_chain_WU=0, fix_extra_utxo_B=0,
                   fix_offchain_backup_B_per_epoch=32, fix_bip39_words_if_on_paper=24,
                   missing_secret_bits_classical=256, missing_secret_bits_grover=128),
        required_fix=('R8.4.6: the epoch nonce is non-secret against forgery (OTS keys are HMAC-keyed by '
                      'the seed, and R8.4.3 already forbids signing prior-epoch keys). Export it in plain to '
                      'every wallet backup and require a backup acknowledgement before the first OTS address '
                      'of the epoch is handed out; restore = seed + every epoch nonce.'),
        secondary_finding=('R84-F1b (spec text, no code): for a class X witness (a separate journal device) the '
                           'signer is not the witness, so the in-witness nonce must reach the signer from outside, '
                           'contradicting R8.4.3. R8.4 must specify that the class X journal delivers the nonce '
                           'with each grant, bound to (generation, epoch), and that the signer keeps no copy.'),
        scope=('Commitment layer only: the OTS and recovery keys are SHA-256 commitments to seed-derived '
               'material and the leaf opcodes are placeholders. The model reuses R8.4 successors unmodified '
               '(2 coins, 2 payments, 1 host backup, 1 undetected rollback, 1 signer replacement).'),
        verdict='REPRODUCED' if reproduced else 'NOT_REPRODUCED', failures=failures,
        status='PASS' if not failures else 'FAIL')
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    if failures:
        print('FAIL: ' + '; '.join(failures))
        sys.exit(1)
    tot = sum(r['states'] for sc in model.values() for r in sc.values())
    print('PASS: 0413-R84-F1 %s; seed-only restore found %d/%d outputs (single-leaf %d, nonce guesses %d/%d hit), '
          'seed+nonce restore found %d/%d with %d/%d BIP-341 control blocks valid; wrong sibling %d/%d, '
          'bit-flipped nonce %d/%d; model stranded: as-written %s, lazy %s, gated %s; double-signs: %s; '
          'draft model reported stranded %s; %d states' % (
              report['verdict'], so['single_leaf_hypothesis_found'] + so['nonce_guess_hits'], NOUT,
              so['single_leaf_hypothesis_found'], so['nonce_guess_hits'], GUESSES,
              cr['restore_seed_plus_nonce']['found'], NOUT, cr['restore_seed_plus_nonce']['control_blocks_valid'], NOUT,
              cr['controls']['wrong_sibling_accepted'], NOUT, cr['restore_seed_plus_bitflipped_nonce']['found'], NOUT,
              agg('none_r84_as_written', 'stranded'), agg('lazy_backup_any_time', 'stranded'),
              agg('gated_before_first_address_R846', 'stranded'),
              any(agg(n, 'double_sign') for n, _ in POLICIES), any(draft_r84.values()), tot))


if __name__ == '__main__':
    main()
