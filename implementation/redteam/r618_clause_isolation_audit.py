#!/usr/bin/env python3
'''Red-Team: clause-isolation audit of the seeded SIT-BIP-0002 v0.2 replay gate.

Turn 342 pinned a 142-row gate (R6.16's 138 seeded rows + 4 boundary rows). This file asks a
stricter question than whether some row is rejected: for every clause in R6.14's check_order, is
there a row that ONLY that clause rejects? A row isolates a clause if removing the clause flips
its verdict. Several R6.14 carrier controls are rejected twice. prevout_is_p2tr was signed over
the P2MR prevout, so a verifier that never checks witness version 2 still rejects it at the
signature; invalid_hash_type_0x04 carries a signature over the 0x01 digest; leaf_version_0xc3 and
control_31_byte_path also fail the Merkle check; pk_truncated also fails the key commitment.
Such rows cannot catch the missing clause.

Targeted mutants (one clause removed or relaxed each):
  version_blind       accept any 34-byte program 0x?? 0x20, not only 0x52 (P2MR)
  control_mod_skip    drop (len(cb)-1) % 32 == 0; trailing control bytes ignored
  leaf_version_skip   accept any leaf version with bit 0 set
  script_len_skip     accept leaf scripts longer than 34 bytes if byte 33 is OP_CHECKSIGPQ
  script_push_skip    do not require the 0x20 push opcode at byte 0
  pk_len_truncating   no 1,312-byte key check; native verifier reads the first 1,312 bytes
  hash_type_any       accept hash types outside {0x00,0x01,0x02,0x03,0x81,0x82,0x83}
Control mutants expected to be caught by the existing 142 rows:
  control_bit0_skip, merkle_skip, key_commit_skip, explicit_default_skip,
  annex_uncommitted, annex_never_stripped
Each targeted mutant gets one kill row, correctly signed under the mutant's interpretation, so
only the removed clause can reject it. Consensus is unchanged.
'''
import importlib.util, json, sys, warnings
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
R617_SRC = ROOT / 'implementation' / 'redteam' / 'r617_gate_boundary_audit.py'
MASTER = b'v0.2-gate'
PIN142_T342 = '7add676cfe64394d1cd8c58889d16726558cd043612a29cd39a5076255372c94'
TARGETED = {'version_blind': ('kill_version_blind', 'not_p2mr'),
            'control_mod_skip': ('kill_control_mod', 'control_size'),
            'leaf_version_skip': ('kill_leaf_version', 'leaf_version'),
            'script_len_skip': ('kill_script_len', 'leaf_script'),
            'script_push_skip': ('kill_script_push', 'leaf_script'),
            'pk_len_truncating': ('kill_pk_length', 'pk_length'),
            'hash_type_any': ('kill_hash_type', 'hash_type')}
CONTROL = {'control_bit0_skip': 'control_bit0', 'merkle_skip': 'merkle_root', 'key_commit_skip': 'key_commit',
           'explicit_default_skip': 'explicit_default_hash_type', 'annex_uncommitted': None,
           'annex_never_stripped': None}
SPLIT = {'version_blind': 'applies P2MR rules to a witness v1 output; anyone can trigger it with own coins paid to 0x51 0x20 || own P2MR root',
         'control_mod_skip': 'accepts a control block with trailing bytes (wtxid malleation honest nodes reject)',
         'leaf_version_skip': 'accepts leaf version 0xc2 under OP_CHECKSIGPQ rules',
         'script_len_skip': 'accepts leaf 0x20||C||OP_CHECKSIGPQ||0x51',
         'script_push_skip': 'accepts leaf 0x21||C||OP_CHECKSIGPQ',
         'pk_len_truncating': 'accepts a 1,313-byte key item whose first 1,312 bytes verify',
         'hash_type_any': 'accepts hash type 0x04 signed over its own digest'}


def fail(msg):
    print('FAIL r618 clause isolation: ' + str(msg))
    sys.exit(1)


def load(name, path):
    if not path.exists():
        fail('missing ' + str(path))
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def _v18(m, v, ver, mut):
    r = m.r
    try:
        tx, stacks = m.parse(bytes.fromhex(v['signed_tx_hex']), False)
    except ValueError:
        return False, 'tx_decode'
    spent = [{'value': o['value'], 'spk': bytes.fromhex(o['spk_hex'])} for o in v['spent_outputs']]
    if len(spent) != len(tx['vin']):
        return False, 'spent_count'
    idx = v['input_index']
    if not 0 <= idx < len(tx['vin']):
        return False, 'input_index'
    spk = spent[idx]['spk']
    if len(spk) != 34 or spk[1] != 0x20 or (spk[0] != 0x52 and mut != 'version_blind'):
        return False, 'not_p2mr'
    st = list(stacks[idx])
    annex = None
    if mut != 'annex_never_stripped' and len(st) >= 2 and st[-1][:1] == bytes([0x50]):
        annex = st.pop()
    if len(st) != 4:
        return False, 'witness_arity'
    item, pk, script, cb = st
    path = len(cb) - 1
    if len(cb) < 1 or (path % 32 and mut != 'control_mod_skip') or path // 32 > 128:
        return False, 'control_size'
    if cb[0] & 0xfe != r.LEAF_VER and mut != 'leaf_version_skip':
        return False, 'leaf_version'
    if cb[0] & 1 != 1 and mut != 'control_bit0_skip':
        return False, 'control_bit0'
    h = r.leaf_hash(script, cb[0] & 0xfe)
    for j in range(path // 32):
        h = r.branch(h, cb[1 + 32 * j:33 + 32 * j])
    if h != spk[2:] and mut != 'merkle_skip':
        return False, 'merkle_root'
    if (len(script) < 34 or (len(script) != 34 and mut != 'script_len_skip')
            or (script[0] != 0x20 and mut != 'script_push_skip') or script[33] != r.OP_CHECKSIGPQ):
        return False, 'leaf_script'
    if len(pk) != r.PK_LEN and mut != 'pk_len_truncating':
        return False, 'pk_length'
    commit = script[1:33]
    if r.tagged(r.KEY_TAG, bytes([r.ALG_ID]) + pk) != commit and mut != 'key_commit_skip':
        return False, 'key_commit'
    n = len(item)
    if n == r.SIG_LEN:
        ht, sig = 0, item
    elif n == r.SIG_LEN + 1:
        ht, sig = item[-1], item[:r.SIG_LEN]
        if ht == 0 and mut != 'explicit_default_skip':
            return False, 'explicit_default_hash_type'
    else:
        return False, 'sig_length'
    if ht not in r.HASH_TYPES and mut != 'hash_type_any':
        return False, 'hash_type'
    d = r.pq_digest(tx, spent, idx, ht, None if mut == 'annex_uncommitted' else annex, r.leaf_hash(script), commit)
    if d is None:
        return False, 'single_no_output'
    vpk = pk[:r.PK_LEN] if mut == 'pk_len_truncating' else pk
    ok = bool(ver.verify(d, sig, vpk))
    return ok, (None if ok else 'sig_invalid')


def v18(m, v, ver, mut=None):
    try:
        return _v18(m, v, ver, mut)
    except Exception as e:
        return False, 'exception_' + type(e).__name__


def kill_rows(m, provider):
    '''One row per targeted mutant: valid under the mutant, rejected only by the removed clause.'''
    r = m.r
    sK, sS = provider.Signature('ML-DSA-44'), provider.Signature('ML-DSA-44')
    pk, pkS = sK.generate_keypair(), sS.generate_keypair()
    sib = r.leaf_hash(r.leaf_script(r.key_commit(pkS)))

    def fx(label):
        return r.tagged('Sitoshi/R6.18-redteam/' + label, b'')

    C = r.key_commit(pk)
    S = r.leaf_script(C)
    pk_long = pk + bytes([0])
    C_long = r.key_commit(pk_long)
    OP = r.OP_CHECKSIGPQ
    # group, script, commit, pk item, tree leaf version, control byte, control tail, spk version, hash type, honest error
    specs = [('kill_version_blind', S, C, pk, r.LEAF_VER, r.CONTROL_BYTE, b'', 0x51, 0x01, 'not_p2mr'),
             ('kill_control_mod', S, C, pk, r.LEAF_VER, r.CONTROL_BYTE, bytes([0]), 0x52, 0x01, 'control_size'),
             ('kill_leaf_version', S, C, pk, 0xc2, 0xc3, b'', 0x52, 0x01, 'leaf_version'),
             ('kill_script_len', S + bytes([0x51]), C, pk, r.LEAF_VER, r.CONTROL_BYTE, b'', 0x52, 0x01, 'leaf_script'),
             ('kill_script_push', bytes([0x21]) + C + bytes([OP]), C, pk, r.LEAF_VER, r.CONTROL_BYTE, b'', 0x52, 0x01, 'leaf_script'),
             ('kill_pk_length', r.leaf_script(C_long), C_long, pk_long, r.LEAF_VER, r.CONTROL_BYTE, b'', 0x52, 0x01, 'pk_length'),
             ('kill_hash_type', S, C, pk, r.LEAF_VER, r.CONTROL_BYTE, b'', 0x52, 0x04, 'hash_type')]
    rows = []
    for group, script, commit, pk_item, tver, cbyte, tail, spkv, ht, err in specs:
        root = r.branch(r.leaf_hash(script, tver), sib)
        cb = bytes([cbyte]) + sib + tail
        spk = bytes([spkv, 0x20]) + root
        tx = {'version': 2, 'locktime': 1618,
              'vin': [{'txid': fx(group + '/p0'), 'vout': 0, 'sequence': 0xfffffffd},
                      {'txid': fx(group + '/p1'), 'vout': 2, 'sequence': 0xfffffffd}],
              'vout': [{'value': 500000, 'spk': bytes([0x52, 0x20]) + fx(group + '/o0')},
                       {'value': 249000, 'spk': bytes([0x00, 0x14]) + fx(group + '/o1')[:20]}]}
        spent = [{'value': 50000, 'spk': bytes([0x00, 0x14]) + fx(group + '/s0')[:20]},
                 {'value': 700000, 'spk': spk}]
        d = r.pq_digest(tx, spent, 1, ht, None, r.leaf_hash(script), commit)
        if d is None:
            fail(group + ': no digest')
        sig = sK.sign(d)
        if len(sig) != r.SIG_LEN:
            fail('signature length %d' % len(sig))
        w = [sig + bytes([ht]), pk_item, script, cb]
        rows.append(r.make_row('r618 ' + group, tx, spent, 1, w, False, err, {'group': group}))
    return rows


def main():
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        import oqs as real_oqs
    sys.modules['oqs'] = real_oqs
    b = load('r617_tools', R617_SRC)
    seed = b.load('r616_seed_tools', b.SEED_SRC)

    det = seed.Det()
    det.install()
    try:
        fake = seed.det_module(det)
        det.reset(MASTER)
        mA, repA, rowsA = b.build_r616(fake)
        extA, _ = b.ext_rows(mA, fake)
        killA = kill_rows(mA, fake)
        keys = det.counter
        det.reset(MASTER)
        mB, repB, rowsB = b.build_r616(fake)
        extB, _ = b.ext_rows(mB, fake)
        killB = kill_rows(mB, fake)
        req = {k: sorted(set(x)) for k, x in det.requests.items()}
    finally:
        det.restore()
        sys.modules['oqs'] = real_oqs
    if req != {'keygen': [32], 'sign': [32]}:
        fail('provider RNG profile %r' % req)
    fields = mA.r15.INPUT_FIELDS
    pin142, _, _ = b.canon(fields, rowsA + extA)
    full = rowsA + extA + killA
    pinF, uniqF, bytesF = b.canon(fields, full)
    pinFB, _, _ = b.canon(fields, rowsB + extB + killB)
    if pinF != pinFB:
        fail('149-row corpus not reproducible: %s vs %s' % (pinF, pinFB))
    if len(full) != 149 or uniqF != 149:
        fail('corpus shape %d rows, %d unique' % (len(full), uniqF))

    ver = real_oqs.Signature('ML-DSA-44')
    want = [(v['expected'], v['expected_error']) for v in full]
    for v, w in zip(full, want):
        got = v18(mA, v, ver)
        if got != w:
            fail('reference v18 misjudges %s: %r want %r' % (v['group'], got, w))
        if tuple(mA.verify16(v, ver)) != w or tuple(mA.r.verify_spend(v, ver)[:2]) != w:
            fail('R6.16 verify16 / R6.14 verify_spend disagree on ' + v['group'])

    kidx = {full[i]['group']: i for i in range(142, 149)}
    res, surv142, surv_after, ctrl_caught = {}, [], [], 0
    for mut in list(TARGETED) + list(CONTROL):
        got = [v18(mA, v, ver, mut)[0] for v in full]
        miss142 = [i for i in range(142) if got[i] != want[i][0]]
        miss_kill = sorted(full[i]['group'] for i in range(142, 149) if got[i] != want[i][0])
        label = TARGETED[mut][1] if mut in TARGETED else CONTROL[mut]
        labelled = [i for i in range(142) if label and want[i][1] == label]
        iso = [i for i in labelled if i in miss142]
        entry = {'rows_flipped_of_142': len(miss142), 'groups_flipped': sorted(set(full[i]['group'] for i in miss142)),
                 'rows_labelled_with_clause_error': len(labelled), 'labelled_rows_that_isolate_clause': len(iso),
                 'kill_rows_flipped': miss_kill}
        if mut in TARGETED:
            target = TARGETED[mut][0]
            if not got[kidx[target]]:
                fail('%s does not accept its own kill row %s' % (mut, target))
            if target not in miss_kill:
                fail('%s not caught by %s' % (mut, target))
            entry['split'] = SPLIT[mut]
            entry['kill_row'] = target
        elif miss142:
            ctrl_caught += 1
        if not miss142:
            surv142.append(mut)
        if not miss142 and not miss_kill:
            surv_after.append(mut)
        res[mut] = entry
    if surv_after:
        fail('mutants surviving the 149-row corpus: %r' % surv_after)
    unique_catch = {}
    for g, i in kidx.items():
        unique_catch[g] = sorted(mu for mu in res if g in res[mu]['kill_rows_flipped'] and res[mu]['rows_flipped_of_142'] == 0)

    out = {'scope': 'SIT-BIP-0002 v0.2 replay gate: single-clause isolation over R6.14 check_order; consensus unchanged',
           'method': 'remove or relax one verifier clause; a row isolates the clause iff the mutant flips its verdict',
           'seeded': {'inputs_sha256_r616': repA['inputs_sha256'], 'pin142': pin142,
                      'pin142_matches_turn342': pin142 == PIN142_T342, 'keys_derived': keys,
                      'provider_rng_requests': req},
           'corpus149': {'rows': len(full), 'accept': sum(1 for w in want if w[0]), 'canonical_sha256': pinF,
                         'canonical_bytes': bytesF, 'rebuild_identical': True},
           'mutants': res,
           'targeted_surviving_142': [mu for mu in surv142 if mu in TARGETED],
           'control_surviving_142': [mu for mu in surv142 if mu in CONTROL],
           'control_caught_by_142': ctrl_caught,
           'kill_row_catches_mutants_that_survive_142': unique_catch,
           'theft_class_mutants': 0,
           'theft_note': 'every kill row is signed by the key the leaf commits to; all 7 mutants are permissive chain splits, not thefts',
           'freeze_criterion': 'each clause in R6.14 check_order that a well-formed spend can reach has at least one isolating row; adopt the 149-row pin as the final v0.2 gate',
           'reference_agreement': 'v18 = R6.16 verify16 = R6.14 verify_spend on 149/149 rows (liboqs-python)'}
    print(json.dumps(out, indent=1, sort_keys=True))
    ts = [mu for mu in surv142 if mu in TARGETED]
    print('PASS r618 clause isolation: %d/7 targeted single-clause mutants match all 142 pinned verdicts (%s); %d/6 control mutants caught by the 142; 7 kill rows catch 7/7; 149-row corpus kills 13/13; reference 149/149 = verify16 = verify_spend; pin142_t342=%s; pin149=%s' % (
        len(ts), ','.join(ts) or 'none', ctrl_caught, pin142 == PIN142_T342, pinF))
    return 0


if __name__ == '__main__':
    sys.exit(main())
