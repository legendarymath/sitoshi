#!/usr/bin/env python3
'''SIT-BIP-0002 R6.15 -- blind spend replay and 38 adversarial P2MR spends for the v0.2 gate.

Turn 321 (Red-Team) showed that 7 shortcut verifiers would match all 77 R6.11 verdicts,
because every row carries its own answers and each cell reuses one signature under one
key. R6.14 (Turn 322) made each row a real P2MR spend. R6.15 changes no consensus rule.
It closes Turn 321 in the published corpus itself:

  1. Blind format. The gate corpus is split into an inputs file (row_id, signed_tx_hex,
     spent_outputs, input_index; sorted by row_id) and a separate answers file. A
     verifier sees no digest, label, hash type, key or signature field.
  2. 38 adversarial spends under a second row-local key and P2MR tree: 14 valid (one per
     cell), 14 single-bit signature flips, 6 hash-type suffix mismatches, 2 explicit
     0x00 suffixes, one 2,422-byte and one 2,419-byte signature item.
  3. R6.10 text gains three explicit clauses, already enforced by the R6.14 verifier:
     H1 the hash type comes only from the signature item (2,420 bytes means 0x00, else the
        last byte); H2 a 2,421-byte item ending in 0x00 is invalid; H3 an ML-DSA-44
        signature item is exactly 2,420 or 2,421 bytes.
  4. Key-commitment tag ruling: 'SitoshiPQ/KeyCommit' is canonical (R6.9, R6.10, R6.14).

Checks: the reference verifier reproduces all 77 + 38 verdicts, in file order and blind,
and agrees with R6.14 verify_spend on every row and the 12 carrier controls; each of 7
shortcut verifiers matches all 77 original verdicts and is then caught by the blind format
or by a new row group; 3 real digest bugs fail the original 77.
'''
import contextlib, hashlib, importlib, io, json, os, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
r = importlib.import_module('sit_bip_0002_r614_spend_bundle')
OUT_IN = os.path.join(HERE, 'sit_bip_0002_r615_blind_inputs.json')
OUT_ANS = os.path.join(HERE, 'sit_bip_0002_r615_blind_answers.json')
INPUT_FIELDS = ('signed_tx_hex', 'spent_outputs', 'input_index')
CANONICAL_TAG = 'SitoshiPQ/KeyCommit'
SUPERSEDED_TAGS = {'SitPQ/KeyCommit': ['sit_bip_0002_sighash.py', 'sit_bip_0002_key_reference.py'],
                   'Sitoshi/PQKey': ['sit_bip_0002_r6_canonical_charge.py'],
                   'SitoshiPQKeyCommit': ['sit_bip_0002_r7_uniform_margin.py']}
SHORTCUTS = ('stored_digest', 'mutation_label', 'first_seen_signature', 'hint_hash_type',
             'explicit_zero_suffix', 'lax_length', 'archive_key')
EXPECTED_CATCH = {'stored_digest': 'blind', 'mutation_label': 'blind',
                  'first_seen_signature': 'sig_bitflip', 'hint_hash_type': 'suffix_mismatch',
                  'explicit_zero_suffix': 'explicit_zero_suffix', 'lax_length': 'length_2422',
                  'archive_key': 'row_key_valid'}
BUGS = ('digest_drops_annex', 'digest_ignores_amounts', 'digest_ignores_hash_type')
HASH_TYPE_CLAUSES = [
    'H1: the hash type is taken only from the witness signature item: 2,420 bytes means 0x00, 2,421 bytes means the last byte',
    'H2: a 2,421-byte signature item whose last byte is 0x00 is invalid (BIP-341 analog)',
    'H3: an ML-DSA-44 signature item is exactly 2,420 or 2,421 bytes; any other length is invalid']


def require(cond, msg):
    if not cond:
        print('FAIL R6.15: ' + str(msg))
        sys.exit(1)


def digest(tx, spent, idx, ht, annex, lh, commit, mode):
    if mode == 'digest_ignores_amounts':
        spent = [{'value': 0, 'spk': s['spk']} for s in spent]
    if mode == 'digest_drops_annex':
        annex = None
    m = r.sigmsg(tx, spent, idx, ht, 2, annex)
    if m is None:
        return None
    if mode == 'digest_ignores_hash_type':
        m = bytes([0]) + m[1:]
    ext = lh + bytes([0]) + r.u32(r.CODESEP_NONE) + bytes([r.ALG_ID]) + commit
    return r.tagged('TapSighash', bytes([0]) + m + ext)


def native(ver, d, sig, pk):
    try:
        return bool(ver.verify(d, sig, pk))
    except Exception:
        return False


def verify(v, ver, mode, state):
    '''Mirror of R6.14 verify_spend; mode None is the reference, other modes are shortcuts or bugs.'''
    try:
        tx, stacks = r.parse_tx(bytes.fromhex(v['signed_tx_hex']))
    except ValueError:
        return False, 'tx_decode'
    spent = [{'value': o['value'], 'spk': bytes.fromhex(o['spk_hex'])} for o in v['spent_outputs']]
    if len(spent) != len(tx['vin']):
        return False, 'spent_count'
    idx = v['input_index']
    if not 0 <= idx < len(tx['vin']):
        return False, 'input_index'
    spk = spent[idx]['spk']
    if len(spk) != 34 or spk[:2] != bytes([0x52, 0x20]):
        return False, 'not_p2mr'
    st = list(stacks[idx])
    annex = None
    if len(st) >= 2 and st[-1][:1] == bytes([0x50]):
        annex = st.pop()
    if len(st) != 4:
        return False, 'witness_arity'
    item, pk, script, cb = st
    if len(cb) < 1 or (len(cb) - 1) % 32 or (len(cb) - 1) // 32 > 128:
        return False, 'control_size'
    if cb[0] & 0xfe != r.LEAF_VER:
        return False, 'leaf_version'
    if cb[0] & 1 != 1:
        return False, 'control_bit0'
    h = r.leaf_hash(script, cb[0] & 0xfe)
    for j in range((len(cb) - 1) // 32):
        h = r.branch(h, cb[1 + 32 * j:33 + 32 * j])
    if h != spk[2:]:
        return False, 'merkle_root'
    if len(script) != 34 or script[0] != 0x20 or script[33] != r.OP_CHECKSIGPQ:
        return False, 'leaf_script'
    if len(pk) != r.PK_LEN:
        return False, 'pk_length'
    commit = script[1:33]
    if r.key_commit(pk) != commit:
        return False, 'key_commit'
    pk_used = state.setdefault('archive_pk', pk) if mode == 'archive_key' else pk
    n = len(item)
    if n == r.SIG_LEN:
        ht, sig = 0, item
    elif n == r.SIG_LEN + 1:
        ht, sig = item[-1], item[:-1]
        if ht == 0 and mode != 'explicit_zero_suffix':
            return False, 'explicit_default_hash_type'
    elif mode == 'lax_length' and n > r.SIG_LEN + 1:
        ht, sig = item[r.SIG_LEN], item[:r.SIG_LEN]
    elif mode == 'lax_length':
        ht, sig = 0, item
    else:
        return False, 'sig_length'
    if mode == 'hint_hash_type' and 'hash_type' in v:
        ht = v['hash_type']
    if ht not in r.HASH_TYPES:
        return False, 'hash_type'
    d = digest(tx, spent, idx, ht, annex, r.leaf_hash(script), commit, mode)
    if d is None:
        return False, 'single_no_output'
    if mode == 'stored_digest':
        ok = v['expected_digest'] is not None and native(ver, bytes.fromhex(v['expected_digest']), sig, pk)
    elif mode == 'mutation_label':
        ok = v['mutation'] is None or v['bip341_commits_mutation'] is False
    elif mode == 'first_seen_signature':
        seen = state.setdefault('seen', {})
        ok = seen.setdefault(bytes(sig), d) == d
    else:
        ok = native(ver, d, sig, pk_used)
    return ok, (None if ok else 'sig_invalid')


def adversarial(oqs):
    sB, sC = oqs.Signature('ML-DSA-44'), oqs.Signature('ML-DSA-44')
    pkB, pkC = sB.generate_keypair(), sC.generate_keypair()
    require(len(pkB) == r.PK_LEN and pkB != pkC, 'second key')
    commit = r.key_commit(pkB)
    script = r.leaf_script(commit)
    lh = r.leaf_hash(script)
    sh = r.leaf_hash(r.leaf_script(r.key_commit(pkC)))
    cb = bytes([r.CONTROL_BYTE]) + sh
    spk = bytes([0x52, 0x20]) + r.branch(lh, sh)

    def fx(label):
        return r.tagged('Sitoshi/R6.15/' + label, b'')
    tx = {'version': 2, 'locktime': 777,
          'vin': [{'txid': fx('prevout0'), 'vout': 0, 'sequence': 0xfffffffd},
                  {'txid': fx('prevout1'), 'vout': 2, 'sequence': 0xffffffff}],
          'vout': [{'value': 250000, 'spk': bytes([0x52, 0x20]) + fx('out0')},
                   {'value': 748000, 'spk': bytes([0x00, 0x14]) + fx('out1')[:20]}]}
    spent = [{'value': 50000, 'spk': bytes([0x00, 0x14]) + fx('spent0')[:20]},
             {'value': 950000, 'spk': spk}]
    idx = 1
    rows = []

    def add(name, group, item, annex, ht_meta, expected, err, d):
        w = [item, pkB, script, cb] + ([annex] if annex is not None else [])
        rows.append(r.make_row(name, tx, spent, idx, w, expected, err, {
            'group': group, 'cell': name.split(' ')[0], 'hash_type': ht_meta, 'pubkey_hex': pkB.hex(),
            'signature_hex': item[:r.SIG_LEN].hex(), 'mutation': None if group == 'row_key_valid' else group,
            'bip341_commits_mutation': None, 'expected_digest': d.hex() if d is not None else None}))
        return w

    sigs, k, wu = {}, 0, None
    for ht in r.HASH_TYPES:
        for a in (0, 1):
            cell = '0x%02x/annex=%d' % (ht, a)
            annex = (bytes([0x50]) + b'sitoshi-r615') if a else None
            d = r.pq_digest(tx, spent, idx, ht, annex, lh, commit)
            require(d is not None, cell + ' digest')
            sig = sB.sign(d)
            require(len(sig) == r.SIG_LEN, cell + ' sig length')
            sigs[(ht, a)] = (sig, d, annex)
            suf = bytes([ht]) if ht else b''
            w = add(cell + ' row_key_valid', 'row_key_valid', sig + suf, annex, ht, True, None, d)
            if ht == 0 and a == 0:
                wu = r.witness_bytes(w)
            bad = bytearray(sig)
            bad[(97 * k + 13) % r.SIG_LEN] ^= 1 << (k % 8)
            add(cell + ' sig_bitflip', 'sig_bitflip', bytes(bad) + suf, annex, ht, False, 'sig_invalid', d)
            k += 1
    for signed, suffix in ((0x00, 0x01), (0x01, 0x81), (0x81, 0x01), (0x02, 0x03), (0x03, 0x02), (0x82, 0x83)):
        sig = sigs[(signed, 0)][0]
        d = r.pq_digest(tx, spent, idx, suffix, None, lh, commit)
        add('suffix_0x%02x_on_0x%02x_sig suffix_mismatch' % (suffix, signed), 'suffix_mismatch',
            sig + bytes([suffix]), None, signed, False, 'sig_invalid', d)
    for a in (0, 1):
        sig, _, annex = sigs[(0, a)]
        add('explicit_0x00_annex=%d explicit_zero_suffix' % a, 'explicit_zero_suffix', sig + bytes([0]),
            annex, 0, False, 'explicit_default_hash_type', None)
    add('sig_item_2422 length_2422', 'length_2422', sigs[(1, 0)][0] + bytes([1, 0]), None, 1, False, 'sig_length', None)
    add('sig_item_2419 length_2419', 'length_2419', sigs[(0, 0)][0][:-1], None, 0, False, 'sig_length', None)
    return rows, wu


def main():
    import oqs
    buf = io.StringIO()
    with contextlib.redirect_stdout(buf):
        rc = r.main()
    require(rc == 0 and 'PASS R6.14' in buf.getvalue(), 'R6.14 base run')
    with open(r.OUT) as f:
        b614 = json.load(f)
    orig, ctrl = b614['vectors'], b614['carrier_controls']
    require(len(orig) == 77 and sum(1 for v in orig if v['expected']) == 32, 'R6.14 corpus shape')
    require(len(ctrl) == 12, 'R6.14 carrier controls')
    for v in orig:
        v['group'] = 'original'
    ver = oqs.Signature('ML-DSA-44')
    adv, wu = adversarial(oqs)
    groups = {}
    for v in adv:
        groups[v['group']] = groups.get(v['group'], 0) + 1
    require(len(adv) == 38 and sum(1 for v in adv if v['expected']) == 14, 'adversarial shape')
    require(wu == 3808, 'depth-1 P2MR ML-DSA-44 witness should be 3,808 WU, got %s' % wu)
    aug = orig + adv

    for v in aug + ctrl:
        mine, theirs = verify(v, ver, None, {}), r.verify_spend(v, ver)[:2]
        require(mine == theirs, 'reference differs from R6.14 verify_spend on ' + v['name'])
    for v in aug:
        require(verify(v, ver, None, {}) == (v['expected'], v['expected_error']), 'reference verdict ' + v['name'])

    inputs, answers = {}, {}
    for v in aug:
        inp = {k: v[k] for k in INPUT_FIELDS}
        rid = hashlib.sha256(json.dumps(inp, sort_keys=True).encode()).hexdigest()
        require(rid not in inputs, 'duplicate row id')
        inputs[rid] = dict(inp, row_id=rid)
        answers[rid] = {'row_id': rid, 'expected': v['expected'], 'expected_error': v['expected_error'],
                        'group': v['group'], 'name': v['name']}
    order = sorted(inputs)
    blind_rows = [inputs[k] for k in order]
    blind_ans = [answers[k] for k in order]
    require(all(set(x) == set(INPUT_FIELDS) | {'row_id'} for x in blind_rows), 'blind rows carry only inputs')

    def score(rows, ans, mode):
        state, vm, tm = {}, [], 0
        for v, a in zip(rows, ans):
            try:
                got = verify(v, ver, mode, state)
            except KeyError:
                got = (None, 'missing_answer_field')
            if got[0] != a['expected']:
                vm.append(a['group'])
            if got != (a['expected'], a['expected_error']):
                tm += 1
        return vm, tm

    t0 = time.perf_counter()
    ref_vm, ref_tm = score(blind_rows, blind_ans, None)
    blind_ms = (time.perf_counter() - t0) * 1000.0
    require(not ref_vm and ref_tm == 0, 'blind reference replay %d verdict / %d tuple mismatches' % (len(ref_vm), ref_tm))

    shortcut_report = {}
    for s in SHORTCUTS:
        o_vm, _ = score(orig, orig, s)
        require(not o_vm, '%s should match all 77 original verdicts (Turn 321), missed %d' % (s, len(o_vm)))
        a_vm, a_tm = score(aug, aug, s)
        caught = sorted(set(g for g in a_vm if g != 'original'))
        b_vm, _ = score(blind_rows, blind_ans, s)
        target = EXPECTED_CATCH[s]
        require((len(b_vm) > 0) if target == 'blind' else (target in caught), '%s not caught by %s' % (s, target))
        shortcut_report[s] = {'matches_original_77': True, 'caught_by_new_groups': caught,
                              'new_row_verdict_misses': sum(1 for g in a_vm if g != 'original'),
                              'blind_verdict_misses_of_115': len(b_vm), 'expected_catcher': target}
    bug_report = {}
    for b in BUGS:
        b_vm, _ = score(orig, orig, b)
        require(b_vm, b + ' should fail the original 77')
        bug_report[b] = len(b_vm)

    tag_check = {t: r.tagged(t, bytes([r.ALG_ID]) + b'x') != r.tagged(CANONICAL_TAG, bytes([r.ALG_ID]) + b'x') for t in SUPERSEDED_TAGS}
    require(r.KEY_TAG == CANONICAL_TAG and all(tag_check.values()), 'canonical key tag')

    ans_blob = json.dumps({'schema': 'sit-bip-0002-blind-answers/1', 'rule': 'SIT-BIP-0002 R6.15', 'answers': blind_ans},
                          sort_keys=True, indent=1).encode()
    in_blob = json.dumps({'schema': 'sit-bip-0002-blind-inputs/1', 'rule': 'SIT-BIP-0002 R6.15', 'consensus_change': False,
                          'encodings': b614['encodings'], 'hash_type_clauses': HASH_TYPE_CLAUSES,
                          'canonical_key_commit_tag': CANONICAL_TAG,
                          'answers_sha256': hashlib.sha256(ans_blob).hexdigest(),
                          'replay_protocol': ['read only this file; do not open the answers file until every verdict is written',
                                              'for each row parse signed_tx_hex, take the witness of input_index, apply encodings.check_order',
                                              'emit (row_id, accept, error); then compare with the answers file whose sha256 is answers_sha256'],
                          'inputs': blind_rows}, sort_keys=True, indent=1).encode()
    with open(OUT_IN, 'wb') as f:
        f.write(in_blob)
    with open(OUT_ANS, 'wb') as f:
        f.write(ans_blob)
    with open(os.path.abspath(__file__), 'rb') as f:
        src = hashlib.sha256(f.read()).hexdigest()
    report = {'rule': 'SIT-BIP-0002 R6.15', 'consensus_change': False,
              'original_rows': 77, 'adversarial_rows': len(adv), 'adversarial_groups': groups,
              'total_rows': len(aug), 'accept': sum(1 for v in aug if v['expected']),
              'reject': sum(1 for v in aug if not v['expected']),
              'reference_agrees_with_r614_rows_plus_controls': len(aug) + len(ctrl),
              'blind_reference_matches': len(aug) - len(ref_vm), 'blind_replay_ms_total': round(blind_ms, 3),
              'shortcuts': shortcut_report, 'digest_bug_misses_on_original_77': bug_report,
              'depth1_p2mr_mldsa_witness_wu': wu, 'hash_type_clauses': HASH_TYPE_CLAUSES,
              'canonical_key_commit_tag': CANONICAL_TAG, 'superseded_key_commit_tags': SUPERSEDED_TAGS,
              'inputs_file': os.path.basename(OUT_IN), 'inputs_sha256': hashlib.sha256(in_blob).hexdigest(),
              'answers_file': os.path.basename(OUT_ANS), 'answers_sha256': hashlib.sha256(ans_blob).hexdigest(),
              'source_sha256': src}
    print(json.dumps(report, indent=1, sort_keys=True))
    by_blind = sum(1 for s in SHORTCUTS if EXPECTED_CATCH[s] == 'blind')
    print('PASS R6.15: %d rows (%d accept/%d reject) replayed blind %d/%d; 7/7 shortcuts match original 77, caught: %d by blind format, %d by new row groups; %d/3 digest bugs fail original 77; witness %d WU; inputs %s' % (
        len(aug), report['accept'], report['reject'], report['blind_reference_matches'], len(aug),
        by_blind, len(SHORTCUTS) - by_blind, len(bug_report), wu, report['inputs_sha256'][:16]))
    return 0


if __name__ == '__main__':
    sys.exit(main())
