#!/usr/bin/env python3
'''SIT-BIP-0002 R6.18 -- one v0.2 replay gate that every known broken verifier fails.

Two seeded corpora now compete for the v0.2 gate: R6.17's 138 rows (Turn 340, inputs
e6443d5b...) and the Red-Team's 134-row audit corpus (Turn 336, c5e84b63...). The 134-row corpus
has Turn 325's 2,422-byte signature item ending 0x01. The 138-row gate has no such row, so a
verifier that reads the hash type from the last byte of an oversized item, and accepts
transactions consensus rejects, may match every 138-row verdict.

R6.18 changes no consensus rule.
  U1 rebuild the R6.17 gate in this process; both R6.17 pins (inputs, answers) must reproduce.
  U2 replay the 138 rows blind through 19 broken verifiers (R6.15 x4, Turn 325 x8, R6.16 x7)
     and 6 answer readers.
  U3 if any broken verifier matches all 138 verdicts, append 3 rows on a new P2MR tree whose keys
     continue the R6.17 seed sequence (xi_7 leaf K, xi_8 sibling S, xi_9 attacker A) with FIPS 204
     deterministic signing (rnd = 0^32, fixture only):
       r618_valid_0x01          honest spend                                -> accept
       r618_length_2422_0x01    same signature || 0x00 0x01 (2,422 bytes)   -> reject sig_length
       r618_foreign_leaf_0x01   attacker leaf, key, valid sig, K's path     -> reject merkle_root
     The 141-row inputs file then becomes the single v0.2 gate; the 134-row corpus stays an audit.
     If no broken verifier survives, the R6.17 pin stands and nothing new is written.
  U4 on the final gate: 3 reference verifiers match every verdict, every broken verifier misses
     at least one, readers either cannot run or agree, and named theft rows catch the theft bugs.
'''
import hashlib, importlib, importlib.util, io, contextlib, json, os, sys, warnings

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
T325_SRC = os.path.join(ROOT, 'implementation', 'redteam', 'r614_spend_bundle_shortcut_audit.py')
OUT_IN = os.path.join(HERE, 'sit_bip_0002_r618_gate_inputs.json')
OUT_ANS = os.path.join(HERE, 'sit_bip_0002_r618_gate_answers.json')
R617_PIN = 'e6443d5b8e766e74adeae29e7c8c001590b703c6ade6087f54de3430cef62d09'
R617_ANS = 'e1a94e4d5d6efd31811865dfe718e54d43b1d82f8303361a844b7be5cf78e4e6'
MASTER = b'v0.2-gate'
FIRST_NEW_KEY = 7
P2MR, WPKH = bytes([0x52, 0x20]), bytes([0x00, 0x14])
R615_BROKEN = ('first_seen_signature', 'explicit_zero_suffix', 'lax_length', 'archive_key')
R615_READERS = ('stored_digest', 'mutation_label', 'hint_hash_type')
T325_BROKEN = ('sig_blind_memo', 'lax_length', 'lenient_parser', 'extra_items',
               'skip_key_commit', 'skip_merkle', 'lax_bit0', 'legacy_key_tag')
T325_READERS = ('stored_digest', 'label_oracle', 'row_pubkey_field')
R616_BROKEN = ('skip_key_commit', 'lenient_parser', 'extra_items_last4', 'extra_items_first4',
               'no_merkle', 'accept_c0', 'legacy_tag')
REQUIRED = {'t325:skip_key_commit': 'foreign_key_valid_sig', 'r616:skip_key_commit': 'foreign_key_valid_sig',
            't325:skip_merkle': 'foreign_leaf_valid_sig', 'r616:no_merkle': 'foreign_leaf_valid_sig',
            't325:lax_length': 'oversize_item'}
RT134_GROUP_MAP = {'t325:foreign_key_valid_sig': 'foreign_key_valid_sig', 't325:extra_stack_item': 'extra_item',
                   't325:noncanonical_compactsize': 'noncanonical_encoding', 't325:trailing_byte': 'noncanonical_encoding',
                   't325:length_2422': 'oversize_item', 't326:honest_leaf_valid': 'r618_valid',
                   't326:foreign_leaf_valid_sig': 'foreign_leaf_valid_sig', 'r614:control': 'carrier_control'}
CLAUSES = [
    'U1: the R6.17 138-row gate must rebuild to inputs ' + R617_PIN[:16] + ' and answers ' + R617_ANS[:16],
    'U2: every known broken verifier (R6.15 x4, Turn 325 x8, R6.16 x7) is replayed blind on the gate',
    'U3: rows are added only for a broken verifier that matches every gate verdict; added keys continue the R6.17 seed index (xi_7..)',
    'U4: credit requires the receipt to report the final inputs SHA-256 and match every accept/reject verdict; error labels are informative']


def fail(msg):
    print('FAIL R6.18: ' + str(msg))
    sys.exit(1)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def load_quiet(name, path):
    if not os.path.exists(path):
        fail('missing ' + path)
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            spec.loader.exec_module(mod)
    except SystemExit as e:
        fail('loading %s exited %r: %s' % (path, e.code, buf.getvalue()[-300:]))
    return mod


def extra_rows(det, r):
    det.reset(MASTER)
    det.counter = FIRST_NEW_KEY
    pkK, skK = det.keypair()
    pkS, _ = det.keypair()
    pkA, skA = det.keypair()
    if det.counter != FIRST_NEW_KEY + 3 or len({pkK, pkS, pkA}) != 3:
        fail('seeded keys 7..9')
    cK, cS, cA = r.key_commit(pkK), r.key_commit(pkS), r.key_commit(pkA)
    sK, sA = r.leaf_script(cK), r.leaf_script(cA)
    lK, lS, lA = r.leaf_hash(sK), r.leaf_hash(r.leaf_script(cS)), r.leaf_hash(sA)
    spk = P2MR + r.branch(lK, lS)
    cb = bytes([r.CONTROL_BYTE]) + lS

    def fx(label):
        return r.tagged('Sitoshi/R6.18/' + label, b'')
    tx = {'version': 2, 'locktime': 1618,
          'vin': [{'txid': fx('prevout0'), 'vout': 0, 'sequence': 0xfffffffd},
                  {'txid': fx('prevout1'), 'vout': 2, 'sequence': 0xfffffffd}],
          'vout': [{'value': 610000, 'spk': WPKH + fx('out0')[:20]}]}
    spent = [{'value': 250000, 'spk': WPKH + fx('spent0')[:20]}, {'value': 380000, 'spk': spk}]
    dK = r.pq_digest(tx, spent, 1, 0x01, None, lK, cK)
    dA = r.pq_digest(tx, spent, 1, 0x01, None, lA, cA)
    if dK is None or dA is None:
        fail('digest')
    sigK, sigA = det.sign(skK, dK), det.sign(skA, dA)
    if len(sigK) != r.SIG_LEN or len(sigA) != r.SIG_LEN:
        fail('signature length')
    spec = [('r618_valid_0x01 r618_valid', 'r618_valid', [sigK + bytes([1]), pkK, sK, cb], True, None),
            ('r618_length_2422_0x01 oversize_item', 'oversize_item', [sigK + bytes([0, 1]), pkK, sK, cb], False, 'sig_length'),
            ('r618_foreign_leaf_0x01 foreign_leaf_valid_sig', 'foreign_leaf_valid_sig', [sigA + bytes([1]), pkA, sA, cb], False, 'merkle_root')]
    return [r.make_row(n, tx, spent, 1, w, e, err, {'group': g}) for n, g, w, e, err in spec]


def evaluate(V, rows, amap, fields):
    out = {}
    for name, factory in V.items():
        fn = factory()
        misses, cannot, label = [], 0, 0
        for x in rows:
            a = amap[x['row_id']]
            try:
                got = tuple(fn({k: x[k] for k in fields}))
            except KeyError:
                cannot += 1
                continue
            if got[0] != a['expected']:
                misses.append(a['group'])
            elif got[1] != a['expected_error']:
                label += 1
        out[name] = {'verdict_misses': len(misses), 'caught_by_groups': sorted(set(misses)),
                     'cannot_run': cannot, 'label_only_diffs': label}
    return out


def main():
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        import oqs as real_oqs
    r617 = importlib.import_module('sit_bip_0002_r617_seeded_gate')
    rt = load_quiet('r616_rt_seeded_r618', r617.RT_SRC)
    r16 = importlib.import_module('sit_bip_0002_r616_gate_corpus')
    r15, r14 = r16.r15, r16.r
    fields = r15.INPUT_FIELDS

    det = rt.Det()
    det.install()
    try:
        sys.modules['oqs'] = rt.det_module(det)
        A = r617.build(det, MASTER, r14, r15, r16)
        E1 = extra_rows(det, r14)
        E2 = extra_rows(det, r14)
        liboqs_version = det.L.OQS_version().decode()
    finally:
        det.restore()
        sys.modules['oqs'] = real_oqs

    if A['keys'] != 7:
        fail('R6.17 build derived %d keys' % A['keys'])
    if A['sha']['in16'] != R617_PIN or A['sha']['ans16'] != R617_ANS:
        fail('R6.17 pin not reproduced across processes: inputs %s answers %s' % (A['sha']['in16'], A['sha']['ans16']))
    ext_inputs = [{k: v[k] for k in fields} for v in E1]
    if json.dumps(ext_inputs, sort_keys=True) != json.dumps([{k: v[k] for k in fields} for v in E2], sort_keys=True):
        fail('seeded R6.18 rows not byte-identical across two builds')

    T325 = load_quiet('t325_r618', T325_SRC)
    ver = real_oqs.Signature('ML-DSA-44')

    def mk(kind, mode):
        def factory():
            st, ctx = {}, T325.new_ctx()
            if kind == 'r616':
                return lambda v: r16.verify16(v, ver, mode)
            if kind == 'r615':
                return lambda v: r15.verify(v, ver, mode, st)
            return lambda v: T325.verify(v, ver, mode or 'reference', ctx)
        return factory
    REFS = {'r616:reference': mk('r616', None), 'r615:reference': mk('r615', None), 't325:reference': mk('t325', None)}
    BROKEN = {}
    BROKEN.update({'r615:' + m: mk('r615', m) for m in R615_BROKEN})
    BROKEN.update({'t325:' + m: mk('t325', m) for m in T325_BROKEN})
    BROKEN.update({'r616:' + m: mk('r616', m) for m in R616_BROKEN})
    READERS = {}
    READERS.update({'r615:' + m: mk('r615', m) for m in R615_READERS})
    READERS.update({'t325:' + m: mk('t325', m) for m in T325_READERS})
    ALL = dict(REFS, **BROKEN, **READERS)

    base_in = json.loads(A['blobs']['in16'])
    rows138 = base_in['inputs']
    amap = {a['row_id']: a for a in json.loads(A['blobs']['ans16'])['answers']}
    res138 = evaluate(ALL, rows138, amap, fields)
    for n in REFS:
        if res138[n]['verdict_misses'] or res138[n]['cannot_run']:
            fail('%s on 138 rows: %r' % (n, res138[n]))
    survivors138 = sorted(n for n in BROKEN if res138[n]['verdict_misses'] == 0)
    extended = bool(survivors138)

    rows, final_in_sha, final_ans_sha = rows138, R617_PIN, R617_ANS
    if extended:
        for v in E1:
            for n, fn in (('r616', lambda x: r16.verify16(x, ver)), ('r614', lambda x: tuple(r14.verify_spend(x, ver)[:2])),
                          ('t325', lambda x: tuple(T325.verify(x, ver, 'reference', T325.new_ctx())))):
                if tuple(fn(v)) != (v['expected'], v['expected_error']):
                    fail('%s reference gives %r on %s' % (n, fn(v), v['name']))
        add = []
        for v in E1:
            inp = {k: v[k] for k in fields}
            rid = sha(json.dumps(inp, sort_keys=True).encode())
            if rid in amap:
                fail('duplicate row id ' + v['name'])
            amap[rid] = {'row_id': rid, 'expected': v['expected'], 'expected_error': v['expected_error'],
                         'group': v['group'], 'name': v['name']}
            add.append(dict(inp, row_id=rid))
        rows = sorted(rows138 + add, key=lambda x: x['row_id'])
        ans_blob = json.dumps({'schema': 'sit-bip-0002-blind-answers/1', 'rule': 'SIT-BIP-0002 R6.18',
                               'answers': [amap[x['row_id']] for x in rows]}, sort_keys=True, indent=1).encode()
        in_blob = json.dumps({'schema': 'sit-bip-0002-blind-inputs/1', 'rule': 'SIT-BIP-0002 R6.18', 'consensus_change': False,
                              'base_gate': {'rule': 'SIT-BIP-0002 R6.17', 'inputs_sha256': R617_PIN, 'answers_sha256': R617_ANS},
                              'encodings': base_in.get('encodings'), 'hash_type_clauses': base_in.get('hash_type_clauses'),
                              'gate_clauses': base_in.get('gate_clauses', []) + CLAUSES,
                              'canonical_key_commit_tag': r14.KEY_TAG, 'seed_rule': 'xi_i = SHA256(Sitoshi/R6.16/corpus-seed/ || v0.2-gate || u32le(i)); R6.18 rows use i = 7, 8, 9',
                              'answers_sha256': sha(ans_blob),
                              'replay_protocol': ['read only this file; do not open the answers file until every verdict is written',
                                                  'for each row parse signed_tx_hex canonically, take the witness of input_index, apply encodings.check_order',
                                                  'emit (row_id, accept); credit requires %d/%d verdict matches against answers_sha256' % (len(rows), len(rows))],
                              'inputs': rows}, sort_keys=True, indent=1).encode()
        with open(OUT_IN, 'wb') as f:
            f.write(in_blob)
        with open(OUT_ANS, 'wb') as f:
            f.write(ans_blob)
        final_in_sha, final_ans_sha = sha(in_blob), sha(ans_blob)
        resF = evaluate(ALL, rows, amap, fields)
    else:
        resF = res138

    for n in REFS:
        if resF[n]['verdict_misses'] or resF[n]['cannot_run']:
            fail('%s on final gate: %r' % (n, resF[n]))
    alive = [n for n in BROKEN if resF[n]['verdict_misses'] == 0]
    if alive:
        fail('broken verifiers still match every verdict on the final gate: %r' % alive)
    for n in READERS:
        if resF[n]['verdict_misses']:
            fail('answer reader %s disagrees with the reference in blind mode: %r' % (n, resF[n]))
    groups = {}
    for x in rows:
        g = amap[x['row_id']]['group']
        groups[g] = groups.get(g, 0) + 1
    for s, g in REQUIRED.items():
        if g in groups and g not in resF[s]['caught_by_groups']:
            fail('%s not caught by %s (caught by %r)' % (s, g, resF[s]['caught_by_groups']))
    rt134_cover = {k: (g in groups) for k, g in RT134_GROUP_MAP.items()}
    if extended and not all(rt134_cover.values()):
        fail('Red-Team 134-row groups missing from the final gate: %r' % rt134_cover)
    acc = sum(1 for x in rows if amap[x['row_id']]['expected'])

    with open(os.path.abspath(__file__), 'rb') as f:
        src = sha(f.read())
    report = {'rule': 'SIT-BIP-0002 R6.18', 'consensus_change': False, 'liboqs': liboqs_version,
              'r617_pin_reproduced_cross_process': True, 'r617_inputs_sha256': R617_PIN, 'r617_answers_sha256': R617_ANS,
              'broken_verifiers': len(BROKEN), 'answer_readers': len(READERS),
              'survivors_of_138_row_gate': survivors138, 'gate_extended': extended,
              'r618_rows_added': len(E1) if extended else 0, 'r618_rows_byte_identical_two_builds': True,
              'final_rows': len(rows), 'final_accept': acc, 'final_reject': len(rows) - acc, 'final_groups': groups,
              'final_inputs_sha256': final_in_sha, 'final_answers_sha256': final_ans_sha,
              'on_138': {n: {'verdict_misses': res138[n]['verdict_misses'], 'cannot_run': res138[n]['cannot_run']} for n in ALL},
              'on_final': resF, 'required_catchers': REQUIRED, 'redteam_134_group_coverage': rt134_cover,
              'clauses': CLAUSES, 'source_sha256': src}
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS R6.18: R6.17 pin %s reproduced cross-process; %d/%d broken verifiers survived the 138-row gate (%s); final gate %d rows (%d accept/%d reject) catches %d/%d, 3 references exact, %d readers inert; inputs_sha256=%s' % (
        R617_PIN[:16], len(survivors138), len(BROKEN), ','.join(survivors138) or 'none', len(rows), acc, len(rows) - acc,
        len(BROKEN), len(BROKEN), len(READERS), final_in_sha))
    return 0


if __name__ == '__main__':
    sys.exit(main())
