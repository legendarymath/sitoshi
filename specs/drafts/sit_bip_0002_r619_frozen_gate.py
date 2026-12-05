#!/usr/bin/env python3
'''SIT-BIP-0002 R6.19 -- freeze the v0.2 replay gate at 144 seeded rows.

R6.18 (Turn 344) produced one 141-row gate, inputs c91c9ac0..., that catches all 19 broken
verifiers it knew about. Red-Team Turn 342 then found four verifiers that split the chain yet
match every R6.16 verdict:
  lax_length_last   hash type from the LAST byte of an oversized item
  no_depth_cap      drops the 128-step control-path limit
  depth_cap_127     off by one: rejects a valid 128-deep path
  skip_leaf_opcode  never checks the leaf's final OP_CHECKSIGPQ byte
R6.18's 2,422-byte row (sig || 0x00 0x01) should already catch lax_length_last.
The other three have no catching row in the 141-row gate.

R6.19 changes no consensus rule.
  Z1 rerun R6.18 in this process; its inputs SHA-256 must reproduce c91c9ac0...
  Z2 append 3 rows on a new P2MR tree. The keys continue the seed sequence (xi_10 leaf key K,
     xi_11 sibling S) and the signatures use FIPS 204 deterministic signing (rnd = 0^32, fixtures only):
       r619_depth_128_valid    128-deep path, honest spend           -> accept
       r619_depth_129          129-deep path, valid signature        -> reject control_size
       r619_leaf_opcode_0xac   leaf 0x20||C||0xac, valid PQ sig      -> reject leaf_script
  Z3 replay all 144 rows blind through the 19 R6.18 broken verifiers and the 4 Turn 342 verifiers;
     every broken verifier must miss at least one verdict, each caught by its named row.
  Z4 freeze: R6.14-R6.19 is six gate revisions (Directive 9 cap). Only a verifier that can steal
     coins (key commit, Merkle root, signature) reopens the v0.2 gate. Any other new shortcut goes
     to a v0.3 supplement file and does not change the v0.2 pin.
'''
import contextlib, hashlib, importlib, importlib.util, io, json, os, sys, tempfile, warnings

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
RT617_SRC = os.path.join(ROOT, 'implementation', 'redteam', 'r617_gate_boundary_audit.py')
OUT_IN = os.path.join(HERE, 'sit_bip_0002_r619_gate_inputs.json')
OUT_ANS = os.path.join(HERE, 'sit_bip_0002_r619_gate_answers.json')
R618_PIN = 'c91c9ac0bae187b92ef362a81e401c82e66152e6d2da58e0473452fb530f243a'
MASTER = b'v0.2-gate'
FIRST_NEW_KEY = 10
P2MR, WPKH = bytes([0x52, 0x20]), bytes([0x00, 0x14])
RT617_BROKEN = ('lax_length_last', 'no_depth_cap', 'depth_cap_127', 'skip_leaf_opcode')
NEW_REQUIRED = {'rt617:lax_length_last': 'oversize_item', 'rt617:no_depth_cap': 'depth_129',
                'rt617:depth_cap_127': 'depth_128_valid', 'rt617:skip_leaf_opcode': 'leaf_opcode'}
THEFT = ('t325:skip_key_commit', 'r616:skip_key_commit', 't325:skip_merkle', 'r616:no_merkle')
CB_BYTES = {'depth_128_valid': 1 + 32 * 128, 'depth_129': 1 + 32 * 129, 'leaf_opcode': 1 + 32}
CLAUSES = [
    'Z1: the R6.18 141-row gate must rebuild to inputs ' + R618_PIN[:16],
    'Z2: 3 boundary rows (depth 128 accept, depth 129 reject, leaf ending 0xac reject) use seeded keys xi_10, xi_11 with deterministic signing',
    'Z3: all 23 known broken verifiers must each miss at least one of the 144 verdicts',
    'Z4: the v0.2 gate is frozen at this file; only a verifier that can steal coins reopens it, other shortcuts go to a v0.3 supplement']
FREEZE = {'gate_revisions': ['R6.14', 'R6.15', 'R6.16', 'R6.17', 'R6.18', 'R6.19'],
          'cap': 'Directive 9: at most six gate revisions',
          'reopen_only_if_a_new_verifier_skips': ['key_commit', 'merkle_root', 'sig_invalid'],
          'other_new_shortcuts': 'recorded in a v0.3 supplement file; the v0.2 inputs pin does not change'}


def fail(msg):
    print('FAIL R6.19: ' + str(msg))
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


def run_r618(r618):
    td = tempfile.mkdtemp(prefix='r619_')
    r618.OUT_IN = os.path.join(td, 'r618_in.json')
    r618.OUT_ANS = os.path.join(td, 'r618_ans.json')
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            rc = r618.main()
    except SystemExit as e:
        fail('R6.18 exited %r: %s' % (e.code, buf.getvalue()[-400:]))
    txt = buf.getvalue()
    if rc != 0 or 'PASS R6.18' not in txt:
        fail('R6.18 did not pass: ' + txt[-400:])
    if not os.path.exists(r618.OUT_IN):
        fail('R6.18 did not extend the gate, so no 141-row file was written')
    with open(r618.OUT_IN, 'rb') as f:
        in_blob = f.read()
    with open(r618.OUT_ANS, 'rb') as f:
        ans_blob = f.read()
    return in_blob, ans_blob


def boundary_rows(det, r):
    det.reset(MASTER)
    det.counter = FIRST_NEW_KEY
    pkK, skK = det.keypair()
    pkS, _ = det.keypair()
    if det.counter != FIRST_NEW_KEY + 2 or pkK == pkS:
        fail('seeded keys 10..11')
    C = r.key_commit(pkK)
    S = r.leaf_script(C)
    lK = r.leaf_hash(S)
    lS = r.leaf_hash(r.leaf_script(r.key_commit(pkS)))
    S_cs = bytes([0x20]) + C + bytes([0xac])
    if S_cs == S:
        fail('OP_CHECKSIGPQ byte equals 0xac')
    l_cs = r.leaf_hash(S_cs)

    def fx(label):
        return r.tagged('Sitoshi/R6.19/' + label, b'')

    def tree(leaf, depth):
        sibs = [lS] + [fx('pad/%d' % j) for j in range(1, depth)]
        h = leaf
        for s in sibs:
            h = r.branch(h, s)
        return bytes([r.CONTROL_BYTE]) + b''.join(sibs), P2MR + h

    spec = [('r619_depth_128_valid', 'depth_128_valid', S, lK, 128, True, None),
            ('r619_depth_129', 'depth_129', S, lK, 129, False, 'control_size'),
            ('r619_leaf_opcode_0xac', 'leaf_opcode', S_cs, l_cs, 1, False, 'leaf_script')]
    rows, sizes = [], {}
    for name, group, script, leaf, depth, want, err in spec:
        cb, spk = tree(leaf, depth)
        tx = {'version': 2, 'locktime': 1619,
              'vin': [{'txid': fx(group + '/p0'), 'vout': 0, 'sequence': 0xfffffffd},
                      {'txid': fx(group + '/p1'), 'vout': 1, 'sequence': 0xfffffffd}],
              'vout': [{'value': 640000, 'spk': WPKH + fx(group + '/o0')[:20]}]}
        spent = [{'value': 260000, 'spk': WPKH + fx(group + '/s0')[:20]}, {'value': 390000, 'spk': spk}]
        d = r.pq_digest(tx, spent, 1, 0x01, None, leaf, C)
        if d is None:
            fail('digest ' + group)
        sig = det.sign(skK, d)
        if len(sig) != r.SIG_LEN:
            fail('signature length %d' % len(sig))
        w = [sig + bytes([1]), pkK, script, cb]
        # r614.witness_bytes() already returns the serialized witness length (an int)
        sizes[group] = {'control_block_bytes': len(cb), 'witness_bytes': r.witness_bytes(w)}
        rows.append(r.make_row(name + ' ' + group, tx, spent, 1, w, want, err, {'group': group}))
    return rows, sizes


def evaluate(V, rows, amap, fields):
    out = {}
    for name, factory in V.items():
        fn = factory()
        misses, cannot, label, exc = [], 0, 0, 0
        for x in rows:
            a = amap[x['row_id']]
            try:
                got = tuple(fn({k: x[k] for k in fields}))
            except KeyError:
                cannot += 1
                continue
            except Exception:
                exc += 1
                got = (False, 'exception')
            if got[0] != a['expected']:
                misses.append(a['group'])
            elif got[1] != a['expected_error']:
                label += 1
        out[name] = {'verdict_misses': len(misses), 'caught_by_groups': sorted(set(misses)),
                     'cannot_run': cannot, 'label_only_diffs': label, 'exceptions': exc}
    return out


def main():
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        import oqs as real_oqs
    sys.modules['oqs'] = real_oqs
    r618 = importlib.import_module('sit_bip_0002_r618_unified_gate')
    in618, ans618 = run_r618(r618)
    sys.modules['oqs'] = real_oqs
    if sha(in618) != R618_PIN:
        fail('R6.18 pin not reproduced: ' + sha(in618))

    r617 = importlib.import_module('sit_bip_0002_r617_seeded_gate')
    r16 = importlib.import_module('sit_bip_0002_r616_gate_corpus')
    r15, r14 = r16.r15, r16.r
    fields = r15.INPUT_FIELDS
    rt = load_quiet('r616_rt_seeded_r619', r617.RT_SRC)

    det = rt.Det()
    det.install()
    try:
        sys.modules['oqs'] = rt.det_module(det)
        B1, sizes = boundary_rows(det, r14)
        B2, _ = boundary_rows(det, r14)
        liboqs_version = det.L.OQS_version().decode()
    finally:
        det.restore()
        sys.modules['oqs'] = real_oqs
    if json.dumps([{k: v[k] for k in fields} for v in B1], sort_keys=True) != json.dumps([{k: v[k] for k in fields} for v in B2], sort_keys=True):
        fail('seeded R6.19 rows not byte-identical across two builds')
    for g, n in CB_BYTES.items():
        if sizes.get(g, {}).get('control_block_bytes') != n:
            fail('control block for %s is %r bytes, want %d' % (g, sizes.get(g), n))

    ver = real_oqs.Signature('ML-DSA-44')
    T325 = load_quiet('t325_r619', r618.T325_SRC)
    RT = load_quiet('rt617_r619', RT617_SRC)

    t325_ref_new = {}
    for v in B1:
        want = (v['expected'], v['expected_error'])
        g16 = tuple(r16.verify16(v, ver))
        g14 = tuple(r14.verify_spend(v, ver)[:2])
        g17 = tuple(RT.v17(r16, v, ver))
        if g16 != want or g14 != want or g17 != want:
            fail('reference disagreement on %s: verify16 %r verify_spend %r v17 %r want %r' % (v['group'], g16, g14, g17, want))
        try:
            t325_ref_new[v['group']] = list(T325.verify(v, ver, 'reference', T325.new_ctx()))[:2]
        except Exception as e:
            t325_ref_new[v['group']] = ['exception', type(e).__name__]

    def mk(kind, mode):
        def factory():
            st, ctx = {}, T325.new_ctx()
            if kind == 'r616':
                return lambda v: r16.verify16(v, ver, mode)
            if kind == 'r615':
                return lambda v: r15.verify(v, ver, mode, st)
            if kind == 'rt617':
                return lambda v: RT.v17(r16, v, ver, mode)
            return lambda v: T325.verify(v, ver, mode or 'reference', ctx)
        return factory
    STRICT_REFS = {'r616:reference': mk('r616', None), 'rt617:reference': mk('rt617', None)}
    LEGACY_REFS = {'r615:reference': mk('r615', None), 't325:reference': mk('t325', None)}
    BROKEN = {}
    BROKEN.update({'r615:' + m: mk('r615', m) for m in r618.R615_BROKEN})
    BROKEN.update({'t325:' + m: mk('t325', m) for m in r618.T325_BROKEN})
    BROKEN.update({'r616:' + m: mk('r616', m) for m in r618.R616_BROKEN})
    BROKEN.update({'rt617:' + m: mk('rt617', m) for m in RT617_BROKEN})
    READERS = {}
    READERS.update({'r615:' + m: mk('r615', m) for m in r618.R615_READERS})
    READERS.update({'t325:' + m: mk('t325', m) for m in r618.T325_READERS})
    ALL = dict(STRICT_REFS, **LEGACY_REFS, **BROKEN, **READERS)
    if len(BROKEN) != 23:
        fail('expected 23 broken verifiers, have %d' % len(BROKEN))

    base_in = json.loads(in618)
    rows141 = base_in['inputs']
    amap = {a['row_id']: a for a in json.loads(ans618)['answers']}
    if len(rows141) != 141:
        fail('R6.18 gate has %d rows' % len(rows141))
    res141 = evaluate(ALL, rows141, amap, fields)
    for n in STRICT_REFS:
        if res141[n]['verdict_misses'] or res141[n]['cannot_run']:
            fail('%s on 141 rows: %r' % (n, res141[n]))
    for n in READERS:
        if res141[n]['verdict_misses']:
            fail('answer reader %s disagrees with the reference on the R6.18 base: %r' % (n, res141[n]))
    survivors141 = sorted(n for n in BROKEN if res141[n]['verdict_misses'] == 0 and res141[n]['cannot_run'] == 0)

    add = []
    for v in B1:
        inp = {k: v[k] for k in fields}
        rid = sha(json.dumps(inp, sort_keys=True).encode())
        if rid in amap:
            fail('duplicate row id ' + v['name'])
        amap[rid] = {'row_id': rid, 'expected': v['expected'], 'expected_error': v['expected_error'],
                     'group': v['group'], 'name': v['name']}
        add.append(dict(inp, row_id=rid))
    rows = sorted(rows141 + add, key=lambda x: x['row_id'])
    acc = sum(1 for x in rows if amap[x['row_id']]['expected'])
    if len(rows) != 144 or acc != 51:
        fail('final gate shape %d rows / %d accept' % (len(rows), acc))

    resF = evaluate(ALL, rows, amap, fields)
    for n in STRICT_REFS:
        if resF[n]['verdict_misses'] or resF[n]['cannot_run'] or resF[n]['exceptions']:
            fail('%s on final gate: %r' % (n, resF[n]))
    alive = sorted(n for n in BROKEN if resF[n]['verdict_misses'] == 0 and resF[n]['cannot_run'] == 0)
    if alive:
        fail('broken verifiers still match every verdict on the 144-row gate: %r' % alive)
    required = dict(r618.REQUIRED, **NEW_REQUIRED)
    groups = {}
    for x in rows:
        g = amap[x['row_id']]['group']
        groups[g] = groups.get(g, 0) + 1
    for s, g in required.items():
        if g not in groups:
            fail('required group %s missing' % g)
        if g not in resF[s]['caught_by_groups']:
            fail('%s not caught by %s (caught by %r)' % (s, g, resF[s]['caught_by_groups']))
    for s in THEFT:
        if resF[s]['verdict_misses'] == 0:
            fail('theft verifier %s survives' % s)

    ans_blob = json.dumps({'schema': 'sit-bip-0002-blind-answers/1', 'rule': 'SIT-BIP-0002 R6.19',
                           'answers': [amap[x['row_id']] for x in rows]}, sort_keys=True, indent=1).encode()
    in_blob = json.dumps({'schema': 'sit-bip-0002-blind-inputs/1', 'rule': 'SIT-BIP-0002 R6.19', 'consensus_change': False,
                          'frozen_for': 'v0.2',
                          'base_gate': {'rule': 'SIT-BIP-0002 R6.18', 'inputs_sha256': R618_PIN},
                          'encodings': base_in.get('encodings'), 'hash_type_clauses': base_in.get('hash_type_clauses'),
                          'gate_clauses': base_in.get('gate_clauses', []) + CLAUSES,
                          'canonical_key_commit_tag': base_in.get('canonical_key_commit_tag'),
                          'seed_rule': 'xi_i = SHA256(Sitoshi/R6.16/corpus-seed/ || v0.2-gate || u32le(i)); R6.18 rows use i = 7, 8, 9; R6.19 rows use i = 10, 11',
                          'freeze_rule': FREEZE,
                          'answers_sha256': sha(ans_blob),
                          'replay_protocol': ['read only this file; do not open the answers file until every verdict is written',
                                              'for each row parse signed_tx_hex canonically, take the witness of input_index, apply encodings.check_order',
                                              'emit (row_id, accept); credit requires %d/%d verdict matches against answers_sha256' % (len(rows), len(rows))],
                          'inputs': rows}, sort_keys=True, indent=1).encode()
    with open(OUT_IN, 'wb') as f:
        f.write(in_blob)
    with open(OUT_ANS, 'wb') as f:
        f.write(ans_blob)
    with open(OUT_IN, 'rb') as f:
        back = json.loads(f.read())
    if [x['row_id'] for x in back['inputs']] != [x['row_id'] for x in rows] or len(back['inputs']) != 144:
        fail('written inputs file does not round-trip to the 144-row gate')
    final_in_sha, final_ans_sha = sha(in_blob), sha(ans_blob)

    with open(os.path.abspath(__file__), 'rb') as f:
        src = sha(f.read())
    report = {'rule': 'SIT-BIP-0002 R6.19', 'consensus_change': False, 'liboqs': liboqs_version,
              'r618_pin_reproduced': True, 'r618_inputs_sha256': R618_PIN,
              'broken_verifiers': len(BROKEN), 'answer_readers': len(READERS),
              'survivors_of_141_row_gate': survivors141,
              'r619_rows_added': len(B1), 'r619_rows_byte_identical_two_builds': True,
              'r619_row_sizes': sizes, 't325_reference_on_new_rows': t325_ref_new,
              'final_rows': len(rows), 'final_accept': acc, 'final_reject': len(rows) - acc, 'final_groups': groups,
              'final_inputs_sha256': final_in_sha, 'final_answers_sha256': final_ans_sha,
              'on_141': {n: {'verdict_misses': res141[n]['verdict_misses'], 'cannot_run': res141[n]['cannot_run']} for n in ALL},
              'on_final': resF, 'required_catchers': required, 'theft_verifiers': list(THEFT),
              'freeze_rule': FREEZE, 'clauses': CLAUSES, 'source_sha256': src}
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS R6.19: R6.18 pin %s reproduced; %d/%d broken verifiers survived the 141-row gate (%s); frozen v0.2 gate %d rows (%d accept/%d reject) catches %d/%d, 2 strict references exact; inputs_sha256=%s answers_sha256=%s' % (
        R618_PIN[:16], len(survivors141), len(BROKEN), ','.join(survivors141) or 'none', len(rows), acc, len(rows) - acc,
        len(BROKEN), len(BROKEN), final_in_sha, final_ans_sha))
    return 0


if __name__ == '__main__':
    sys.exit(main())
