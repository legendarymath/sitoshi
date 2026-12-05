#!/usr/bin/env python3
'''Red-Team Turn 337: boundary audit of the SIT-BIP-0002 R6.16 138-row blind gate.

R6.16 (Turn 335) merges 115 R6.15 rows, 12 R6.14 carrier controls and 11 new rows. Every
row uses a depth-1 path (or a malformed 31-byte one), every leaf ends in OP_CHECKSIGPQ, and
the only oversized signature item is R6.15's sig||0x01||0x00. Four broken verifiers are
therefore invisible to the gate:
  lax_length_last   accepts items over 2,421 bytes, hash type from the LAST byte (Turn 325's
                    lax_length; R6.16 only tested R6.15's variant that reads byte 2,420)
  no_depth_cap      drops the m <= 128 control-path limit
  depth_cap_127     off by one: rejects a valid 128-deep path
  skip_leaf_opcode  checks 0x20 || C but not the final OP_CHECKSIGPQ byte
None of these steals coins; each one splits from honest nodes on a single spend.
Fix tested: 4 boundary rows (sig||0x00||0x01, depth-128 valid, depth-129, leaf ending 0xac).
Also: R6.16 calls generate_keypair() and randomized signing, so its inputs_sha256 changes
every run. Turn 336's seed rule (xi_i from Sitoshi/R6.16/corpus-seed/ || v0.2-gate) is
applied to the unmodified R6.16 generator to pin one hash. Consensus is unchanged.
'''
import contextlib, hashlib, importlib.util, io, json, sys, tempfile, warnings
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
R616_SRC = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r616_gate_corpus.py'
SEED_SRC = ROOT / 'implementation' / 'redteam' / 'r616_gate_reproducibility_audit.py'
DRAFT_MODS = ('sit_bip_0002_r615_blind_replay', 'sit_bip_0002_r614_spend_bundle', 'sit_bip_0002_r611_cell_vectors')
MASTER = b'v0.2-gate'
SHORTCUTS = {'lax_length_last': 'length_2422_last_ht', 'no_depth_cap': 'depth_129',
             'depth_cap_127': 'depth_128_valid', 'skip_leaf_opcode': 'leaf_opcode'}
SPLIT = {'lax_length_last': 'accepts a 2,422-byte item that honest nodes reject',
         'no_depth_cap': 'accepts a 129-deep path that honest nodes reject',
         'depth_cap_127': 'rejects a 128-deep spend that honest nodes accept',
         'skip_leaf_opcode': 'accepts a PQ spend of a leaf ending OP_CHECKSIG (0xac)'}
_count = [0]


def fail(msg):
    print('FAIL r617 gate boundary audit: ' + str(msg))
    sys.exit(1)


def quiet(fn, *a):
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            out = fn(*a)
    except SystemExit as e:
        fail('%s exited %r: %s' % (getattr(fn, '__name__', fn), e.code, buf.getvalue()[-400:]))
    return out, buf.getvalue()


def load(name, path):
    if not path.exists():
        fail('missing ' + str(path))
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    quiet(spec.loader.exec_module, mod)
    return mod


def build_r616(provider):
    '''Run the unmodified R6.16 generator with every output redirected to a temp dir.'''
    for k in DRAFT_MODS:
        sys.modules.pop(k, None)
    sys.modules['oqs'] = provider
    _count[0] += 1
    m = load('r616_gate_run%d' % _count[0], R616_SRC)
    with tempfile.TemporaryDirectory() as td:
        t = Path(td)
        m.r.OUT = str(t / 'r614.json')
        m.r15.OUT_IN, m.r15.OUT_ANS = str(t / 'r615_in.json'), str(t / 'r615_ans.json')
        m.OUT_IN, m.OUT_ANS = str(t / 'r616_in.json'), str(t / 'r616_ans.json')
        rc, txt = quiet(m.main)
        if rc != 0 or 'PASS R6.16' not in txt:
            fail('R6.16 run %d rc=%r tail=%s' % (_count[0], rc, txt[-300:]))
        rep = json.loads(txt[:txt.rindex('PASS R6.16')])
        in_blob, ans_blob = Path(m.OUT_IN).read_bytes(), Path(m.OUT_ANS).read_bytes()
    if hashlib.sha256(in_blob).hexdigest() != rep['inputs_sha256']:
        fail('inputs file hash differs from the R6.16 report')
    ans = {a['row_id']: a for a in json.loads(ans_blob)['answers']}
    rows = []
    for x in json.loads(in_blob)['inputs']:
        a = ans[x['row_id']]
        rows.append(dict(x, expected=a['expected'], expected_error=a['expected_error'], group=a['group']))
    if len(rows) != 138 or sum(1 for v in rows if v['expected']) != 49:
        fail('R6.16 shape: %d rows' % len(rows))
    return m, rep, rows


def ext_rows(m, provider):
    '''Four boundary rows on a fresh key: each isolates one unchecked clause.'''
    r = m.r
    sK, sS = provider.Signature('ML-DSA-44'), provider.Signature('ML-DSA-44')
    pkK, pkS = sK.generate_keypair(), sS.generate_keypair()
    C = r.key_commit(pkK)
    S = r.leaf_script(C)
    lh = r.leaf_hash(S)
    sib = r.leaf_hash(r.leaf_script(r.key_commit(pkS)))
    S_cs = bytes([0x20]) + C + bytes([0xac])
    l_cs = r.leaf_hash(S_cs)

    def fx(label):
        return r.tagged('Sitoshi/R6.17-redteam/' + label, b'')

    def tree(leaf, depth):
        sibs = [sib] + [fx('pad/%d' % j) for j in range(1, depth)]
        h = leaf
        for s in sibs:
            h = r.branch(h, s)
        return bytes([r.CONTROL_BYTE]) + b''.join(sibs), bytes([0x52, 0x20]) + h

    specs = [('length_2422_last_ht', S, lh, 1, lambda s: s + bytes([0, 1]), False, 'sig_length'),
             ('depth_128_valid', S, lh, 128, lambda s: s + bytes([1]), True, None),
             ('depth_129', S, lh, 129, lambda s: s + bytes([1]), False, 'control_size'),
             ('leaf_opcode', S_cs, l_cs, 1, lambda s: s + bytes([1]), False, 'leaf_script')]
    rows, wit = [], {}
    for group, script, leaf, depth, item_fn, want, err in specs:
        cb, spk = tree(leaf, depth)
        tx = {'version': 2, 'locktime': 1617,
              'vin': [{'txid': fx(group + '/p0'), 'vout': 0, 'sequence': 0xfffffffd},
                      {'txid': fx(group + '/p1'), 'vout': 2, 'sequence': 0xfffffffd}],
              'vout': [{'value': 500000, 'spk': bytes([0x52, 0x20]) + fx(group + '/o0')},
                       {'value': 249000, 'spk': bytes([0x00, 0x14]) + fx(group + '/o1')[:20]}]}
        spent = [{'value': 50000, 'spk': bytes([0x00, 0x14]) + fx(group + '/s0')[:20]},
                 {'value': 700000, 'spk': spk}]
        d = r.pq_digest(tx, spent, 1, 0x01, None, leaf, C)
        sig = sK.sign(d)
        if len(sig) != r.SIG_LEN:
            fail('signature length %d' % len(sig))
        w = [item_fn(sig), pkK, script, cb]
        wit[group] = r.witness_bytes(w)
        rows.append(r.make_row('r617 ' + group, tx, spent, 1, w, want, err, {'group': group}))
    return rows, wit


def v17(m, v, ver, mode=None):
    '''R6.16 verify16 logic, plus the four boundary shortcuts.'''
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
    if len(spk) != 34 or spk[:2] != bytes([0x52, 0x20]):
        return False, 'not_p2mr'
    st = list(stacks[idx])
    annex = None
    if len(st) >= 2 and st[-1][:1] == bytes([0x50]):
        annex = st.pop()
    if len(st) != 4:
        return False, 'witness_arity'
    item, pk, script, cb = st
    cap = 127 if mode == 'depth_cap_127' else 128
    if len(cb) < 1 or (len(cb) - 1) % 32 or (mode != 'no_depth_cap' and (len(cb) - 1) // 32 > cap):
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
    if len(script) != 34 or script[0] != 0x20 or (script[33] != r.OP_CHECKSIGPQ and mode != 'skip_leaf_opcode'):
        return False, 'leaf_script'
    if len(pk) != r.PK_LEN:
        return False, 'pk_length'
    commit = script[1:33]
    if r.tagged(r.KEY_TAG, bytes([r.ALG_ID]) + pk) != commit:
        return False, 'key_commit'
    n = len(item)
    if n == r.SIG_LEN:
        ht, sig = 0, item
    elif n == r.SIG_LEN + 1 or (mode == 'lax_length_last' and n > r.SIG_LEN + 1):
        ht, sig = item[-1], item[:r.SIG_LEN]
        if ht == 0:
            return False, 'explicit_default_hash_type'
    else:
        return False, 'sig_length'
    if ht not in r.HASH_TYPES:
        return False, 'hash_type'
    d = r.pq_digest(tx, spent, idx, ht, annex, r.leaf_hash(script), commit)
    if d is None:
        return False, 'single_no_output'
    try:
        ok = bool(ver.verify(d, sig, pk))
    except Exception:
        ok = False
    return ok, (None if ok else 'sig_invalid')


def vprof(rows):
    return sorted((v['group'], v['expected'], str(v['expected_error'])) for v in rows)


def canon(fields, rows):
    items = []
    for v in rows:
        inp = {k: v[k] for k in fields}
        rid = hashlib.sha256(json.dumps(inp, sort_keys=True).encode()).hexdigest()
        items.append({'row_id': rid, 'inputs': inp, 'expected': v['expected'],
                      'expected_error': v['expected_error'], 'group': v['group']})
    items.sort(key=lambda z: z['row_id'])
    blob = json.dumps(items, sort_keys=True, separators=(',', ':')).encode()
    return hashlib.sha256(blob).hexdigest(), len(set(z['row_id'] for z in items)), len(blob)


def main():
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        import oqs as real_oqs
    sys.modules['oqs'] = real_oqs
    seed = load('r616_seed_tools', SEED_SRC)

    # Phase A: the unmodified R6.16 generator is not reproducible
    _, repS1, rowsS1 = build_r616(real_oqs)
    _, repS2, rowsS2 = build_r616(real_oqs)
    if repS1['inputs_sha256'] == repS2['inputs_sha256']:
        fail('stock R6.16 reproduced its inputs hash; reproducibility finding does not hold')
    if vprof(rowsS1) != vprof(rowsS2):
        fail('stock R6.16 verdict profile changed between runs')
    shared_ids = len(set(v['row_id'] for v in rowsS1) & set(v['row_id'] for v in rowsS2))

    # Phase B: same generator under Turn 336's seed rule
    det = seed.Det()
    det.install()
    try:
        fake = seed.det_module(det)
        det.reset(MASTER)
        mA, repA, rowsA = build_r616(fake)
        extA, wit = ext_rows(mA, fake)
        keys = det.counter
        det.reset(MASTER)
        mB, repB, rowsB = build_r616(fake)
        extB, _ = ext_rows(mB, fake)
        req = {k: sorted(set(x)) for k, x in det.requests.items()}
    finally:
        det.restore()
        sys.modules['oqs'] = real_oqs
    if repA['inputs_sha256'] != repB['inputs_sha256'] or repA['answers_sha256'] != repB['answers_sha256']:
        fail('seeded R6.16 not reproducible: %s vs %s' % (repA['inputs_sha256'], repB['inputs_sha256']))
    if vprof(rowsA) != vprof(rowsS1):
        fail('seeded R6.16 verdict profile differs from the stock generator')
    if req != {'keygen': [32], 'sign': [32]}:
        fail('provider RNG profile %r' % req)
    fields = mA.r15.INPUT_FIELDS
    pin142, uniq142, bytes142 = canon(fields, rowsA + extA)
    pin142b, _, _ = canon(fields, rowsB + extB)
    if pin142 != pin142b or uniq142 != 142:
        fail('142-row corpus not reproducible or has duplicates (%d unique)' % uniq142)

    # Phase C: reference cross-checks and shortcut survival (liboqs-python verifier)
    ver = real_oqs.Signature('ML-DSA-44')
    full = rowsA + extA
    want = [(v['expected'], v['expected_error']) for v in full]
    for v, w in zip(full, want):
        if v17(mA, v, ver) != w:
            fail('reference v17 misjudges %s: %r' % (v['group'], v17(mA, v, ver)))
        if tuple(mA.verify16(v, ver)) != w or tuple(mA.r.verify_spend(v, ver)[:2]) != w:
            fail('R6.16 verify16 / R6.14 verify_spend disagree on ' + v['group'])
    if want[138:] != [(False, 'sig_length'), (True, None), (False, 'control_size'), (False, 'leaf_script')]:
        fail('boundary row verdicts %r' % want[138:])
    sc, survivors, survivors_stock = {}, [], []
    for s, target in SHORTCUTS.items():
        got = [v17(mA, v, ver, s) for v in full]
        miss138 = [full[i]['group'] for i in range(138) if got[i][0] != want[i][0]]
        miss_ext = [full[i]['group'] for i in range(138, len(full)) if got[i][0] != want[i][0]]
        if target not in miss_ext:
            fail('%s not caught by %s (caught by %r)' % (s, target, miss_ext))
        stock_miss = [v['group'] for v in rowsS1 if v17(mA, v, ver, s)[0] != v['expected']]
        if not miss138:
            survivors.append(s)
        if not stock_miss:
            survivors_stock.append(s)
        sc[s] = {'r616_138_verdict_misses': len(miss138), 'r616_groups_catching': sorted(set(miss138)),
                 'stock_run_verdict_misses': len(stock_miss), 'caught_by_boundary_rows': miss_ext,
                 'split': SPLIT[s]}

    out = {
        'scope': 'SIT-BIP-0002 R6.16 blind-gate boundary coverage and reproducibility; consensus unchanged',
        'stock_r616': {'inputs_sha256_run1': repS1['inputs_sha256'], 'inputs_sha256_run2': repS2['inputs_sha256'],
                       'row_ids_shared': shared_ids, 'verdict_profile_equal': True},
        'seeded_r616': {'seed_rule': 'xi_i = SHA256(Sitoshi/R6.16/corpus-seed/ || v0.2-gate || u32le(i)); FIPS 204 deterministic signing (rnd = 0^32); fixture-only',
                        'inputs_sha256': repA['inputs_sha256'], 'answers_sha256': repA['answers_sha256'],
                        'rebuild_identical': True, 'keys_derived_incl_boundary': keys, 'provider_rng_requests': req},
        'boundary_corpus': {'rows': len(full), 'accept': sum(1 for w in want if w[0]),
                            'canonical_sha256': pin142, 'canonical_bytes': bytes142,
                            'boundary_witness_bytes': wit},
        'shortcuts': sc,
        'survive_all_138_seeded': survivors,
        'survive_all_138_stock': survivors_stock,
        'reference_agreement': 'v17 = R6.16 verify16 = R6.14 verify_spend on %d/%d rows (liboqs-python)' % (len(full), len(full)),
        'required_gate_rules': [
            'add a 2,422-byte item sig||0x00||0x01 (expect sig_length) so last-byte hash-type parsers fail',
            'add a valid 128-deep path (expect ACCEPT) and a 129-deep path (expect control_size)',
            'add a leaf 0x20||C||0xac with a valid PQ signature (expect leaf_script)',
            'pin the gate by the seeded hash; credit only a native receipt that reports it'],
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS r617 gate boundary: stock R6.16 inputs hash differs across 2 runs; seeded R6.16 rebuilds identical inputs_sha256=%s; %d/4 boundary shortcuts match all 138 R6.16 verdicts (%s); 142-row corpus catches 4/4; reference 142/142 = verify16 = verify_spend; pin142=%s' % (
        repA['inputs_sha256'], len(survivors), ','.join(survivors) or 'none', pin142))
    return 0


if __name__ == '__main__':
    sys.exit(main())
