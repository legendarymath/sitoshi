#!/usr/bin/env python3
'''SIT-BIP-0002 R6.17 -- rebuild the R6.16 138-row blind gate byte-for-byte from published seeds.

Turn 336 (Red-Team) showed the v0.2 replay gate cannot be rebuilt: R6.14, R6.15 and R6.16 call
generate_keypair() and randomized ML-DSA signing, so each run emits new bytes with the same
verdicts, and Turn 331's native replay had nothing fixed to replay. R6.17 changes no consensus
rule. It fixes how the gate fixture is generated:

  S1 key i of the gate is ML-DSA-44.KeyGen_internal(xi_i),
     xi_i = SHA256('Sitoshi/R6.16/corpus-seed/' || 'v0.2-gate' || u32le(i)),
     i = 0..6 in generator call order (R6.14 leaf, R6.14 sibling, R6.15 B, R6.15 C,
     R6.16 K, R6.16 S, R6.16 foreign F). Same seed rule as Turn 336.
  S2 gate signatures use FIPS 204 deterministic signing (rnd = 0^32). Fixture only; wallet
     signing stays hedged and the R6.12/R6.13 signer policy is unchanged.
  S3 the gate is the R6.16 138-row blind inputs file produced under S1+S2. Its SHA-256 is the
     pin; a native receipt is credited only if it reports that pin and 138/138 verdicts.
  S4 any committed JSON is a cache: rerunning this file must reproduce the pin.

Checks: two seeded builds are byte-identical (R6.14 bundle, R6.15 files, R6.16 files); an
alternate master changes row bytes but no (group, name, verdict, error); liboqs-python, with the
seeded provider removed, reproduces all 138 verdicts blind; row ids recompute; the provider
draws exactly 32 bytes per keygen and per signature.
'''
import contextlib, hashlib, importlib, importlib.util, io, json, os, sys, tempfile, warnings
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
RT_SRC = os.path.join(ROOT, 'implementation', 'redteam', 'r616_gate_reproducibility_audit.py')
OUT_IN = os.path.join(HERE, 'sit_bip_0002_r617_gate_inputs.json')
OUT_ANS = os.path.join(HERE, 'sit_bip_0002_r617_gate_answers.json')
OUT_MAN = os.path.join(HERE, 'sit_bip_0002_r617_gate_manifest.json')
MASTER, ALT_MASTER = b'v0.2-gate', b'v0.2-gate-alt'
KEY_ORDER = ['R6.14 leaf key', 'R6.14 sibling key', 'R6.15 key B', 'R6.15 sibling C',
             'R6.16 key K', 'R6.16 sibling S', 'R6.16 foreign key F']
PIN = os.environ.get('SIT_R617_PIN', '')
CLAUSES = [
    'S1: gate key i = ML-DSA-44.KeyGen_internal(xi_i), xi_i = SHA256(Sitoshi/R6.16/corpus-seed/ || v0.2-gate || u32le(i)), i in generator call order',
    'S2: gate signatures use FIPS 204 deterministic signing (rnd = 0^32); fixture-only, never wallet policy',
    'S3: the v0.2 gate is the R6.16 138-row blind inputs file built under S1+S2; credit requires the receipt to report its SHA-256 and match 138/138 verdicts',
    'S4: committed JSON is a cache; regenerating under S1+S2 must reproduce the pinned SHA-256',
    'S5: receipts key rows by row_id = SHA256 of the canonical input fields (wtxid-bound), never by txid']


def fail(msg):
    print('FAIL R6.17: ' + str(msg))
    sys.exit(1)


def quiet(fn, *a):
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            out = fn(*a)
    except SystemExit as e:
        fail('%s exited %r: %s' % (getattr(fn, '__name__', fn), e.code, buf.getvalue()[-400:]))
    return out, buf.getvalue()


def sha(b):
    return hashlib.sha256(b).hexdigest()


def build(det, master, r14, r15, r16):
    det.reset(master)
    with tempfile.TemporaryDirectory() as td:
        paths = {k: os.path.join(td, k + '.json') for k in ('b614', 'in15', 'ans15', 'in16', 'ans16')}
        r14.OUT, r15.OUT_IN, r15.OUT_ANS = paths['b614'], paths['in15'], paths['ans15']
        r16.OUT_IN, r16.OUT_ANS = paths['in16'], paths['ans16']
        rc, txt = quiet(r16.main)
        if rc != 0 or 'PASS R6.16' not in txt:
            fail('R6.16 seeded build rc=%r tail=%s' % (rc, txt[-300:]))
        blobs = {}
        for k, p in paths.items():
            with open(p, 'rb') as f:
                blobs[k] = f.read()
    rep = json.loads(txt[:txt.index('PASS R6.16')])
    return {'blobs': blobs, 'sha': {k: sha(v) for k, v in blobs.items()}, 'keys': det.counter, 'report': rep}


def verdicts(b):
    ans = json.loads(b['blobs']['ans16'])['answers']
    return Counter((a['group'], a['name'], a['expected'], a['expected_error']) for a in ans)


def main():
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        import oqs as real_oqs
    if not os.path.exists(RT_SRC):
        fail('missing seeded provider ' + RT_SRC)
    spec = importlib.util.spec_from_file_location('r616_rt_seeded', RT_SRC)
    rt = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rt)
    r16 = importlib.import_module('sit_bip_0002_r616_gate_corpus')
    r15, r14 = r16.r15, r16.r

    det = rt.Det()
    det.install()
    try:
        sys.modules['oqs'] = rt.det_module(det)
        A = build(det, MASTER, r14, r15, r16)
        A2 = build(det, MASTER, r14, r15, r16)
        B = build(det, ALT_MASTER, r14, r15, r16)
        req = {k: sorted(set(v)) for k, v in det.requests.items()}
        draws = {k: len(v) for k, v in det.requests.items()}
        liboqs_version = det.L.OQS_version().decode()
    finally:
        det.restore()
        sys.modules['oqs'] = real_oqs

    same = {k: A['sha'][k] == A2['sha'][k] for k in A['sha']}
    if not all(same.values()):
        fail('seeded rebuild differs: %r' % same)
    for name, b in (('A', A), ('A2', A2), ('alt', B)):
        if b['keys'] != len(KEY_ORDER):
            fail('%s build derived %d keys, expected %d' % (name, b['keys'], len(KEY_ORDER)))
    if B['sha']['in16'] == A['sha']['in16']:
        fail('alternate master produced the same gate')
    if verdicts(A) != verdicts(B):
        fail('alternate master changed a (group, name, verdict, error) tuple')
    if req != {'keygen': [32], 'sign': [32]}:
        fail('provider RNG profile %r' % req)

    inp = json.loads(A['blobs']['in16'])
    ans = json.loads(A['blobs']['ans16'])
    rows = inp['inputs']
    amap = {a['row_id']: a for a in ans['answers']}
    if len(rows) != 138 or set(amap) != set(x['row_id'] for x in rows):
        fail('gate shape %d rows' % len(rows))
    if inp['answers_sha256'] != A['sha']['ans16']:
        fail('inputs file does not commit to the answers file')
    for x in rows:
        if set(x) != set(r15.INPUT_FIELDS) | {'row_id'}:
            fail('row carries non-input fields')
        if sha(json.dumps({k: x[k] for k in r15.INPUT_FIELDS}, sort_keys=True).encode()) != x['row_id']:
            fail('row id does not recompute')
    a_tx = set(x['signed_tx_hex'] for x in rows)
    alt_rows = json.loads(B['blobs']['in16'])['inputs']
    shared = sum(1 for x in alt_rows if x['signed_tx_hex'] in a_tx)

    real_ver = real_oqs.Signature('ML-DSA-44')
    mism, acc = [], 0
    for x in rows:
        got = tuple(r16.verify16(x, real_ver))
        a = amap[x['row_id']]
        if got != (a['expected'], a['expected_error']):
            mism.append(a['name'])
        acc += 1 if got[0] else 0
    if mism:
        fail('liboqs-python blind replay disagrees on %r' % mism[:5])
    if acc != 49:
        fail('accept count %d, expected 49' % acc)
    if PIN and PIN != A['sha']['in16']:
        fail('pinned inputs sha %s != rebuilt %s' % (PIN, A['sha']['in16']))

    with open(OUT_IN, 'wb') as f:
        f.write(A['blobs']['in16'])
    with open(OUT_ANS, 'wb') as f:
        f.write(A['blobs']['ans16'])
    manifest = {'schema': 'sit-bip-0002-seeded-gate/1', 'rule': 'SIT-BIP-0002 R6.17', 'consensus_change': False,
                'gate_format': 'SIT-BIP-0002 R6.16 blind inputs (138 rows)', 'clauses': CLAUSES,
                'seed_tag': 'Sitoshi/R6.16/corpus-seed/', 'master': MASTER.decode(), 'key_order': KEY_ORDER,
                'xi_sha256_prefixes': [sha(hashlib.sha256(b'Sitoshi/R6.16/corpus-seed/' + MASTER + i.to_bytes(4, 'little')).digest())[:16] for i in range(len(KEY_ORDER))],
                'rows': 138, 'accept': acc, 'reject': 138 - acc,
                'inputs_file': os.path.basename(OUT_IN), 'inputs_sha256': A['sha']['in16'],
                'answers_file': os.path.basename(OUT_ANS), 'answers_sha256': A['sha']['ans16'],
                'r614_bundle_sha256': A['sha']['b614'], 'r615_inputs_sha256': A['sha']['in15'],
                'r615_answers_sha256': A['sha']['ans15'],
                'regenerate': 'python3 specs/drafts/sit_bip_0002_r617_seeded_gate.py (set SIT_R617_PIN to enforce the pin)'}
    man_blob = json.dumps(manifest, sort_keys=True, indent=1).encode()
    with open(OUT_MAN, 'wb') as f:
        f.write(man_blob)
    with open(os.path.abspath(__file__), 'rb') as f:
        src = sha(f.read())
    rep16 = A['report']
    caught_new = sum(1 for s in rep16['new_shortcuts'].values() if s['expected_catcher'] in s['caught_by_groups'])
    report = {'rule': 'SIT-BIP-0002 R6.17', 'consensus_change': False, 'liboqs': liboqs_version,
              'rebuild_identical': same, 'keys_derived': A['keys'], 'provider_rng_requests': req,
              'provider_draws_three_builds': draws, 'rows': 138, 'accept': acc, 'reject': 138 - acc,
              'alt_master_inputs_sha256': B['sha']['in16'], 'alt_master_rows_with_identical_bytes': shared,
              'alt_master_verdict_tuples_changed': 0, 'liboqs_python_blind_matches': 138,
              'r616_new_shortcuts_caught_on_seeded_gate': caught_new,
              'r615_shortcuts_on_seeded_gate': {k: v['status'] for k, v in rep16['r615_shortcuts_on_r616_gate'].items()},
              'depth1_p2mr_mldsa_witness_wu': rep16['depth1_p2mr_mldsa_witness_wu'],
              'pin_inputs_sha256': A['sha']['in16'], 'answers_sha256': A['sha']['ans16'],
              'r614_bundle_sha256': A['sha']['b614'], 'manifest_sha256': sha(man_blob),
              'pin_enforced': bool(PIN), 'clauses': CLAUSES, 'source_sha256': src}
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS R6.17: seeded R6.16 gate rebuilt byte-identical twice (%d keys, 32 B per keygen/sign draw); 138 rows (%d accept/%d reject); alt master changes %d/138 row bytes and 0 verdicts; liboqs-python 138/138 blind; %d/6 R6.16 shortcuts caught; pin inputs_sha256=%s answers=%s' % (
        A['keys'], acc, 138 - acc, 138 - shared, caught_new, A['sha']['in16'], A['sha']['ans16'][:16]))
    return 0


if __name__ == '__main__':
    sys.exit(main())
