#!/usr/bin/env python3
'''Red-Team Turn 332: the SIT-BIP-0002 v0.2 replay gate cannot be reproduced from source.

Turn 331 (Benchmarker) failed because specs/drafts/sit_bip_0002_r614_spend_bundle.json
(prefix e086033180f9e9b5) was never committed. Rerunning the generator cannot recover it:
R6.14, R6.15, Turn 325 and Turn 330 all call oqs.Signature('ML-DSA-44').generate_keypair()
(new random keys) and randomized ML-DSA signing. Each run gives a new corpus with the same
verdicts, so no receipt can be bound to bytes.

Phase A  stock signer: run R6.14 twice and expect different bundle hashes, the same 77 txids,
         77 different wtxids, and no match with the published prefix.
Phase B  seeded signer (ctypes liboqs + randombytes hook): key i = ML-DSA.KeyGen_internal(xi_i),
         xi_i = SHA256('Sitoshi/R6.16/corpus-seed/' || master || u32le(i)); signing is FIPS 204
         deterministic (rnd = 0^32). Build Turn 330's 134-row blind corpus twice (expect
         byte-identical) and once with another master (expect a different hash, same verdicts).
         liboqs-python must reproduce all 134 verdicts.
Phase C  rerun Turn 330's audit on the seeded corpus and expect 12/12 broken verifiers caught.
Consensus is unchanged; this pins test-vector generation only.
'''
import contextlib, ctypes as c, ctypes.util, hashlib, importlib.util, io, json, os, sys, tempfile, types, warnings
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
R614_SRC = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r614_spend_bundle.py'
RT330_SRC = ROOT / 'implementation' / 'redteam' / 'r615_blind_gate_coverage_audit.py'
BUNDLE_JSON = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r614_spend_bundle.json'
BLIND_JSON = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r615_blind_inputs.json'
PUBLISHED_PREFIX = 'e086033180f9e9b5'
SEED_TAG = b'Sitoshi/R6.16/corpus-seed/'
MASTER = b'v0.2-gate'
ALT_MASTER = b'v0.2-gate-alt'
PK_LEN, SK_LEN, SIG_LEN = 1312, 2560, 2420
RNG = c.CFUNCTYPE(None, c.c_void_p, c.c_size_t)


def fail(msg):
    print('FAIL r616 gate reproducibility: ' + str(msg))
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


def run_r614(mod):
    with tempfile.TemporaryDirectory() as td:
        mod.OUT = os.path.join(td, 'b.json')
        rc, _ = quiet(mod.main)
        if rc != 0:
            fail('R6.14 returned %r' % rc)
        with open(mod.OUT, 'rb') as f:
            blob = f.read()
    return json.loads(blob), hashlib.sha256(blob).hexdigest()


class Det:
    '''Seeded ML-DSA-44 via native liboqs: keygen consumes exactly xi_i, signing gets rnd = 0^32.'''

    def __init__(self):
        L = c.CDLL(ctypes.util.find_library('oqs') or 'liboqs.so')
        for name, res, args in (
                ('OQS_init', None, []),
                ('OQS_version', c.c_char_p, []),
                ('OQS_SIG_new', c.c_void_p, [c.c_char_p]),
                ('OQS_SIG_keypair', c.c_int, [c.c_void_p, c.c_void_p, c.c_void_p]),
                ('OQS_SIG_sign', c.c_int, [c.c_void_p, c.c_void_p, c.POINTER(c.c_size_t), c.c_void_p, c.c_size_t, c.c_void_p]),
                ('OQS_SIG_verify', c.c_int, [c.c_void_p, c.c_void_p, c.c_size_t, c.c_void_p, c.c_size_t, c.c_void_p]),
                ('OQS_randombytes_custom_algorithm', None, [RNG]),
                ('OQS_randombytes_switch_algorithm', c.c_int, [c.c_char_p])):
            fn = getattr(L, name)
            fn.restype, fn.argtypes = res, args
        L.OQS_init()
        self.L = L
        self.sig = L.OQS_SIG_new(b'ML-DSA-44')
        if not self.sig:
            fail('liboqs has no ML-DSA-44')
        self.mode, self.tape, self.pos = None, b'', 0
        self.requests = {'keygen': [], 'sign': []}
        self.cb = RNG(self._supply)
        self.master, self.counter = MASTER, 0

    def _supply(self, dst, n):
        if self.mode == 'sign':
            data = bytes(n)
        elif self.mode == 'keygen':
            if n > len(self.tape) - self.pos:
                os.write(2, b'keygen asked for more than the 32-byte xi\n')
                os._exit(3)
            data = self.tape[self.pos:self.pos + n]
            self.pos += n
        else:
            os.write(2, b'unexpected RNG draw outside keygen/sign\n')
            os._exit(4)
        self.requests[self.mode].append(n)
        if n:
            c.memmove(dst, data, n)

    def install(self):
        self.L.OQS_randombytes_custom_algorithm(self.cb)

    def restore(self):
        if self.L.OQS_randombytes_switch_algorithm(b'system') != 0:
            os.write(2, b'could not restore system randombytes\n')
            os._exit(5)

    def reset(self, master):
        self.master, self.counter = master, 0

    def xi(self, i):
        return hashlib.sha256(SEED_TAG + self.master + i.to_bytes(4, 'little')).digest()

    def keypair(self):
        self.tape, self.pos, self.mode = self.xi(self.counter), 0, 'keygen'
        self.counter += 1
        pk, sk = c.create_string_buffer(PK_LEN), c.create_string_buffer(SK_LEN)
        try:
            st = self.L.OQS_SIG_keypair(self.sig, pk, sk)
        finally:
            self.mode = None
        if st != 0 or self.pos != 32:
            fail('seeded keygen status %d consumed %d of 32 xi bytes' % (st, self.pos))
        return pk.raw, sk.raw

    def sign(self, sk, msg):
        out, n = c.create_string_buffer(SIG_LEN), c.c_size_t()
        self.mode = 'sign'
        try:
            st = self.L.OQS_SIG_sign(self.sig, out, c.byref(n), msg, len(msg), sk)
        finally:
            self.mode = None
        if st != 0 or n.value != SIG_LEN:
            fail('seeded sign status %d len %d' % (st, n.value))
        return out.raw

    def verify(self, msg, sig, pk):
        if len(pk) != PK_LEN or not sig or not msg:
            return False
        return self.L.OQS_SIG_verify(self.sig, msg, len(msg), sig, len(sig), pk) == 0


def det_module(det):
    m = types.ModuleType('oqs')

    class Signature:
        def __init__(self, name, secret_key=None):
            if name != 'ML-DSA-44':
                fail('seeded module only provides ML-DSA-44, asked ' + name)
            self._sk = None

        def generate_keypair(self):
            pk, self._sk = det.keypair()
            return pk

        def sign(self, msg):
            if self._sk is None:
                fail('sign before keygen')
            return det.sign(self._sk, bytes(msg))

        def verify(self, msg, sig, pk):
            return det.verify(bytes(msg), bytes(sig), bytes(pk))

    m.Signature = Signature
    m.__version__ = 'sitoshi-seeded-ctypes'
    return m


def build_corpus(rt, det, oqs_det, master):
    det.reset(master)
    ver = oqs_det.Signature('ML-DSA-44')
    b = rt.r614_bundle()
    orig, ctrl = b['vectors'], b['carrier_controls']
    (adv, _wu), _ = quiet(rt.R615.adversarial, oqs_det)
    t325_rows, _ = rt.T325.build_adversarial(ver)
    pick = [v for v in t325_rows if v['group'] in rt.ADD_GROUPS]
    theft = rt.theft_rows(ver)
    rows = orig + adv + ctrl + pick + theft
    tags = (['r614:original'] * len(orig) + ['r615:' + v['group'] for v in adv]
            + ['r614:control:' + x['name'] for x in ctrl] + ['t325:' + v['group'] for v in pick]
            + ['t326:' + v['group'] for v in theft])
    if len(rows) != 134:
        fail('seeded corpus has %d rows, expected 134' % len(rows))
    canon = [{'tag': t, 'inputs': rt.view(v), 'expected': v['expected'], 'expected_error': v['expected_error']}
             for t, v in zip(tags, rows)]
    blob = json.dumps(canon, sort_keys=True, separators=(',', ':')).encode()
    verdicts = [(v['expected'], v['expected_error']) for v in rows]
    return {'rows': rows, 'tags': tags, 'sha': hashlib.sha256(blob).hexdigest(), 'bytes': len(blob),
            'keys': det.counter, 'verdicts': verdicts}


def main():
    with warnings.catch_warnings():
        warnings.simplefilter('ignore')
        import oqs as real_oqs
    sys.modules['oqs'] = real_oqs

    # Phase A: the stock generator is not reproducible
    real614 = load('r614_stock', R614_SRC)
    b1, h1 = run_r614(real614)
    b2, h2 = run_r614(real614)
    v1, v2 = b1['vectors'], b2['vectors']
    if len(v1) != 77 or len(v2) != 77:
        fail('R6.14 shape')
    same_txid = sum(1 for x, y in zip(v1, v2) if x['txid'] == y['txid'])
    diff_wtxid = sum(1 for x, y in zip(v1, v2) if x['wtxid'] != y['wtxid'])
    same_verdict = sum(1 for x, y in zip(v1, v2) if (x['expected'], x['expected_error']) == (y['expected'], y['expected_error']))
    if h1 == h2:
        fail('stock R6.14 produced identical bundles; finding does not hold')
    if h1.startswith(PUBLISHED_PREFIX) or h2.startswith(PUBLISHED_PREFIX):
        fail('stock rerun reproduced the published bundle prefix')
    if same_txid != 77 or diff_wtxid != 77 or same_verdict != 77:
        fail('stock rerun txid/wtxid/verdict pattern %d/%d/%d' % (same_txid, diff_wtxid, same_verdict))
    rs = real_oqs.Signature('ML-DSA-44')
    rs.generate_keypair()
    m0 = hashlib.sha256(b'r616 randomized control').digest()
    randomized_differs = rs.sign(m0) != rs.sign(m0)
    if not randomized_differs:
        fail('stock signer gave equal signatures on repeat; randomized control failed')

    # Phase B: seeded corpus
    det = Det()
    det.install()
    try:
        oqs_det = det_module(det)
        sys.modules['oqs'] = oqs_det
        rt = load('rt330_seeded', RT330_SRC)
        A1 = build_corpus(rt, det, oqs_det, MASTER)
        A2 = build_corpus(rt, det, oqs_det, MASTER)
        B = build_corpus(rt, det, oqs_det, ALT_MASTER)
        if A1['sha'] != A2['sha']:
            fail('seeded corpus not reproducible: %s vs %s' % (A1['sha'], A2['sha']))
        if B['sha'] == A1['sha']:
            fail('alternate master produced the same corpus')
        if B['verdicts'] != A1['verdicts']:
            fail('alternate master changed verdicts')
        rowdiff_alt = sum(1 for x, y in zip(A1['rows'], B['rows']) if x['signed_tx_hex'] != y['signed_tx_hex'])

        real_ver = real_oqs.Signature('ML-DSA-44')
        ctx = rt.T325.new_ctx()
        cross = [tuple(rt.T325.verify(rt.view(v), real_ver, 'reference', ctx)) for v in A1['rows']]
        mism = [A1['tags'][i] for i, g in enumerate(cross) if g != A1['verdicts'][i]]
        if mism:
            fail('liboqs-python disagrees on seeded rows %r' % mism)
        accepts = sum(1 for g in cross if g[0])
        acc_614 = [v for v in A1['rows'] if v['expected']]
        for v in acc_614:
            if tuple(rt.R615.r.verify_spend(v, real_ver)[:2]) != (True, None):
                fail('R6.14 verify_spend with liboqs-python rejects a seeded accept row ' + v['name'])

        pk, sk = det.keypair()
        md = hashlib.sha256(b'r616 deterministic control').digest()
        deterministic_repeat = det.sign(sk, md) == det.sign(sk, md)
        if not deterministic_repeat:
            fail('seeded signer is not deterministic')

        # Phase C: Turn 330 audit on the seeded corpus
        det.reset(MASTER)
        rc, txt = quiet(rt.main)
        last = [ln for ln in txt.strip().splitlines() if ln.startswith('PASS')]
        if rc != 0 or not last or 'catches 12/12' not in last[-1]:
            fail('Turn 330 audit on seeded corpus: rc=%r tail=%s' % (rc, txt[-300:]))
        req = {k: sorted(set(v)) for k, v in det.requests.items()}
        if req != {'keygen': [32], 'sign': [32]}:
            fail('provider RNG profile %r' % req)
        liboqs_version = det.L.OQS_version().decode()
    finally:
        det.restore()
        sys.modules['oqs'] = real_oqs

    out = {
        'scope': 'SIT-BIP-0002 v0.2 replay-gate reproducibility; consensus unchanged',
        'published_bundle_json_present': BUNDLE_JSON.exists(),
        'published_r615_blind_inputs_present': BLIND_JSON.exists(),
        'stock_generator': {'bundle_sha256_run1': h1, 'bundle_sha256_run2': h2,
                            'matches_published_prefix': False, 'txids_equal': same_txid,
                            'wtxids_differ': diff_wtxid, 'verdicts_equal': same_verdict,
                            'randomized_sign_repeat_differs': randomized_differs},
        'seeded_corpus': {'rows': 134, 'accept': accepts, 'reject': 134 - accepts,
                          'keys_derived': A1['keys'], 'canonical_bytes': A1['bytes'],
                          'corpus_sha256_master_v0.2-gate': A1['sha'],
                          'rebuild_identical': A1['sha'] == A2['sha'],
                          'alt_master_sha256': B['sha'], 'alt_master_rows_with_different_tx': rowdiff_alt,
                          'alt_master_verdicts_identical': True,
                          'liboqs_python_cross_verdicts': '134/134',
                          'r614_verify_spend_accepts_cross_checked': len(acc_614),
                          'deterministic_sign_repeat_equal': deterministic_repeat},
        'seed_rule': 'xi_i = SHA256("Sitoshi/R6.16/corpus-seed/" || "v0.2-gate" || u32le(i)), i = keygen call order; key_i = ML-DSA-44.KeyGen_internal(xi_i); signatures FIPS 204 deterministic (rnd = 0^32)',
        'provider_rng_requests': req,
        'turn330_audit_on_seeded_corpus': last[-1],
        'liboqs': liboqs_version,
        'required_gate_rules': [
            'gate keys are derived from published seeds, not generate_keypair(); signatures use FIPS 204 deterministic signing (fixture-only, never wallet policy)',
            'the spec pins the SHA-256 of the canonical 134-row corpus; a native receipt is credited only if it reports that hash',
            'the generator plus seed is the source of truth; any JSON bundle is a cache that must hash to the pin',
            'receipts key rows by wtxid or full bytes, never txid alone (77/77 txids survive a full re-sign)'],
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS r616 gate reproducibility: stock R6.14 reruns give 2 bundle hashes (77/77 txids equal, 77/77 wtxids differ, prefix %s unmatched); seeded 134-row corpus (%d keys) rebuilds byte-identical sha256=%s; alt seed same verdicts; liboqs-python 134/134 (%d accept); Turn 330 audit 12/12 on seeded corpus' % (
        PUBLISHED_PREFIX, A1['keys'], A1['sha'], accepts))
    return 0


if __name__ == '__main__':
    sys.exit(main())
