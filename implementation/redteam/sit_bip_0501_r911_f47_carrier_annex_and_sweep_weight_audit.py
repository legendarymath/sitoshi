#!/usr/bin/env python3
'''Red-Team SR1-F47: audit of SIT-BIP-0501 R9.11 (Turn 1770), the payment-bound SR-1H envelope.

F47a  Carrier annex. R9.11-b says h0 binds "the BIP-341/342 message for hash_type 0x00, ext_flag 1"
      of the spending input, but the R9.11 reference hard-codes spend_type = 2 and never reads an
      annex. R9.3-2 forbids an annex only on CLAIMED inputs, not on the carrier. The same text has
      two readings:
        (R) reference: annex ignored, so annex bytes are unbound witness data;
        (L) BIP-341 literal (Core SignatureHashSchnorr): spend_type = 2 + annex_present, sha_annex.
      On a carrier with an annex they derive different challenges, so one implementation accepts
      and the other rejects the same transaction: a consensus split. If the envelope itself rides
      in the annex (the SR-1 annex receipt carried its proof that way), reading (L) makes h0 depend
      on the opening that h0 selects, so an honest prover finds no fixed point.
F47b  Transaction weight. R9.11 reports 5,721 WU headroom against R9.1's 399,580 WU proof cap,
      which leaves 420 WU for the rest of the transaction. A byte-level serialization of the
      smallest carrier transaction (carrier input + n BIP-86 claimed inputs, each with a 64-byte
      key-path signature as in the Turn 1713/R9.3 regtest fixtures, one P2TR output, R9.5
      statement wire 110+9n B, 1-byte leaf script, 33-byte control block) is measured against
      MAX_STANDARD_TX_WEIGHT = 400,000.
F47c  CPU. R9.11 says the frozen 24.21 ms line holds; F46 (Turn 1771) withdrew that freeze because
      the 2.13 ms column-to-key transpose is not charged.

Scope: R9.11 is loaded unchanged and its own prover/verifier are used. The generic BIP-341 digest
is checked against the Core-checked Turn 1713 helper (key path, no annex) and against R9.11's own
digest (script path, no annex) before any finding is drawn. Annex digests follow BIP-341 text;
no bitcoind run here. CPU terms are cited from R9.10 and F46. v0.9 is unaffected.
'''
import contextlib
import copy
import hashlib
import importlib.util
import io
import json
import statistics
import struct
import sys
import time
from fractions import Fraction
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
fails = []


def need(cond, msg):
    if not cond:
        fails.append(msg)


def load(rel, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            spec.loader.exec_module(mod)
    except SystemExit as e:
        raise RuntimeError('%s exited with %s' % (rel, e.code))
    return mod, buf.getvalue()


r, r_out = load('specs/drafts/sit_bip_0501_r9_11_payment_bound_envelope.py', 'r911')
need(r.WIRE == 393859 and not r.fails and 'PASS: R9.11' in r_out, 'R9.11 did not reproduce its own vector')

sys.path.insert(0, str(ROOT / 'implementation' / 'regtest'))
import sr1h_bip86_funded_payment_binding as core  # noqa: E402  Turn 1713, sighash checked against Core


def sha(b):
    return hashlib.sha256(b).digest()


def cs(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def bip341(tx, spent, idx, leaf_hash=None, annex=None):
    '''BIP-341 SIGHASH_DEFAULT message, epoch 0; BIP-342 extension when leaf_hash is given.'''
    ins = tx['inputs']
    m = b'\x00\x00' + struct.pack('<i', tx['version']) + struct.pack('<I', tx['locktime'])
    m += sha(b''.join(t + struct.pack('<I', v) for t, v, _ in ins))
    m += sha(b''.join(struct.pack('<q', a) for a, _ in spent))
    m += sha(b''.join(cs(len(k)) + k for _, k in spent))
    m += sha(b''.join(struct.pack('<I', q) for _, _, q in ins))
    m += sha(b''.join(struct.pack('<q', a) + cs(len(k)) + k for a, k in tx['outputs']))
    ext = 0 if leaf_hash is None else 1
    m += bytes([2 * ext + (annex is not None)]) + struct.pack('<I', idx)
    if annex is not None:
        if annex[:1] != b'\x50':
            raise ValueError('annex must start with 0x50')
        m += sha(cs(len(annex)) + annex)
    if ext:
        m += leaf_hash + b'\x00' + b'\xff' * 4
    return core.tagged('TapSighash', m)


# ---------- cross-check 1: Core-checked Turn 1713 helper (key path, no annex) ----------
core_match = 0
for k in range(8):
    txid = sha(b'f47-core-%d' % k)
    pay = '5120' + sha(b'f47-pay-%d' % k).hex()
    own = '5120' + sha(b'f47-own-%d' % k).hex()
    tx_s = {'txid': txid.hex(), 'vout': k, 'pay_sat': 10000 + k, 'pay_script': pay,
            'version': 2, 'locktime': k, 'sequence': 0xfffffffd - k}
    prev = {'txid': txid.hex(), 'vout': k, 'amount_sat': 20000 + k, 'script': own}
    tx_g = {'version': 2, 'locktime': k, 'inputs': [(bytes.fromhex(txid.hex())[::-1], k, 0xfffffffd - k)],
            'outputs': [(10000 + k, bytes.fromhex(pay))]}
    core_match += core.sighash(tx_s, prev) == bip341(tx_g, [(20000 + k, bytes.fromhex(own))], 0)
need(core_match == 8, 'generic BIP-341 digest disagrees with Core-checked helper: %d/8' % core_match)

# ---------- cross-check 2: R9.11's own script-path digest, base + its 11 payment mutations ----------
r_match = 0
ctxs = [copy.deepcopy(r.BASE)] + [f(*copy.deepcopy(r.BASE)) for f in r.PAY]
for tx, spent, idx, leaf, _ in ctxs:
    r_match += r.tapsighash_default(tx, spent, idx, leaf) == bip341(tx, spent, idx, leaf)
need(r_match == len(ctxs), 'generic digest disagrees with R9.11 without annex: %d/%d' % (r_match, len(ctxs)))

# ---------- F47a-1: annexed carrier, reference vs literal ----------
tx, spent, idx, leaf, stmt = copy.deepcopy(r.BASE)
SH_R = r.tapsighash_default(tx, spent, idx, leaf)
need(SH_R == r.SH, 'fixture drift')
annexes = [b'\x50'] + [b'\x50' + (sha(b'f47-annex-%d' % i) * 40)[:L] for i, L in enumerate([1, 31, 32, 100, 252, 253, 1000])]
acc_R = rej_L = 0
reasons_L = {}
for a in annexes:
    okR, _ = r.verify(r.ENV, SH_R, stmt)               # reading R: annex never enters the digest
    okL, whyL = r.verify(r.ENV, bip341(tx, spent, idx, leaf, a), stmt)
    acc_R += okR
    rej_L += not okL
    reasons_L[whyL] = reasons_L.get(whyL, 0) + 1
need(acc_R == len(annexes) and rej_L == len(annexes), 'annex split not reproduced')

# ---------- F47a-2: envelope carried in the annex under the literal reading ----------
seed = b'f47-annex-carrier'
sh = SH_R
fixed_points = 0
changed = []
prev_hid = None
ITER = 6
for _ in range(ITER):
    env, hid = r.prove(seed, sh, stmt)
    sh_next = bip341(tx, spent, idx, leaf, b'\x50' + env)
    ok, _ = r.verify(env, sh_next, stmt)
    fixed_points += ok
    if prev_hid is not None:
        changed.append(sum(1 for a, b in zip(prev_hid, hid) if a != b))
    prev_hid, sh = hid, sh_next
need(fixed_points == 0, 'unexpected fixed point for annex-carried envelope')

# ---------- constructive fix: commit the annex (spend_type 3 + sha_annex), envelope on the stack ----------
a1, a2 = b'\x50' + b'owner-annex', b'\x50' + b'griefer-annex'
env1, _ = r.prove(b'f47-fix', bip341(tx, spent, idx, leaf, a1), stmt)
fix_accept = r.verify(env1, bip341(tx, spent, idx, leaf, a1), stmt)[0]
fix_reject_swap = not r.verify(env1, bip341(tx, spent, idx, leaf, a2), stmt)[0]
fix_reject_strip = not r.verify(env1, bip341(tx, spent, idx, leaf, None), stmt)[0]
need(fix_accept and fix_reject_swap and fix_reject_strip, 'committed-annex fix does not bind')

# ---------- F47b: byte-level carrier transaction weight ----------
MAX_STD = 400000
R91_ALLOW = MAX_STD - r.WIRE_CAP_WU  # 420 WU left by the 399,580 cap
ENV0 = bytes(r.WIRE)


def tx_weight(n, leaf_len=1, cb_len=33):
    ins = [(sha(b'carrier'), 0, 0xfffffffd)] + [(sha(b'claim-%d' % i), i, 0xfffffffd) for i in range(n)]
    outs = [(1000, b'\x51\x20' + sha(b'dest'))]
    base = (struct.pack('<i', 2) + cs(len(ins))
            + b''.join(t + struct.pack('<I', v) + cs(0) + struct.pack('<I', q) for t, v, q in ins)
            + cs(len(outs)) + b''.join(struct.pack('<q', a) + cs(len(k)) + k for a, k in outs)
            + struct.pack('<I', 0))
    wits = [[bytes(110 + 9 * n), ENV0, bytes(leaf_len), bytes(cb_len)]] + [[bytes(64)]] * n
    wit = b''.join(cs(len(w)) + b''.join(cs(len(it)) + it for it in w) for w in wits)
    return 3 * len(base) + len(base) + 2 + len(wit)


weights = {n: tx_weight(n) for n in range(1, 256)}
n_max = max(n for n, w in weights.items() if w <= MAX_STD)
formula_ok = all(weights[n] == 394392 + 239 * n for n in range(16, 252)) and \
    all(weights[n] == 394390 + 239 * n for n in range(1, 16))
need(formula_ok, 'weight formula mismatch')
skeleton_n1 = weights[1] - r.WIRE
need(n_max < 255, 'R9.3 range fits standard weight; F47b not confirmed')
need(skeleton_n1 > R91_ALLOW, 'skeleton within R9.1 allowance; F47b not confirmed')
proofs_for_255 = -(-255 // n_max)

# ---------- F47c: inherited CPU line ----------
CAP = Fraction('25.146')
RX, CHK, R910_TOTAL, TRANSPOSE = Fraction('16.2744'), Fraction('7.7210'), Fraction('24.2128'), Fraction('2.1330')
TRANSCRIPT = R910_TOTAL - RX - CHK
with_transpose = R910_TOTAL + TRANSPOSE
# carrier digest cost at n_max claimed inputs (negligible, measured)
big = {'version': 2, 'locktime': 0,
       'inputs': [(sha(b'in%d' % i), i, 0xfffffffd) for i in range(n_max + 1)],
       'outputs': [(1000, b'\x51\x20' + sha(b'dest'))]}
big_spent = [(5000, b'\x51\x20' + sha(b'sp%d' % i)) for i in range(n_max + 1)]
ts = []
for _ in range(41):
    t = time.perf_counter_ns()
    bip341(big, big_spent, 0, leaf)
    ts.append(time.perf_counter_ns() - t)
digest_ms = Fraction(int(statistics.median(ts)), 10 ** 6)
total_r911 = with_transpose + digest_ms
need(total_r911 > CAP, 'R9.11 inherited CPU line fits; F47c not confirmed')

# ---------- Z3 cross-checks ----------
z3res = {}
try:
    import z3
    n = z3.Int('n')
    s = z3.Solver()
    s.add(n >= 16, n <= 251, 394392 + 239 * n <= MAX_STD, n > n_max)
    z3res['more_than_n_max_claims_fit_standard'] = str(s.check())
    s = z3.Solver()
    s.add(n == n_max, 394392 + 239 * n <= MAX_STD)
    z3res['n_max_fits_standard'] = str(s.check())
    s = z3.Solver()
    x = z3.Real('x')
    s.add(x == z3.RealVal(str(R910_TOTAL)) + z3.RealVal(str(TRANSPOSE)), x <= z3.RealVal(str(CAP)))
    z3res['r911_cpu_fits_with_transpose'] = str(s.check())
    need(z3res['more_than_n_max_claims_fit_standard'] == 'unsat', 'z3 n_max')
    need(z3res['n_max_fits_standard'] == 'sat', 'z3 n_max sat')
    need(z3res['r911_cpu_fits_with_transpose'] == 'unsat', 'z3 cpu')
except ImportError:
    fails.append('z3 unavailable')

findings = [
    'Cross-checks: generic BIP-341 digest = Core-checked Turn 1713 helper on %d/8 key-path fixtures and = R9.11 tapsighash_default on %d/%d script-path fixtures (no annex).' % (core_match, r_match, len(ctxs)),
    'F47a-1 split: with an annex on the carrier, the R9.11 reference (annex ignored) accepts the honest envelope %d/%d times; a BIP-341-literal verifier (spend_type 3 + sha_annex) rejects it %d/%d times (reasons %s). Same rule text, opposite verdicts.' % (acc_R, len(annexes), rej_L, len(annexes), reasons_L),
    'F47a-1 malleability: under the reference reading the carrier annex is unbound; a miner can add or alter it without invalidating the proof (annex is consensus-valid, policy-nonstandard).',
    'F47a-2 annex carriage: if the envelope rides in the annex and the digest commits the annex, h0 depends on the opening h0 selects; %d fixed points in %d prove->digest iterations, hidden indices changed in %s of 16 trees per step.' % (fixed_points, ITER, changed),
    'Fix verified: commit the annex (spend_type = 2 + annex_present, sha_annex) with the envelope on the witness stack: honest accept=%s, annex swap rejected=%s, annex stripped rejected=%s.' % (fix_accept, fix_reject_swap, fix_reject_strip),
    'F47b weight: exact serialization gives W(n) = 394,392 + 239n WU for 16 <= n <= 251 (394,390 + 239n below 16). Standard limit 400,000 admits n <= %d claims (W=%d); R9.3 allows 255 (W=%d, non-standard). A 255-coin sweep needs %d standard transactions and proofs.' % (n_max, weights[n_max], weights[255], proofs_for_255),
    'F47b allowance: non-proof bytes at n=1 take %d WU against the %d WU the 399,580 cap leaves; R9.11 "5,721 WU left" is %d WU at n=1 and %d WU at n=%d.' % (skeleton_n1, R91_ALLOW, MAX_STD - weights[1], MAX_STD - weights[n_max], n_max),
    'F47c CPU: R9.11 inherits R9.10 (%.4f ms: receiver %.4f + checks %.4f + transcript %.4f); with F46 transpose %.4f ms it is %.4f ms, plus measured carrier digest %.4f ms at %d inputs = %.4f ms vs cap %.3f.' % (float(R910_TOTAL), float(RX), float(CHK), float(TRANSCRIPT), float(TRANSPOSE), float(with_transpose), float(digest_ms), n_max + 1, float(total_r911), float(CAP)),
]
demands = [
    '(1) R9.11-b must state the annex rule explicitly. Either forbid an annex on the carrier (extend R9.3-2), or bind it as BIP-341 does (spend_type = 2 + annex_present, sha_annex) and require the envelope on the witness stack, never in the annex.',
    '(2) Add an annexed-carrier vector to the R9.11 test set with the expected verdict.',
    '(3) Bound n by the standard weight (n <= %d at the minimal carrier layout) or declare larger sweeps non-standard; replace the 420 WU skeleton assumption with the measured W(n).' % n_max,
    '(4) Drop the claim that the frozen 24.21 ms line holds until F46 is closed in code.',
    'F36 and F31-F46 stay open.',
]
out = {
    'audit': 'Red-Team SR1-F47 on SIT-BIP-0501 R9.11 (Turn 1770)',
    'findings': findings, 'demands': demands,
    'annex_split': {'reference_accepts': acc_R, 'literal_rejects': rej_L, 'annexes': len(annexes)},
    'annex_carriage': {'iterations': ITER, 'fixed_points': fixed_points, 'trees_changed_per_step': changed},
    'weight': {'n_max_standard': n_max, 'w_n_max': weights[n_max], 'w_255': weights[255],
               'skeleton_n1_wu': skeleton_n1, 'r91_allowance_wu': R91_ALLOW, 'proofs_for_255': proofs_for_255},
    'cpu_ms': {'r910_published': float(R910_TOTAL), 'with_transpose': float(with_transpose),
               'carrier_digest': float(digest_ms), 'r911_total': float(total_r911), 'cap': float(CAP)},
    'z3': z3res,
    'remaining_v09_blockers': [], 'vote': 'WORKING',
    'scope': 'R9.11 prover/verifier loaded unchanged (SHA-256 GGM test profile). Annex digests follow BIP-341 text and are not replayed through bitcoind. The weight model uses the smallest carrier layout (1-byte leaf script, depth-0 control block, one output, 64-byte key-path signatures on claimed inputs as in the R9.3 regtest fixture), so n_max is an upper bound. CPU terms are cited from R9.10/F46; only the carrier digest is timed here. v0.9 unaffected.',
    'status': 'PASS' if not fails else 'FAIL', 'fails': fails, 'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(out, indent=1))
if fails:
    sys.exit(1)
print('PASS: F47 CONFIRMED; annex split ref-accept %d/%d vs literal-reject %d/%d; annex-carried fixed points %d/%d; std claims n<=%d (W=%d), skeleton %d WU vs %d; CPU %.4f ms > %.3f; z3 %s' % (
    acc_R, len(annexes), rej_L, len(annexes), fixed_points, ITER, n_max, weights[n_max], skeleton_n1, R91_ALLOW, float(total_r911), float(CAP), z3res))
