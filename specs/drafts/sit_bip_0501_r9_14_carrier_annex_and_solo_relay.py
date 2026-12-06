#!/usr/bin/env python3
'''SIT-BIP-0501 R9.14: carrier annex ban, envelope placement and solo relay for SR1H-P1.

Responds to Red-Team SR1-F47 (Turn 1776). The R9.13 freeze (tau=16, AES-128-CTR, 393,859 B
envelope, D = 480,000 WU) is unchanged; this revision changes no envelope byte.

Normative text:
  R9.14-a  The input that carries an SR1H-P1 envelope MUST NOT have an annex. If its witness
           stack has at least two items and the last begins with 0x50, the transaction is
           invalid. TapSighash_DEFAULT in R9.11-b is therefore always the BIP-341 message with
           spend_type = 2 (ext_flag 1, no annex), and the R9.11 reference and a BIP-341-literal
           verifier compute identical bytes. The rule only removes spends of the new carrier
           type, so it is a soft-fork restriction; the annex stays reserved for later upgrades.
  R9.14-b  The envelope MUST be a tapscript stack item of the carrier (SIT-BIP-0002 no-copy
           operand), never the annex. BIP-341 messages do not commit to stack items, so h0 is
           fixed before proving and the prover needs no fixed point.
  R9.14-c  Charged weight (R9.3-6 with R9.12 D): W_charged = W_tx - E + max(E, D), E = 393,859.
           Non-proof bytes (claimed inputs, outputs, statement) pay ordinary weight on top of D.
           R9.1's 420 WU skeleton allowance is withdrawn. Standardness is the BIP-141 raw
           weight W_tx <= 400,000, which admits at most 23 claims under F47's minimal layout
           W_tx = 394,392 + 239 n. R9.3's consensus cap of 255 claims is unchanged; larger
           sweeps are valid but non-standard.
  R9.14-d  Relay policy: an SR1H carrier relays only as a solo transaction. It may have no
           unconfirmed parents, and no unconfirmed child is accepted while it is in the mempool.
           Feerate, RBF fee rules and block-template cost use charged vsize ceil(W_charged/4).
           Reason: the charged vsize is at least 120,193 vB, above Bitcoin Core's default
           101 kvB ancestor/descendant size limits if charged weight enters policy as adjusted
           vsize, as sigop cost does today.

Scope: digest bytes follow the BIP-341 text. The R9.11 function is loaded unchanged by AST
extraction (Turn 1779 cross-checked its components against Core vectors). Weight constants
are Red-Team F47's minimal layout. Policy limits are modeled, not replayed in bitcoind.
The annex-carried fixed-point test uses a toy opening map. v0.9 unaffected.
'''
import ast, hashlib, json, struct, sys, time
from fractions import Fraction as Fr
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
R911 = ROOT / 'specs' / 'drafts' / 'sit_bip_0501_r9_11_payment_bound_envelope.py'
E, D = 393859, 480000
STD_WU, BLOCK = 400000, 4000000
F47_BASE, F47_PER_CLAIM, MAX_CLAIMS = 394392, 239, 255
CORE_PKG_VB = 101000
P_MS, T_PROOF = Fr(20977, 100), Fr('29.4401')
N_FIX = 8

fails = []
def check(c, m):
    if not c:
        fails.append(m)

# 1. R9.11 reference digest, loaded unchanged (no module side effects)
tree = ast.parse(R911.read_text())
WANT = {'sha', 'th', 'ser_spk', 'tapsighash_default'}
nodes = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in WANT]
check({n.name for n in nodes} == WANT, 'R9.11 functions missing')
ns = {'hashlib': hashlib, 'struct': struct, '_TAG': {}}
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(R911), 'exec'), ns)
ref_digest = ns['tapsighash_default']
ref_params = [a.arg for n in nodes if n.name == 'tapsighash_default' for a in n.args.args]
check(ref_params == ['tx', 'spent', 'idx', 'leaf_hash'], 'R9.11 digest signature changed')

# 2. Independent BIP-341-literal message (annex-aware)
def H(b):
    return hashlib.sha256(b).digest()

def tagged(tag, msg):
    t = H(tag.encode())
    return H(t + t + msg)

def compact(n):
    if n < 0xfd:
        return bytes([n])
    if n <= 0xffff:
        return bytes([0xfd]) + n.to_bytes(2, 'little')
    if n <= 0xffffffff:
        return bytes([0xfe]) + n.to_bytes(4, 'little')
    return bytes([0xff]) + n.to_bytes(8, 'little')

def ser(s):
    return compact(len(s)) + s

def literal_sighash(tx, spent, idx, leaf, annex=None):
    ins = tx['inputs']
    m = bytes([0x00, 0x00])
    m += tx['version'].to_bytes(4, 'little', signed=True) + tx['locktime'].to_bytes(4, 'little')
    m += H(b''.join(t + v.to_bytes(4, 'little') for t, v, _ in ins))
    m += H(b''.join(a.to_bytes(8, 'little', signed=True) for a, _ in spent))
    m += H(b''.join(ser(s) for _, s in spent))
    m += H(b''.join(q.to_bytes(4, 'little') for _, _, q in ins))
    m += H(b''.join(a.to_bytes(8, 'little', signed=True) + ser(s) for a, s in tx['outputs']))
    m += bytes([2 + (annex is not None)]) + idx.to_bytes(4, 'little')
    if annex is not None:
        m += H(ser(annex))
    m += leaf + bytes([0x00]) + bytes([0xff]) * 4
    return tagged('TapSighash', m)

class Rng:
    def __init__(self, seed):
        self.k, self.c = H(b'SR1H/R9.14/' + seed), 0
    def b(self, n):
        out = b''
        while len(out) < n:
            out += H(self.k + self.c.to_bytes(8, 'big'))
            self.c += 1
        return out[:n]
    def u(self, m):
        return int.from_bytes(self.b(8), 'big') % m

def make_tx(r):
    nin, nout = 2 + r.u(3), 1 + r.u(3)
    ins = [(r.b(32), r.u(4), 0xfffffffd - r.u(3)) for _ in range(nin)]
    spent = [(546 + r.u(10 ** 8), bytes([0x51, 0x20]) + r.b(32)) for _ in range(nin)]
    outs = [(330 + r.u(10 ** 8), bytes([0x51, 0x20]) + r.b(32)) for _ in range(nout)]
    return {'version': 2, 'locktime': r.u(800000), 'inputs': ins, 'outputs': outs}, spent, r.u(nin), r.b(32)

def split_annex(stack):
    if len(stack) >= 2 and len(stack[-1]) > 0 and stack[-1][0] == 0x50:
        return stack[:-1], stack[-1]
    return stack, None

def verifier(stack, tx, spent, idx, leaf, bound, mode, r914):
    _, annex = split_annex(stack)
    if r914 and annex is not None:
        return 'reject'
    d = ref_digest(tx, spent, idx, leaf) if mode == 'ref' else literal_sighash(tx, spent, idx, leaf, annex)
    return 'accept' if d == bound else 'reject'

# 3. Fixtures: annex split before R9.14, agreement after
r = Rng(b'fixtures')
equal_plain = 0
old = {'ref_accept_annexed': 0, 'literal_reject_annexed': 0}
new = {'disagree': 0, 'plain_accept_both': 0, 'annexed_reject_both': 0}
stack_converged = 0
fx0 = None
for i in range(N_FIX):
    tx, spent, idx, leaf = make_tx(r)
    if fx0 is None:
        fx0 = (tx, spent, idx, leaf)
    plain = [r.b(48), r.b(87), r.b(1), bytes([0xc0]) + r.b(32)]
    annexed = plain + [bytes([0x50]) + r.b(1 + r.u(40))]
    d_ref = ref_digest(tx, spent, idx, leaf)
    equal_plain += d_ref == literal_sighash(tx, spent, idx, leaf)
    bound = d_ref
    old['ref_accept_annexed'] += verifier(annexed, tx, spent, idx, leaf, bound, 'ref', False) == 'accept'
    old['literal_reject_annexed'] += verifier(annexed, tx, spent, idx, leaf, bound, 'lit', False) == 'reject'
    for st, want in ((plain, 'accept'), (annexed, 'reject')):
        a = verifier(st, tx, spent, idx, leaf, bound, 'ref', True)
        b = verifier(st, tx, spent, idx, leaf, bound, 'lit', True)
        new['disagree'] += a != b
        if a == b == want:
            new['plain_accept_both' if want == 'accept' else 'annexed_reject_both'] += 1
    # R9.14-b: stack-carried envelope; challenge fixed before proving, unchanged after insertion
    chal = tagged('SR1H/P1/bind', literal_sighash(tx, spent, idx, leaf))[:16]
    plain[0] = tagged('SR1H/P1/toy-open', chal)
    stack_converged += tagged('SR1H/P1/bind', literal_sighash(tx, spent, idx, leaf))[:16] == chal

def annex_carried_fixed_points(tx, spent, idx, leaf, iters=6):
    env, hits = bytes([0x50]) + bytes(32), 0
    for _ in range(iters):
        c = tagged('SR1H/P1/bind', literal_sighash(tx, spent, idx, leaf, env))[:16]
        nxt = bytes([0x50]) + tagged('SR1H/P1/toy-open', c)
        hits += nxt == env
        env = nxt
    return hits
annex_hits = annex_carried_fixed_points(*fx0)

check(equal_plain == N_FIX, 'annex-free digests differ')
check(old['ref_accept_annexed'] == N_FIX and old['literal_reject_annexed'] == N_FIX, 'F47 split not reproduced')
check(new['disagree'] == 0, 'R9.14 verifiers disagree')
check(new['plain_accept_both'] == N_FIX and new['annexed_reject_both'] == N_FIX, 'R9.14 outcomes wrong')
check(stack_converged == N_FIX, 'stack-carried challenge moved')
check(annex_hits == 0, 'unexpected annex fixed point')

# 4. Weight, standardness, package limit, block packing
rows = []
for n in range(1, MAX_CLAIMS + 1):
    w = F47_BASE + F47_PER_CLAIM * n
    c = w - E + max(E, D)
    rows.append((n, w, c, -(-c // 4)))
n_std = max(n for n, w, c, v in rows if w <= STD_WU)
over_pkg = sum(1 for _, _, _, v in rows if v > CORE_PKG_VB)
vb_min = rows[0][3]
per_block = {'n1': BLOCK // rows[0][2], 'n_std': BLOCK // rows[n_std - 1][2], 'n255': BLOCK // rows[-1][2]}
check(n_std == 23 and rows[22][1] == 399889, 'standard claim cap mismatch')
check(over_pkg == MAX_CLAIMS, 'some carrier fits the 101 kvB limit')
check(vb_min == 120193, 'minimum charged vsize mismatch')
check(per_block['n1'] == 8, 'packing mismatch')

# 5. Z3
z = {}
try:
    import z3
    n, k, o = z3.Int('n'), z3.Int('k'), z3.Int('o')
    def run(*cs):
        s = z3.Solver()
        s.add(*cs)
        return str(s.check())
    W = F47_BASE + F47_PER_CLAIM * n
    z['more_than_23_claims_standard'] = run(n >= 24, n <= MAX_CLAIMS, W <= STD_WU)
    z['23_claims_standard'] = run(n == 23, W <= STD_WU)
    z['carrier_within_101kvb'] = run(n >= 1, n <= MAX_CLAIMS, W - E + D <= 4 * CORE_PKG_VB)
    z['nine_carriers_per_block'] = run(k >= 9, o >= 0, k * (F47_BASE + F47_PER_CLAIM - E + D) + o <= BLOCK)
    q = lambda x: z3.Q(x.numerator, x.denominator)
    z['proof_mix_exceeds_1p2'] = run(k >= 0, o >= 0, k * D + o <= BLOCK,
        z3.ToReal(k) * q(T_PROOF) + z3.ToReal(o) * q(P_MS / BLOCK) > q(Fr(12, 10) * P_MS))
    check(z == {'more_than_23_claims_standard': 'unsat', '23_claims_standard': 'sat',
                'carrier_within_101kvb': 'unsat', 'nine_carriers_per_block': 'unsat',
                'proof_mix_exceeds_1p2': 'unsat'}, 'z3 results unexpected')
except ImportError:
    fails.append('z3 unavailable')

out = {
    'rule': 'SIT-BIP-0501 R9.14: no carrier annex; envelope on tapscript stack; W_charged = W_tx - E + max(E, D); solo relay',
    'responds_to': 'Red-Team SR1-F47 (Turn 1776)',
    'digest': {'fixtures': N_FIX, 'annex_free_ref_eq_literal': equal_plain,
               'pre_r914_split': old, 'r914': new,
               'stack_carried_converged': stack_converged, 'annex_carried_fixed_points_of_6': annex_hits},
    'weight': {'model': 'F47 minimal layout W_tx = 394392 + 239 n', 'n_std': n_std,
               'w_tx_at_n_std': rows[n_std - 1][1], 'charged_wu_n1': rows[0][2],
               'charged_vb_n1': vb_min, 'charged_vb_n255': rows[-1][3],
               'carriers_over_core_101kvb': over_pkg, 'proofs_per_block': per_block,
               'fee_sat_at_1satvb_n1': vb_min, 'r91_420wu_skeleton': 'withdrawn'},
    'cpu': {'t_proof_ms': float(T_PROOF), 'allowance_ms': round(float(Fr(12, 10) * P_MS * D / BLOCK), 4),
            'note': 'R9.12/R9.13 debit already answers the F46 CPU line that F47 cites'},
    'z3': z,
    'open': ['F36: independent native verifier timed end to end',
             'Turn 1767/1780 225,601-bit width needs 453,812 B at tau=16; R9.13 envelope assumes 195,590 bits',
             'bitcoind replay of the solo-relay policy'],
    'scope': 'Digest bytes per BIP-341 text; R9.11 digest loaded unchanged by AST. Weight constants are F47 minimal layout. Policy limits modeled, not run in bitcoind. Annex fixed-point check uses a toy opening map. v0.9 unaffected.',
    'status': 'PASS' if not fails else 'FAIL', 'fails': fails, 'runtime_s': round(time.time() - T0, 3)}
print(json.dumps(out, indent=1))
if fails:
    sys.exit(1)
print('PASS: R9.14 annex-free ref==literal %d/%d; old split %d/%d; new disagreements 0; n_std %d; charged >= %d vB (> 101 kvB in %d/255); %d proofs/block; z3 %s' % (
    equal_plain, N_FIX, old['ref_accept_annexed'], old['literal_reject_annexed'], n_std, vb_min, over_pkg, per_block['n1'], z))
