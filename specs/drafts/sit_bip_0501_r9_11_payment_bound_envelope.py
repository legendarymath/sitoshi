#!/usr/bin/env python3
'''SIT-BIP-0501 R9.11: SR-1H payment-bound proof envelope (SR1H-P1) and reference verifier.

Normative change (binding half of Red-Team F36; R9.10 CPU line unchanged):
  R9.11-a  Fixed wire layout, 393,859 bytes, no length prefixes, fields in this order:
             profile(1)=0x10 | forest root(32) | 16 correction rows x 24,449 B |
             VOLE consistency u_tilde(18) | h_V(32) | QuickSilver pair (a0,a1)(32) |
             16 hidden-leaf commitments x 32 B | 16 trees x 8 co-path seeds x 16 B.
           The top 2 bits of the last byte of every correction row are padding and MUST be 0.
  R9.11-b  Payment binding: h0 = TH('SR1H/P1/bind', TapSighash_DEFAULT || stmt). TapSighash_DEFAULT
           is the BIP-341/342 message for hash_type 0x00, ext_flag 1 (tapleaf hash, key_version 0,
           codesep 0xffffffff) of the spending input. stmt is the 32-byte digest of the R9.5 public
           inputs. The envelope has no hash-type byte, so ANYONECANPAY/NONE/SINGLE cannot be chosen.
  R9.11-c  Fiat-Shamir chain: h1 = TH('SR1H/P1/vole', h0||profile||root||corrections);
           h2 = TH('SR1H/P1/qs', h1||u_tilde||h_V); h3 = TH('SR1H/P1/open', h2||qs_pair);
           hidden leaf of tree i = h3[i]  (16 x 8 = 128 challenge bits; R9.6 bound unchanged).
  R9.11-d  The verifier rebuilds the 255 opened leaves of each tree from the co-path, inserts the
           transmitted hidden-leaf commitment and compares the forest root.

Scope: layout, canonical parsing, the binding chain and opening/commitment reconstruction,
with an honest prover in this file. The GGM node PRG and leaf commitment here are a SHA-256
test profile. Leaf->row expansion (AES-128-CTR, R9.10) and the QuickSilver relation are NOT
re-checked. The BIP-341 message follows the BIP text but is not cross-checked against Core
vectors here. No bitcoind.
'''
import copy, hashlib, json, statistics, struct, sys, time

T0 = time.time()
W_BITS = 195590
ROW = (W_BITS + 7) // 8
TAIL_BITS = W_BITS - 8 * (ROW - 1)
PAD_MASK = (0xFF << TAIL_BITS) & 0xFF
TAU, DEPTH, SEED = 16, 8, 16
NLEAF = 1 << DEPTH
PROFILE = 0x10
WIRE_CAP_WU = 399580
R910_WIRE = 393777
LAYOUT = [('profile', 1), ('root', 32), ('corrections', TAU * ROW), ('u_tilde', 18),
          ('h_v', 32), ('qs_pair', 32), ('hidden_commit', TAU * 32), ('opening', TAU * DEPTH * SEED)]
OFF = {}
_o = 0
for _n, _k in LAYOUT:
    OFF[_n] = (_o, _k)
    _o += _k
WIRE = _o

fails = []
def check(c, msg):
    if not c:
        fails.append(msg)

def sha(b):
    return hashlib.sha256(b).digest()

_TAG = {}
def th(tag, *parts):
    if tag not in _TAG:
        _TAG[tag] = sha(tag.encode()) * 2
    h = hashlib.sha256(_TAG[tag])
    for p in parts:
        h.update(p)
    return h.digest()

def field(env, name):
    o, n = OFF[name]
    return bytes(env[o:o + n])

# ---- BIP-341/342 signature message: SIGHASH_DEFAULT, script path, no annex ----
def ser_spk(spk):
    assert len(spk) < 0xfd
    return bytes([len(spk)]) + spk

def tapsighash_default(tx, spent, idx, leaf_hash):
    ins = tx['inputs']
    m = bytes([0x00, 0x00]) + struct.pack('<i', tx['version']) + struct.pack('<I', tx['locktime'])
    m += sha(b''.join(t + struct.pack('<I', v) for t, v, _ in ins))
    m += sha(b''.join(struct.pack('<q', a) for a, _ in spent))
    m += sha(b''.join(ser_spk(s) for _, s in spent))
    m += sha(b''.join(struct.pack('<I', q) for _, _, q in ins))
    m += sha(b''.join(struct.pack('<q', a) + ser_spk(s) for a, s in tx['outputs']))
    m += bytes([2]) + struct.pack('<I', idx)
    m += leaf_hash + bytes([0x00]) + bytes([0xff] * 4)
    return th('TapSighash', m)

# ---- R9.11-c transcript ----
def challenge(env, sighash, stmt):
    h0 = th('SR1H/P1/bind', sighash, stmt)
    h1 = th('SR1H/P1/vole', h0, field(env, 'profile'), field(env, 'root'), field(env, 'corrections'))
    h2 = th('SR1H/P1/qs', h1, field(env, 'u_tilde'), field(env, 'h_v'))
    h3 = th('SR1H/P1/open', h2, field(env, 'qs_pair'))
    return list(h3[:TAU])

# ---- GGM forest (SHA-256 test profile) ----
def G(s):
    return sha(b'SR1H/test-ggm/L' + s)[:SEED], sha(b'SR1H/test-ggm/R' + s)[:SEED]

def full_tree(r):
    t = [None] * (2 * NLEAF)
    t[1] = r
    for k in range(1, NLEAF):
        t[2 * k], t[2 * k + 1] = G(t[k])
    return t

def expand_from(node, seed):
    cur = {node: seed}
    d = node.bit_length() - 1
    while d < DEPTH:
        nxt = {}
        for k, s in cur.items():
            nxt[2 * k], nxt[2 * k + 1] = G(s)
        cur = nxt
        d += 1
    return {k - NLEAF: s for k, s in cur.items()}

def leaf_commit(i, j, s):
    return sha(b'SR1H/test-leaf' + bytes([i, j]) + s)

def forest_root(commits):
    return th('SR1H/test-root', *commits)

def copath(h):
    n = NLEAF + h
    return [(n >> (DEPTH - d)) ^ 1 for d in range(1, DEPTH + 1)]

class Drbg:
    def __init__(self, seed):
        self.k = sha(b'SR1H/P1/test-drbg' + seed)
        self.c = 0
    def get(self, n):
        out = bytearray()
        while len(out) < n:
            out += sha(self.k + struct.pack('<Q', self.c))
            self.c += 1
        return bytes(out[:n])

def prove(seed, sighash, stmt):
    d = Drbg(seed)
    trees = [full_tree(d.get(SEED)) for _ in range(TAU)]
    commits = [leaf_commit(i, j, trees[i][NLEAF + j]) for i in range(TAU) for j in range(NLEAF)]
    env = bytearray(WIRE)
    def put(name, b):
        o, n = OFF[name]
        assert len(b) == n, name
        env[o:o + n] = b
    corr = bytearray(d.get(TAU * ROW))
    for i in range(TAU):
        corr[i * ROW + ROW - 1] &= (~PAD_MASK) & 0xFF
    put('profile', bytes([PROFILE]))
    put('root', forest_root(commits))
    put('corrections', bytes(corr))
    put('u_tilde', d.get(18))
    put('h_v', d.get(32))
    put('qs_pair', d.get(32))
    hid = challenge(env, sighash, stmt)
    put('hidden_commit', b''.join(commits[i * NLEAF + hid[i]] for i in range(TAU)))
    put('opening', b''.join(trees[i][m] for i in range(TAU) for m in copath(hid[i])))
    return bytes(env), hid

def verify(env, sighash, stmt):
    if len(env) != WIRE:
        return False, 'length'
    if env[0] != PROFILE:
        return False, 'profile'
    oc = OFF['corrections'][0]
    for i in range(TAU):
        if env[oc + i * ROW + ROW - 1] & PAD_MASK:
            return False, 'pad'
    hid = challenge(env, sighash, stmt)
    oo, oh = OFF['opening'][0], OFF['hidden_commit'][0]
    commits = []
    for i in range(TAU):
        leaves = {}
        for d, m in enumerate(copath(hid[i])):
            p = oo + (i * DEPTH + d) * SEED
            leaves.update(expand_from(m, bytes(env[p:p + SEED])))
        if len(leaves) != NLEAF - 1 or hid[i] in leaves:
            return False, 'copath'
        for j in range(NLEAF):
            if j == hid[i]:
                commits.append(bytes(env[oh + 32 * i: oh + 32 * i + 32]))
            else:
                commits.append(leaf_commit(i, j, leaves[j]))
    if forest_root(commits) != field(env, 'root'):
        return False, 'root'
    return True, 'ok'

# ---- static layout checks ----
check(ROW == 24449, 'row bytes')
check(TAIL_BITS == 6 and PAD_MASK == 0xC0, 'pad mask')
check(WIRE == 393859, 'wire total')
check(WIRE - R910_WIRE == 82, 'delta vs R9.10')
check(WIRE <= WIRE_CAP_WU, 'wire over cap')

# ---- fixture: 2-input, 2-output spend; SR-1H proof on input 0 ----
def fixture():
    tx = {'version': 2, 'locktime': 0,
          'inputs': [(sha(b'prev0'), 0, 0xfffffffd), (sha(b'prev1'), 1, 0xfffffffd)],
          'outputs': [(150000, bytes([0x51, 0x20]) + sha(b'dest')),
                      (49000, bytes([0x00, 0x14]) + sha(b'change')[:20])]}
    spent = [(100000, bytes([0x51, 0x20]) + sha(b'own0')), (100000, bytes([0x51, 0x20]) + sha(b'own1'))]
    leaf = th('TapLeaf', bytes([0xc0]) + ser_spk(bytes([0x51])))
    stmt = sha(b'SR1H R9.5 public inputs fixture')
    return tx, spent, 0, leaf, stmt

def ctx_hash(c):
    tx, spent, idx, leaf, stmt = c
    return tapsighash_default(tx, spent, idx, leaf), stmt

BASE = fixture()
SH, ST = ctx_hash(BASE)
ENV, HID = prove(b'vector-1', SH, ST)
ok, why = verify(ENV, SH, ST)
check(ok, 'honest envelope rejected: ' + why)
check(challenge(ENV, SH, ST) == HID, 'challenge not deterministic')

def m_out_amount(tx, sp, i, l, s):
    a, k = tx['outputs'][0]
    tx['outputs'][0] = (a - 1, k)
    return tx, sp, i, l, s
def m_out_script(tx, sp, i, l, s):
    a, k = tx['outputs'][0]
    tx['outputs'][0] = (a, k[:-1] + bytes([k[-1] ^ 1]))
    return tx, sp, i, l, s
def m_out_order(tx, sp, i, l, s):
    tx['outputs'].reverse()
    return tx, sp, i, l, s
def m_out_added(tx, sp, i, l, s):
    tx['outputs'].append((330, bytes([0x51, 0x20]) + sha(b'thief')))
    return tx, sp, i, l, s
def m_locktime(tx, sp, i, l, s):
    tx['locktime'] = 1
    return tx, sp, i, l, s
def m_input_index(tx, sp, i, l, s):
    return tx, sp, 1, l, s
def m_prevout(tx, sp, i, l, s):
    t, v, q = tx['inputs'][0]
    tx['inputs'][0] = (t, v + 1, q)
    return tx, sp, i, l, s
def m_sequence(tx, sp, i, l, s):
    t, v, q = tx['inputs'][1]
    tx['inputs'][1] = (t, v, q - 1)
    return tx, sp, i, l, s
def m_spent_amount(tx, sp, i, l, s):
    a, k = sp[1]
    sp[1] = (a + 1, k)
    return tx, sp, i, l, s
def m_leaf(tx, sp, i, l, s):
    return tx, sp, i, sha(l), s
def m_stmt(tx, sp, i, l, s):
    return tx, sp, i, l, sha(s)

PAY = [m_out_amount, m_out_script, m_out_order, m_out_added, m_locktime, m_input_index,
       m_prevout, m_sequence, m_spent_amount, m_leaf, m_stmt]
pay_res = {}
min_changed = TAU
for f in PAY:
    c = f(*copy.deepcopy(BASE))
    sh2, st2 = ctx_hash(c)
    hid2 = challenge(ENV, sh2, st2)
    changed = sum(1 for a, b in zip(HID, hid2) if a != b)
    min_changed = min(min_changed, changed)
    ok2, why2 = verify(ENV, sh2, st2)
    pay_res[f.__name__[2:]] = {'rejected': not ok2, 'reason': why2, 'trees_index_changed': changed}
    check(not ok2, 'payment mutation accepted: ' + f.__name__)

def flip(name):
    o, n = OFF[name]
    e = bytearray(ENV)
    e[o + n // 2] ^= 0x01
    return bytes(e)
TAMPER = {name: flip(name) for name, _ in LAYOUT}
_p = bytearray(ENV)
_p[OFF['corrections'][0] + 7 * ROW + ROW - 1] |= 0x80
TAMPER['pad_bit_row7'] = bytes(_p)
TAMPER['truncated'] = ENV[:-1]
TAMPER['extended'] = ENV + bytes(1)
tam_res = {}
for name, e in TAMPER.items():
    ok3, why3 = verify(e, SH, ST)
    tam_res[name] = {'rejected': not ok3, 'reason': why3}
    check(not ok3, 'tamper accepted: ' + name)
check(tam_res['pad_bit_row7']['reason'] == 'pad', 'pad not rejected canonically')
check(tam_res['truncated']['reason'] == 'length' and tam_res['extended']['reason'] == 'length', 'length rule')

ts = []
for _ in range(5):
    a = time.process_time_ns()
    verify(ENV, SH, ST)
    ts.append(time.process_time_ns() - a)

ABSORBED = 4 * 64 + 64 + (32 + 1 + 32 + TAU * ROW) + (32 + 18 + 32) + (32 + 32)
z3res = {}
try:
    import z3
    b = z3.BitVec('b', 8)
    s = z3.Solver()
    s.add(z3.Xor((b & PAD_MASK) == 0, z3.ULT(b, z3.BitVecVal(1 << TAIL_BITS, 8))))
    z3res['pad_mask_not_equiv_6bit_tail'] = str(s.check())
    s = z3.Solver()
    xs = [z3.Int(n) for n, _ in LAYOUT]
    for x, (_, k) in zip(xs, LAYOUT):
        s.add(x == k)
    s.add(z3.Sum(xs) > WIRE_CAP_WU)
    z3res['wire_exceeds_cap'] = str(s.check())
    s = z3.Solver()
    av = z3.Int('absorbed')
    s.add(av == ABSORBED, av > R910_WIRE)
    z3res['chain_hash_exceeds_r910_transcript_charge'] = str(s.check())
    for k, v in z3res.items():
        check(v == 'unsat', 'z3 ' + k)
except ImportError:
    fails.append('z3 unavailable')

out = {
    'rule': 'SIT-BIP-0501 R9.11: SR1H-P1 envelope; challenge chain starts at BIP-341 SIGHASH_DEFAULT (ext_flag 1) || R9.5 statement digest; no hash-type byte',
    'layout': {n: k for n, k in LAYOUT},
    'wire_bytes': WIRE, 'delta_vs_r910': WIRE - R910_WIRE, 'wire_cap_wu': WIRE_CAP_WU, 'wire_left': WIRE_CAP_WU - WIRE,
    'challenge_bits': TAU * DEPTH, 'forgery_bound': 'R9.6 unchanged',
    'chain_absorbed_bytes': ABSORBED, 'r910_transcript_charge_bytes': R910_WIRE,
    'cpu_line': 'R9.10 frozen line holds: chain hashes fewer bytes than the transcript R9.10 already charged',
    'test_vector': {'envelope_sha256': sha(ENV).hex(), 'sighash': SH.hex(), 'hidden_indices': HID},
    'honest_accept': ok,
    'payment_mutations': pay_res, 'min_trees_index_changed': min_changed,
    'tamper': tam_res,
    'python_reference_verify_ms_median': round(statistics.median(ts) / 1e6, 3),
    'z3': z3res,
    'open_items_F36': ['native verifier written independently from R9.11 text, matching test_vector and all rejects',
                       'end-to-end timing incl. QuickSilver relation on the serialized envelope',
                       'cross-check tapsighash_default against Bitcoin Core BIP-341 vectors',
                       'non-AES-NI / ARM64 timing (T-SR1-AESCTR-ARM)'],
    'scope': 'Binding + opening layer only. SHA-256 test GGM/leaf profile. AES-CTR expansion and QuickSilver relation not re-checked. Python timing is non-normative. No bitcoind. v0.9 unaffected.',
    'status': 'PASS' if not fails else 'FAIL', 'fails': fails, 'runtime_s': round(time.time() - T0, 3)}
print(json.dumps(out, indent=1))
if fails:
    sys.exit(1)
print('PASS: R9.11 envelope %d B (+%d vs R9.10, %d WU left); %d/%d payment mutations and %d/%d tampers rejected; min trees re-indexed %d/16; z3 all unsat' % (WIRE, WIRE - R910_WIRE, WIRE_CAP_WU - WIRE, sum(r['rejected'] for r in pay_res.values()), len(pay_res), sum(r['rejected'] for r in tam_res.values()), len(tam_res), min_changed))
