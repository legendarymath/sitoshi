#!/usr/bin/env python3
'''Red-Team differential audit of the native FE-1.2 opening (SIT-BIP-0304, tapleaf 0xc4).

Blocker B6 (Turn 1117): the native C opening timed at Turn 1069, on which the FE-1
charge rests, had never been compared on adversarial operands against the normative
Python fe1_verify in specs/drafts/sit_bip_0304_falcon_evaluation_committed_key.py.

Oracles per case
  O1 normative Python fe1_verify (T1075): verdict and, if V5 is reached, the opened E
  O2 Turn 1069 C verify(mode 2), compiled unmodified from its embedded source
  O3 stock liboqs Falcon-padded-512 under h = NTT^-1(E) for every O1 accept (FE-1.3)
Checks
  D1 O1 accept == O2 accept on the true commitment K_E, every case
  D2 whenever O1 computes E (accept or V5 failure) O2 accepts with commitment
     SHA256(0xe1||pack14(E)): native E equals normative E on mutated inputs too
  D3 every O1 accept is a stock Falcon accept under the recovered key
  D4 at most one accepted operand per (K_E, msg, sig): no operand malleability
  D5 V3 is inclusive at 34,034,726; at 34,034,727 the native opening rejects even
     when handed the commitment of the E it would otherwise open
Scope: verdict equivalence of one native implementation (x86-64, OpenSSL SHAKE256).
No timing claim, block replay or Bitcoin Core relay.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import math
import os
import random
import sys
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np
import oqs

ROOT = Path(__file__).resolve().parents[2]
T1075 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_falcon_evaluation_committed_key.py'
T1069 = ROOT / 'implementation' / 'consensus' / 'falcon_eval_commitment_cost.py'
SCHEME = 'Falcon-padded-512'
SHARD = int(os.environ.get('FE12_SHARD', '0'))
SEED = 1129 + 7919 * SHARD
KEYS = 12
ZERO_SLOT_TARGET = 6
SIGN_CAP = 4000
FULL_SWEEP_FIXTURES = 1
RANDOM_FLIPS = 200
SPLICES = 40
SIG_FLIPS = 24
TIME_LIMIT = 220
T0 = time.time()


def log(msg):
    print('[fe12-diff] %s at %.1fs' % (msg, time.time() - T0), file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha_file(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


t = load(T1075, 't1075_spec')
n69 = load(T1069, 't1069_native')
Q, N = t.Q, t.N
require(n69.Q == Q and n69.N == N and n69.PSI == t.PSI, 'T1069 and T1075 share field and root')
require(list(n69.ROOTS) == list(t.ROOTS), 'same evaluation slots')
NORM = t.NORM_BOUND
require(NORM == 34034726, 'norm bound')
log('modules loaded')

ORIG_COMMIT = t.eval_commitment
CAPTURE = {}


def capturing_commit(E):
    CAPTURE['E'] = tuple(E)
    return ORIG_COMMIT(E)


t.eval_commitment = capturing_commit  # fe1_verify resolves this module global at V5


def py_open(commit, msg, sig, op):
    CAPTURE.clear()
    try:
        E = tuple(t.fe1_verify(commit, msg, sig, op))
        return 'accept', E
    except t.Reject as e:
        return str(e), CAPTURE.get('E')


def py_open_relaxed_norm(commit, msg, sig, op):
    old = t.NORM_BOUND
    t.NORM_BOUND = old + 1
    try:
        return py_open(commit, msg, sig, op)
    finally:
        t.NORM_BOUND = old


TMP = tempfile.TemporaryDirectory()
LIB = n69.native_library(Path(TMP.name))
REC = n69.Record
OPCAP = n69.SIZES['op']
log('native T1069 opening compiled')


def nat_open(commit, msg, sig, op):
    require(len(msg) == 32 and len(sig) == 666 and len(commit) == 32 and len(op) < 65536, 'native frame')
    r = REC()
    r.msg[:] = msg
    r.sig[:] = sig
    r.eval[:] = commit
    k = min(len(op), OPCAP)
    if k:
        r.op[:k] = op[:k]
    r.oplen = len(op)
    return LIB.batch(ct.byref(r), 1, 1, 2, None, None) == 1


RINV = np.array([pow(r, Q - 2, Q) for r in t.ROOTS], dtype=np.int64)
WI = np.empty((N, N), dtype=np.int64)
_cur = np.ones(N, dtype=np.int64)
for _i in range(N):
    WI[_i] = _cur
    _cur = _cur * RINV % Q
NINV = pow(N, Q - 2, Q)
VER = oqs.Signature(SCHEME)


def pk_from_E(E):
    h = (WI @ np.array(E, dtype=np.int64)) % Q * NINV % Q
    return bytes([0x09]) + t.pack14([int(x) for x in h])


def negacyclic(a, b):
    full = np.convolve(np.array(a, dtype=np.int64), np.array(b, dtype=np.int64))
    res = full[:N].copy()
    res[:N - 1] -= full[N:]
    return res


def centered(v):
    v %= Q
    return v - Q if v > Q // 2 else v


def fixture(pk, msg, sig, label):
    h = t.key_from_pk(pk)
    s2 = t.parse_sig(sig)
    c = t.hash_to_point(sig[1:41], msg)
    prod = negacyclic(s2, h)
    s1 = [centered(int(ci) - int(pi)) for ci, pi in zip(c, prod)]
    E = t.evals(h)
    eb = t.evals(s2)
    zeros = [j for j in range(N) if eb[j] == 0]
    tail = b''.join(E[j].to_bytes(2, 'big') for j in zeros)
    op = bytes([t.OP_TAG]) + t.encode_signed(s1) + tail
    require(pk_from_E(E) == pk, 'inverse evaluation map control')
    return dict(label=label, pk=pk, msg=msg, sig=sig, s1=s1, s2=s2, E=tuple(E), zeros=zeros,
                tail=tail, op=op, commit=ORIG_COMMIT(E))


def mk_msg(i):
    return hashlib.sha256(b'SIT-BIP-0304 FE-1.2 differential' + SEED.to_bytes(8, 'big') + i.to_bytes(4, 'big')).digest()


def flip(b, bit):
    x = bytearray(b)
    x[bit // 8] ^= 0x80 >> (bit % 8)
    return bytes(x)


def enc(s1, tail, nz=None):
    return bytes([t.OP_TAG]) + t.encode_signed(s1, nz) + tail


def norm_edge(fx, delta):
    s1, s2 = fx['s1'], fx['s2']
    base = sum(v * v for v in s1) + sum(v * v for v in s2)
    for a, b in ((0, 1), (2, 3), (5, 9), (10, 11), (20, 40)):
        rest = base - s1[a] ** 2 - s1[b] ** 2
        D = NORM + delta - rest
        if D < 0:
            continue
        for x in range(min(6144, math.isqrt(D)), -1, -1):
            y2 = D - x * x
            y = math.isqrt(y2)
            if y * y == y2 and y <= 6144:
                s = list(s1)
                s[a], s[b] = x, y
                require(sum(v * v for v in s) + sum(v * v for v in s2) == NORM + delta, 'norm edge arithmetic')
                return enc(s, fx['tail'])
    return None


rng = random.Random(SEED)
signers = []
for k in range(KEYS):
    s = oqs.Signature(SCHEME)
    signers.append((s, s.generate_keypair()))
fixtures = []
for k, (s, pk) in enumerate(signers):
    m = mk_msg(k)
    sig = s.sign(m)
    require(len(sig) == 666 and s.verify(m, sig, pk), 'stock signing control')
    fixtures.append(fixture(pk, m, sig, 'key%d' % k))
zero_fx, signed = [], 0
while len(zero_fx) < ZERO_SLOT_TARGET and signed < SIGN_CAP:
    s, pk = signers[signed % KEYS]
    m = mk_msg(1000 + signed)
    sig = s.sign(m)
    signed += 1
    if len(sig) == 666 and any(v == 0 for v in t.evals(t.parse_sig(sig))):
        zero_fx.append(fixture(pk, m, sig, 'zero%d' % len(zero_fx)))
require(len(zero_fx) >= 2, 'need signatures with zero NTT(s2) slots to exercise the tail path')
fixtures += zero_fx
log('%d fixtures (%d with zero slots, %d signatures scanned)' % (len(fixtures), len(zero_fx), signed))


def cases_for(fx, fi):
    others = [o for o in fixtures if o['pk'] != fx['pk']]
    other = others[fi % len(others)]
    C, M, S, OP, s1, tail = fx['commit'], fx['msg'], fx['sig'], fx['op'], fx['s1'], fx['tail']
    out = []

    def add(label, op, why=None, commit=C, msg=M, sig=S):
        out.append((label, commit, msg, sig, op, why))

    add('honest', OP, 'accept')
    add('op_tag_d0', bytes([0xd0]) + OP[1:], 'op_tag')
    add('op_empty', b'', 'op_tag')
    add('op_tag_only', OP[:1], 'truncated')
    add('trailing_1', OP + bytes(1), 'tail_trailing')
    add('trailing_2', OP + bytes(2), 'tail_trailing')
    add('oversize_4097', OP + bytes(4097 - len(OP)), 'tail_trailing')
    add('truncate_1', OP[:-1])
    add('truncate_2', OP[:-2])
    zs = [i for i, v in enumerate(s1) if v == 0]
    if zs:
        add('negative_zero', enc(s1, tail, zs[0]), 'negative_zero')
    bits = sum(9 + abs(v) // 128 for v in s1)
    if bits % 8:
        b = bytearray(OP)
        b[(bits + 7) // 8] |= 1
        add('s1_padding_bit', bytes(b), 'padding')
    for idx in (0, N - 1):
        for alias in (Q, -Q):
            s = list(s1)
            s[idx] += alias
            add('alias_%d_%+d' % (idx, alias), enc(s, tail), 'range')
    for v, why in ((6145, 'range'), (-6145, 'range'), (6144, None), (-6144, None)):
        s = list(s1)
        s[1] = v
        add('s1_edge_%+d' % v, enc(s, tail), why)
    for delta, why in ((0, None), (1, 'norm')):
        e = norm_edge(fx, delta)
        if e is not None:
            add('norm_edge_%+d' % delta, e, why)
    if fx['zeros']:
        pre = OP[:len(OP) - len(tail)]
        for v, why in ((Q, 'tail_range'), (0xFFFF, 'tail_range'), (Q - 1, None)):
            tl = bytearray(tail)
            tl[0:2] = v.to_bytes(2, 'big')
            add('tail0_%d' % v, pre + bytes(tl), why)
        add('tail_drop_entry', pre + tail[:-2], 'tail_short')
        add('tail_extra_entry', pre + tail + tail[:2], 'tail_trailing')
        for bit in range(8 * len(tail)):
            add('tail_flip:%d' % bit, pre + flip(tail, bit))
        lo = max(8, 8 * (len(pre) - 8))
        for bit in range(lo, 8 * len(pre)):
            add('s1_end_flip:%d' % bit, flip(OP, bit))
    add('wrong_commit', OP, 'commitment', commit=other['commit'])
    add('msg_flip', OP, None, msg=bytes([M[0] ^ 1]) + M[1:])
    add('cross_key_op', other['op'])
    sig_muts = [('sig_header', bytes([0x38]) + S[1:], 'sig_header'),
                ('sig_salt_flip', S[:1] + bytes([S[1] ^ 1]) + S[2:], None),
                ('sig_last_byte', S[:665] + bytes([S[665] ^ 1]), None)]
    for j in range(SIG_FLIPS):
        sig_muts.append(('sig_s2_flip:%d' % j, flip(S, rng.randrange(41 * 8, 666 * 8)), None))
    for label, s2b, why in sig_muts:
        add(label, OP, why, sig=s2b)
        if VER.verify(M, s2b, fx['pk']):
            STATS['sig_mutations_stock_accepted'] += 1
            rb = fixture(fx['pk'], M, s2b, label)
            add('sig_rebuilt', rb['op'], 'accept', commit=rb['commit'], sig=s2b)
    sweep = fi < FULL_SWEEP_FIXTURES
    nbits = 8 * len(OP)
    positions = range(nbits) if sweep else [rng.randrange(nbits) for _ in range(RANDOM_FLIPS)]
    for bit in positions:
        add('flip:%d' % bit, flip(OP, bit))
    for _ in range(SPLICES):
        p = rng.randrange(1, len(OP))
        if rng.random() < 0.5:
            add('splice_insert', OP[:p] + bytes([rng.randrange(256)]) + OP[p:])
        else:
            add('splice_delete', OP[:p] + OP[p + 1:])
    return out


STATS = Counter()
reasons = defaultdict(Counter)
divergences = []
accepted = defaultdict(set)
expect_fail = []
norm_info = Counter()
max_honest_op = 0
for fi, fx in enumerate(fixtures):
    max_honest_op = max(max_honest_op, len(fx['op']))
    require(nat_open(fx['commit'], fx['msg'], fx['sig'], fx['op']) == nat_open(fx['commit'], fx['msg'], fx['sig'], fx['op']), 'native determinism')
    for label, commit, msg, sig, op, why in cases_for(fx, fi):
        if time.time() - T0 > TIME_LIMIT:
            raise SystemExit('FAIL: time limit after %d cases' % STATS['cases'])
        st, E = py_open(commit, msg, sig, op)
        nt = nat_open(commit, msg, sig, op)
        STATS['cases'] += 1
        group = label.split(':')[0]
        reasons[group][st] += 1
        if nt != (st == 'accept'):
            divergences.append({'fixture': fx['label'], 'label': label, 'python': st, 'native_accept': nt,
                                'op_sha256': hashlib.sha256(op).hexdigest(), 'kind': 'verdict'})
        if E is not None:
            STATS['e_checks'] += 1
            if not nat_open(ORIG_COMMIT(E), msg, sig, op):
                STATS['e_divergences'] += 1
                divergences.append({'fixture': fx['label'], 'label': label, 'python': st,
                                    'op_sha256': hashlib.sha256(op).hexdigest(), 'kind': 'opened_E'})
        if st == 'accept':
            STATS['accepted'] += 1
            accepted[(commit, msg, sig)].add(op)
            STATS['stock_checks'] += 1
            if not VER.verify(msg, sig, pk_from_E(E)):
                STATS['stock_failures'] += 1
        if why is not None and st != why:
            expect_fail.append([fx['label'], label, why, st])
        if group == 'norm_edge_+0':
            norm_info['edge0_cases'] += 1
            norm_info['edge0_reached_E'] += int(E is not None)
            norm_info['edge0_norm_rejects'] += int(st == 'norm')
        if group == 'norm_edge_+1':
            norm_info['edge1_cases'] += 1
            st2, E2 = py_open_relaxed_norm(commit, msg, sig, op)
            if E2 is not None:
                norm_info['edge1_relaxed_E'] += 1
                norm_info['edge1_native_accepts_over_bound'] += int(nat_open(ORIG_COMMIT(E2), msg, sig, op))
    log('fixture %d/%d %s done, %d cases so far' % (fi + 1, len(fixtures), fx['label'], STATS['cases']))

ksq = NORM // (128 * 128)
kmax = math.isqrt(N * ksq)
max_s1_bytes = (9 * N + kmax + 7) // 8
max_op = 1 + max_s1_bytes + 2 * N
malleable = sum(1 for v in accepted.values() if len(v) != 1)
result = {
    'gate': 'B6', 'spec': 'SIT-BIP-0304 FE-1.2 native opening differential',
    'native_under_test': 'implementation/consensus/falcon_eval_commitment_cost.py C verify(mode 2), unmodified',
    'native_c_sha256': hashlib.sha256(n69.C.encode()).hexdigest(),
    't1069_sha256': sha_file(T1069), 't1075_sha256': sha_file(T1075),
    'shard': SHARD, 'seed': SEED, 'fixtures': len(fixtures), 'zero_slot_fixtures': len(zero_fx),
    'zero_slots_total': sum(len(f['zeros']) for f in fixtures), 'signatures_scanned': signed,
    'cases': STATS['cases'], 'verdict_divergences': sum(1 for d in divergences if d['kind'] == 'verdict'),
    'opened_E_checks': STATS['e_checks'], 'opened_E_divergences': STATS['e_divergences'],
    'accepted': STATS['accepted'], 'stock_equivalence_checks': STATS['stock_checks'],
    'stock_equivalence_failures': STATS['stock_failures'], 'malleable_contexts': malleable,
    'sig_mutations_stock_accepted': STATS['sig_mutations_stock_accepted'],
    'expectation_failures': expect_fail[:10], 'divergence_examples': divergences[:10],
    'norm_boundary': dict(norm_info),
    'op_length_bound': {'max_valid_op_bytes': max_op, 'native_cap': OPCAP, 'max_honest_op_observed': max_honest_op},
    'reasons': {g: dict(c) for g, c in sorted(reasons.items()) if not g.endswith('flip') or True},
    'elapsed_s': round(time.time() - T0, 1),
    'scope': 'Verdict and opened-E equivalence of one native FE-1.2 implementation against the normative Python opening and stock liboqs; x86-64 OpenSSL SHAKE256; no timing, block or relay claim.',
}
require(not divergences, 'native/normative divergence: ' + json.dumps(divergences[:3]))
require(STATS['stock_failures'] == 0, 'FE-1.3 equivalence failure against stock liboqs')
require(malleable == 0, 'more than one accepted operand for one (K_E, msg, sig)')
require(reasons['honest'].get('accept', 0) == len(fixtures), 'honest operands must all open')
require(not expect_fail, 'structural expectation failed: ' + json.dumps(expect_fail[:3]))
require(norm_info['edge0_reached_E'] >= 1 and norm_info['edge0_norm_rejects'] == 0, 'norm bound must be inclusive at 34,034,726')
require(norm_info['edge1_relaxed_E'] >= 1 and norm_info['edge1_native_accepts_over_bound'] == 0, 'native must reject 34,034,727')
require(max_op <= OPCAP, 'native operand cap would reject a valid operand')
result['status'] = 'PASS'
print(json.dumps(result, sort_keys=True, indent=1))
print('PASS: B6 native FE-1.2 opening matches normative fe1_verify on %d cases, %d opened-E checks, 0 divergences' % (STATS['cases'], STATS['e_checks']))
