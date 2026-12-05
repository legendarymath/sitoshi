#!/usr/bin/env python3
'''SIT-BIP-0304 (FE-1): Falcon evaluation-committed key recovery, tapleaf version 0xc4.

Status: Sitoshi Original Proposal, v0.9 candidate. It leaves the frozen 0xc2 rule
(SIT-BIP-0002 R6.23/R6.24) untouched. R6.24.3 allowed the recovery line to reopen only
with a native in-process receipt with r_max < r* = 1,779/K. Turn 1069
(implementation/consensus/falcon_eval_commitment_cost.py) supplied one: all 12 passes
measured 0.625x stock or less.

Normative text
  FE-1.1 Commitment. A 0xc4 Falcon-padded-512 leaf commits to
         K_E = SHA256(0xe1 || pack14(E)), where E_j = h(psi^(2j+1)) mod q for
         j = 0..511, q = 12289, and psi is the smallest positive residue of order
         1024. pack14 writes the 512 values MSB-first in 14 bits each, using 896 bytes.
         The standard digest SHA256(pk) begins with 0x09, so the two preimages never
         coincide.
  FE-1.2 First-disclosure key item: 0xd1 || enc(s1) || tail. It is valid iff:
    V1 sig is 666 bytes with header 0x39, s2 is canonical (|s2_i| <= 2047) and all
       padding is zero;
    V2 enc(s1) uses canonical sign/low-7/unary coding with |s1_i| <= 6144, no
       negative zero and zero padding bits;
    V3 ||(s1, s2)||^2 <= 34,034,726;
    V4 with c = HashToPoint(salt || msg), each slot with NTT(s2)_j != 0 has
       E_j = NTT(c - s1)_j / NTT(s2)_j. Each slot with NTT(s2)_j = 0 requires
       NTT(c - s1)_j = 0 and takes E_j from the next big-endian uint16 tail entry,
       which must be < q. The input must consume the tail exactly;
    V5 SHA256(0xe1 || pack14(E)) = K_E.
  FE-1.3 Equivalence. V1-V5 hold iff stock Falcon accepts (msg, sig) under
         h = NTT^-1(E). The evaluation map is the CRT isomorphism
         Z_q[x]/(x^512+1) -> Z_q^512. Uniqueness: s1 = c - s2*h is fixed mod q, the
         centered range [-6144, 6144] holds each residue once, the coding is
         canonical and tail entries equal committed values. Hence at most one
         operand exists per (K_E, sig, msg).
  FE-1.4 References. Later inputs in the same transaction that spend K_E use the
         R6.8 reference (no key bytes), the 1,446 WU floor and the R6.23 order rules.
  FE-1.5 Charge = max(weight, ceil(r_FE * K)), K = 4,000,000 / 2,767.2, with r_FE
         pinned at the conservative measured gate. The smallest legal operand is 577
         bytes, giving 1,483 WU and charge = weight.
  FE-1.6 Deployment. 0xc4 is an unknown leaf version to unupgraded nodes (BIP-341),
         so it is a soft fork. Wallets derive K_E deterministically from the
         standard 897-byte key, so restoring from a seed reproduces it and adds no
         new state. Signers emit s1 = c - s2*h, which costs one polynomial product.

Scope: real liboqs keys and signatures; the message is a labelled stand-in for the
R6 sighash. This script does no new timing, block replay or Bitcoin Core relay test.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import math
import random
import statistics
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np
import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
T1060 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r6_21_fd1_falcon_key_frame.py'
T1069 = ROOT / 'implementation' / 'consensus' / 'falcon_eval_commitment_cost.py'
T1069_DATA = ROOT / 'benchmarks' / 'falcon_eval_commitment_cost.json'
T1032_DATA = ROOT / 'benchmarks' / 'falcon_first_disclosure_radix.json'
T1069_PRINTED = {'eval_over_stock_max': '0.6247879078021253', 'eval_over_stock_median': '0.6192405061464875',
                 'eval_over_coeff_max': '0.853904958087748', 'op': [610, 615, 621]}
SCHEME = 'Falcon-padded-512'
Q, N = 12289, 512
LEAF, OP_TAG, EVAL_TAG, SIG_HDR = 0xc4, 0xd1, 0xe1, 0x39
S1_BOUND, S2_BOUND, NORM_BOUND = Q // 2, 2047, 34034726
FD1_FRAME, FD1_INPUT_WU = 874, 1780
KEYS, FLIPS, SEED = 16, 24, 1072
PSI = next(x for x in range(2, Q) if pow(x, N, Q) == Q - 1)
ROOTS = [pow(PSI, 2 * j + 1, Q) for j in range(N)]


def _vander():
    rows = []
    for r in ROOTS:
        acc, row = 1, []
        for _ in range(N):
            row.append(acc)
            acc = acc * r % Q
        rows.append(row)
    return np.array(rows, dtype=np.int64)


V = _vander()
INV = [0] + [pow(b, Q - 2, Q) for b in range(1, Q)]


class Reject(Exception):
    pass


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.exists() else None


def evals(poly):
    a = np.array([x % Q for x in poly], dtype=np.int64)
    return [int(v) for v in (V @ a) % Q]


def pack14(vals):
    return int(''.join(format(v, '014b') for v in vals), 2).to_bytes(896, 'big')


def eval_commitment(E):
    return hashlib.sha256(bytes([EVAL_TAG]) + pack14(E)).digest()


def key_from_pk(pk):
    require(len(pk) == 897 and pk[0] == 0x09, 'standard key header')
    packed = int.from_bytes(pk[1:], 'big')
    h = [(packed >> (14 * (N - 1 - j))) & 16383 for j in range(N)]
    require(max(h) < Q, 'key coefficient range')
    return h


def unpack_signed(data, bound):
    bits = ''.join(format(b, '08b') for b in data)
    pos, vals = 0, []
    for _ in range(N):
        if pos + 8 > len(bits):
            raise Reject('truncated')
        sign = bits[pos] == '1'
        mag = int(bits[pos + 1:pos + 8], 2)
        pos += 8
        while True:
            if pos >= len(bits):
                raise Reject('truncated')
            b = bits[pos]
            pos += 1
            if b == '1':
                break
            mag += 128
            if mag > bound:
                raise Reject('range')
        if sign and mag == 0:
            raise Reject('negative_zero')
        vals.append(-mag if sign else mag)
    nbytes = (pos + 7) // 8
    if '1' in bits[pos:nbytes * 8]:
        raise Reject('padding')
    return vals, nbytes


def encode_signed(vals, neg_zero_at=None):
    parts = []
    for i, v in enumerate(vals):
        mag = abs(v)
        sign = v < 0 or (i == neg_zero_at and v == 0)
        parts.append(format((128 if sign else 0) | (mag % 128), '08b') + '0' * (mag // 128) + '1')
    bits = ''.join(parts)
    bits += '0' * (-len(bits) % 8)
    return int(bits, 2).to_bytes(len(bits) // 8, 'big')


def hash_to_point(salt, msg):
    size = 1280
    while True:
        data = hashlib.shake_256(salt + msg).digest(size)
        out = []
        for i in range(0, size, 2):
            w = int.from_bytes(data[i:i + 2], 'big')
            if w < 5 * Q:
                out.append(w % Q)
                if len(out) == N:
                    return out
        size *= 2


def parse_sig(sig):
    if len(sig) != 666:
        raise Reject('sig_width')
    if sig[0] != SIG_HDR:
        raise Reject('sig_header')
    s2, n = unpack_signed(sig[41:], S2_BOUND)
    if any(sig[41 + n:]):
        raise Reject('sig_padding')
    return s2


def fe1_verify(commitment, msg, sig, op):
    s2 = parse_sig(sig)
    if len(op) < 1 or op[0] != OP_TAG:
        raise Reject('op_tag')
    s1, n1 = unpack_signed(op[1:], S1_BOUND)
    tail = op[1 + n1:]
    if sum(x * x for x in s1) + sum(y * y for y in s2) > NORM_BOUND:
        raise Reject('norm')
    c = hash_to_point(sig[1:41], msg)
    ea = evals([ci - si for ci, si in zip(c, s1)])
    eb = evals(s2)
    E, t = [], 0
    for x, y in zip(ea, eb):
        if y:
            E.append(x * INV[y] % Q)
            continue
        if x:
            raise Reject('zero_slot_inconsistent')
        if t + 2 > len(tail):
            raise Reject('tail_short')
        v = int.from_bytes(tail[t:t + 2], 'big')
        if v >= Q:
            raise Reject('tail_range')
        E.append(v)
        t += 2
    if t != len(tail):
        raise Reject('tail_trailing')
    if eval_commitment(E) != commitment:
        raise Reject('commitment')
    return E


def verdict(*args):
    try:
        fe1_verify(*args)
        return 'accept'
    except Reject as e:
        return str(e)


def t1069_gate():
    src = sha(T1069)
    if T1069_DATA.exists():
        try:
            d = json.loads(T1069_DATA.read_text())
        except (OSError, ValueError):
            d = None
        if d and d.get('source_sha256') == src:
            raw = d['raw_thread_cpu_ns']
            ev, co, st = (raw[k] for k in ('evaluation_recovery', 'coefficient_recovery', 'standard'))
            stock = [F(a, b) for a, b in zip(ev, st)]
            coef = [F(a, b) for a, b in zip(ev, co)]
            ob = d['summary']['recovery_operand_bytes']
            return {'source': str(T1069_DATA.relative_to(ROOT)), 'receipt_sha256': sha(T1069_DATA),
                    'samples': len(ev), 'eval_over_stock_max': max(stock),
                    'eval_over_stock_median': statistics.median(stock), 'eval_over_coeff_max': max(coef),
                    'op': [int(ob['min']), int(ob['median']), int(ob['max'])]}
    p = T1069_PRINTED
    return {'source': 'Turn 1069 printed receipt (dataset absent or source hash mismatch)', 'receipt_sha256': None,
            'samples': 12, 'eval_over_stock_max': F(p['eval_over_stock_max']),
            'eval_over_stock_median': F(p['eval_over_stock_median']),
            'eval_over_coeff_max': F(p['eval_over_coeff_max']), 'op': list(p['op'])}


def native_results(t69, nrows):
    oqslib, _ = t69.already_loaded_oqs()
    stock = ct.cast(oqslib.OQS_SIG_verify, ct.c_void_p)
    alg = oqslib.OQS_SIG_new(SCHEME.encode())
    require(alg, 'native Falcon backend')
    try:
        with tempfile.TemporaryDirectory() as tmp:
            lib = t69.native_library(Path(tmp))
            recs = t69.as_native(nrows)
            return [lib.batch(ct.byref(recs[k]), 1, 1, 2, alg, stock) == 1 for k in range(len(nrows))]
    finally:
        oqslib.OQS_SIG_free(alg)


def solve(*cs):
    s = z3.Solver()
    s.set('timeout', 60000)
    s.add(*cs)
    return str(s.check())


def qr(fr):
    return z3.Q(fr.numerator, fr.denominator)


def main():
    t0 = time.time()
    fd1 = load(T1060, 'r6_21')
    t69 = load(T1069, 't1069')
    require(t69.PSI == PSI and t69.Q == Q and t69.N == N, 'T1069 parameters')
    require(all(pow(r, N, Q) == Q - 1 for r in ROOTS) and len(set(ROOTS)) == N,
            'evaluation points are exactly the 512 roots of x^512+1')
    require(all(Q % d for d in range(2, int(Q ** 0.5) + 1)), 'q prime')
    require(all(b * INV[b] % Q == 1 for b in range(1, Q)), 'reciprocal table')

    rng = random.Random(SEED)
    keys, cases = [], []
    with oqs.Signature(SCHEME) as signer:
        for i in range(KEYS):
            pk = signer.generate_keypair()
            msg = hashlib.sha256(b'SIT-BIP-0304 FE-1 stand-in sighash' + i.to_bytes(4, 'big')).digest()
            sig = signer.sign(msg)
            require(signer.verify(msg, sig, pk), 'stock verify')
            row = t69.fixture(pk, msg, sig)
            E_pk = evals(key_from_pk(pk))
            com = eval_commitment(E_pk)
            require(com.hex() == row['eval'], 'wallet commitment: Vandermonde vs T1069 Horner')
            require(hashlib.sha256(pk).hexdigest() == row['coeff'], 'coefficient commitment')
            keys.append({'pk': pk, 'msg': msg, 'sig': sig, 'com': com, 'E': E_pk,
                         'op': bytes.fromhex(row['op']), 'coeff': bytes.fromhex(row['coeff']),
                         'zero_slots': len(row['zero_slots'])})

    def add(label, i, com, msg, sig, op, expect):
        cases.append({'label': label, 'i': i, 'com': com, 'msg': msg, 'sig': sig, 'op': op, 'expect': expect})

    reencode_ok = 0
    for i, k in enumerate(keys):
        op, com, msg, sig = k['op'], k['com'], k['msg'], k['sig']
        s1, n1 = unpack_signed(op[1:], S1_BOUND)
        tail = op[1 + n1:]
        reencode_ok += bytes([OP_TAG]) + encode_signed(s1) + tail == op
        require(fe1_verify(com, msg, sig, op) == k['E'], 'recovered evaluations equal committed key')
        add('honest', i, com, msg, sig, op, True)
        for _ in range(FLIPS):
            pos = rng.randrange(len(op) * 8)
            m = bytearray(op)
            m[pos // 8] ^= 1 << (7 - pos % 8)
            add('bit_flip', i, com, msg, sig, bytes(m), False)
        add('trailing_zero_byte', i, com, msg, sig, op + b'\x00', False)
        add('truncated', i, com, msg, sig, op[:-1], False)
        add('wrong_tag', i, com, msg, sig, bytes([OP_TAG ^ 1]) + op[1:], False)
        add('extra_tail_slot', i, com, msg, sig, op + b'\x00\x00', False)
        if 0 in s1:
            add('negative_zero', i, com, msg, sig,
                bytes([OP_TAG]) + encode_signed(s1, neg_zero_at=s1.index(0)) + tail, False)
        neg = [j for j, v in enumerate(s1) if v < 0]
        if neg:
            alias = list(s1)
            alias[neg[0]] += Q
            add('centered_alias_plus_q', i, com, msg, sig, bytes([OP_TAG]) + encode_signed(alias) + tail, False)
        add('changed_message', i, com, bytes([msg[0] ^ 1]) + msg[1:], sig, op, False)
        add('coefficient_digest_as_commitment', i, k['coeff'], msg, sig, op, False)
        add('flipped_commitment', i, bytes([com[0] ^ 1]) + com[1:], msg, sig, op, False)
        o = keys[(i + 1) % KEYS]
        add('cross_key_signature', i, com, o['msg'], o['sig'], op, False)
        add('cross_key_operand', i, com, o['msg'], o['sig'], o['op'], False)
    require(reencode_ok == KEYS, 'canonical encoder reproduces every honest operand')

    reasons, mismatches, aliases = {}, [], 0
    py_accept = []
    for c in cases:
        v = verdict(c['com'], c['msg'], c['sig'], c['op'])
        acc = v == 'accept'
        py_accept.append(acc)
        reasons.setdefault(c['label'], {})
        reasons[c['label']][v] = reasons[c['label']].get(v, 0) + 1
        if acc != c['expect']:
            mismatches.append((c['label'], c['i'], v))
        if acc and not c['expect']:
            aliases += 1
    require(not mismatches, 'normative verdicts ' + json.dumps(mismatches[:5]))

    nrows = [{'msg': c['msg'].hex(), 'sig': c['sig'].hex(), 'pk': keys[c['i']]['pk'].hex(),
              'coeff': keys[c['i']]['coeff'].hex(), 'eval': c['com'].hex(), 'op': c['op'].hex()} for c in cases]
    try:
        nat = native_results(t69, nrows)
        disagree = sum(a != b for a, b in zip(nat, py_accept))
        require(disagree == 0, 'python spec vs T1069 native C: %d disagreements' % disagree)
        native = {'cases': len(nat), 'disagreements': disagree, 'native_accepts': sum(nat)}
    except SystemExit:
        raise
    except Exception as e:  # noqa: BLE001 - report, do not hide
        native = {'unavailable': repr(e)[:200]}

    BLOCK, H, FLOOR = fd1.BLOCK_WU, fd1.H_FALCON, fd1.FLOOR_WU
    budget = F(12, 10) * H
    K = F(BLOCK) / budget
    require(math.ceil(K) == FLOOR, 'R6.5 Falcon constant drift')

    def input_wu(n):
        return (fd1.STRIPPED_INPUT_WU + 1 + fd1.cs_len(fd1.SIG_BYTES) + fd1.SIG_BYTES
                + fd1.cs_len(n) + n + 1 + fd1.SCRIPT_B + 1 + fd1.CONTROL_B)

    require(input_wu(FD1_FRAME) == FD1_INPUT_WU, 'FD-1 weight drift')
    op_floor = 1 + (N * 9 + 7) // 8
    w_floor = input_wu(op_floor)
    gate = t1069_gate()
    r_gate = max(gate['eval_over_stock_max'], gate['eval_over_coeff_max'])
    r_wb = F(w_floor) / K
    require(r_gate < r_wb and math.ceil(r_gate * K) <= w_floor, 'FE-1 must be weight-bound at the gate ratio')
    own_ops = sorted(len(k['op']) for k in keys)
    all_ops = own_ops + gate['op']
    w_ops = [input_wu(n) for n in all_ops]
    require(max(w_ops) < FD1_INPUT_WU, 'FE-1 must beat FD-1 on every measured operand')

    if T1032_DATA.exists():
        d = json.loads(T1032_DATA.read_text())['profiles']
        base = F(d['standard']['median_cpu_ns_per_payment'])
        extra = F(d['radix_stream32']['median_paired_extra_cpu_ns_per_payment'])
    else:
        base, extra = F(37813.6328125), F(1570.4453125)
    r_fd1 = (base + extra) / base
    coef_fd1 = F(FD1_INPUT_WU, FLOOR) - r_fd1
    coef_fe = F(w_floor, FLOOR) - r_gate
    lp_bound = F(BLOCK, FLOOR)
    require(coef_fd1 > 0 and coef_fe > 0 and lp_bound <= budget, 'mixed-block linear bound')

    a, b, c = z3.Ints('n_fd1 n_fe n_ref')
    x, y, kq = z3.Ints('x y k')
    r, w = z3.Real('r'), z3.Int('w')
    cap = [a >= 0, b >= 0, c >= 0, FD1_INPUT_WU * a + w_floor * b + FLOOR * c <= BLOCK]

    def load_expr(rfe):
        return z3.ToReal(a) * qr(r_fd1) + z3.ToReal(b) * rfe + z3.ToReal(c)

    zr = {
        'centered_alias': solve(x >= -S1_BOUND, x <= S1_BOUND, y >= -S1_BOUND, y <= S1_BOUND, x != y, x - y == Q * kq),
        'centered_alias_control_wider_range': solve(x >= -S1_BOUND, x <= S1_BOUND + 1, y >= -S1_BOUND,
                                                    y <= S1_BOUND + 1, x != y, x - y == Q * kq),
        'gate_ratio_exceeds_weight': solve(r >= 0, r <= qr(r_gate), w >= w_floor, r * qr(K) > z3.ToReal(w)),
        'weight_bound_control_above_limit': solve(r == qr(r_wb + F(1, 1000)), w == w_floor, r * qr(K) > z3.ToReal(w)),
        'mixed_block_over_budget': solve(*cap, load_expr(qr(r_gate)) > qr(budget)),
        'mixed_block_control_r_1p3': solve(*cap, load_expr(qr(F(13, 10))) > qr(budget)),
    }
    want = {'centered_alias': 'unsat', 'centered_alias_control_wider_range': 'sat',
            'gate_ratio_exceeds_weight': 'unsat', 'weight_bound_control_above_limit': 'sat',
            'mixed_block_over_budget': 'unsat', 'mixed_block_control_r_1p3': 'sat'}
    require(zr == want, 'z3 results ' + json.dumps(zr))

    med = statistics.median
    out = {
        'status': 'PASS',
        'rule': 'SIT-BIP-0304 FE-1: leaf 0xc4 commits SHA256(0xe1||pack14(NTT(h))); first disclosure 0xd1||s1||tail; valid iff stock Falcon accepts the committed key; 0xc2 unchanged',
        'leaf_version': hex(LEAF), 'psi': PSI,
        'imports': {'t1060_sha256': sha(T1060), 't1069_sha256': sha(T1069), 't1069_gate_source': gate['source'],
                    't1069_receipt_sha256': gate['receipt_sha256'], 'fd1_cpu_source': 'T1032'},
        'fixtures': {'keys': KEYS, 'cases': len(cases), 'operand_bytes_min_median_max': [own_ops[0], med(own_ops), own_ops[-1]],
                     'keys_with_zero_slots': sum(1 for k in keys if k['zero_slots'])},
        'normative_verdicts': reasons,
        'aliases_accepted': aliases,
        'native_differential_vs_t1069_c': native,
        'cpu_gate': {'eval_over_stock_max': round(float(gate['eval_over_stock_max']), 4),
                     'eval_over_stock_median': round(float(gate['eval_over_stock_median']), 4),
                     'eval_over_coeff_max': round(float(gate['eval_over_coeff_max']), 4),
                     'r_gate': round(float(r_gate), 4), 'r_star_0xc2': round(float(F(FD1_INPUT_WU - 1) / K), 5),
                     'weight_bound_up_to_ratio': round(float(r_wb), 4), 'cpu_charge_wu_at_gate': math.ceil(r_gate * K)},
        'pricing': {'K_wu_per_standard_check': round(float(K), 4), 'min_legal_operand_bytes': op_floor,
                    'min_legal_input_wu': w_floor, 'fd1_input_wu': FD1_INPUT_WU,
                    'fe1_input_wu_min_median_max': [min(w_ops), med(w_ops), max(w_ops)],
                    'saving_vs_fd1_wu_min_median_max': [FD1_INPUT_WU - max(w_ops), FD1_INPUT_WU - med(w_ops), FD1_INPUT_WU - min(w_ops)],
                    'saving_pct_at_median': round(100 * (FD1_INPUT_WU - med(w_ops)) / FD1_INPUT_WU, 2)},
        'block_bound': {'budget_1p2x': round(float(budget), 1), 'linear_bound_checks': round(float(lp_bound), 3),
                        'fd1_cpu_ratio': round(float(r_fd1), 4), 'slack_coef_fd1': round(float(coef_fd1), 4),
                        'slack_coef_fe1': round(float(coef_fe), 4)},
        'z3': zr,
        'elapsed_s': round(time.time() - t0, 2),
        'scope': 'Real liboqs Falcon-padded-512 keys/signatures; stand-in sighash; 34/33-byte script/control placeholders. CPU gate taken from the committed Turn 1069 native receipt (no new timing). Adversarial-key worst-case CPU, block replay, hardware-wallet signing and Bitcoin Core relay remain open.',
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))


if __name__ == '__main__':
    main()
