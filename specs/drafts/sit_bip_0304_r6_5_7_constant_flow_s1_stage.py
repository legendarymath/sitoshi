#!/usr/bin/env python3
'''SIT-BIP-0304 R6.5.7: make FE-1's s1 decode content-independent and keep C_FE = 1,602 WU.

0 consensus bytes. The FE-1 accept set, C_FE = 1,602 WU and K_FE = 3 are unchanged.

Background. Turns 1965 and 1970 showed that the bit-serial reference decoder runs about 4,600 ns slower on
distinct geometric 685 B operands, so 1,602 WU is unsafe for that decoder. Red-Team T1975 (0304-R656-F3) built a
64-bit-window count-leading-zeros decoder with the same accept set and measured it inside R6.5.6's mixed budget.

Normative text:
  R6.5.7-a Decoder obligation. A validating node MUST evaluate FE-1.2 V2 (canonical sign/low-7/unary coding of s1,
           |s1_i| <= 6144, zero padding) with per-coefficient work bounded by a constant that does not depend on the
           unary run length, and with no data-dependent branch inside the 512-coefficient loop. Errors are OR-ed and
           tested once after the loop. The reference is fe1b_decode_acc in the T1975 source (sha256 pinned in the
           report): a big-endian 64-bit window shifted by (pos & 7) holds 7 + 8 + 48 + 1 = 64 bits, and a sentinel at
           bit 14 of (w << 8) caps the run count at 49.
  R6.5.7-b Accept set unchanged. V2 rejects exactly when FE-1.2 unpack_signed rejects, with the same s1 and n1.
  R6.5.7-c Kernel scope. The decode kernel covers V2 and the range check on complete tail entries only. V1, V3,
           V4 (the tail must be consumed exactly, so its length is even and equals 2 x the number of zero slots) and
           V5 still run after it. A kernel accept is not an FE-1 accept.
  R6.5.7-d Price. C_FE = 1,602 WU iff the T1975 binding uplift max(2 x median, round max), over distinct pools of
           256 and 2,048 operands and against both the decoder's own and the reference even pool, is within
           U_mix(1,602) = 251.21 ns and integer Z3 over full mixed 4M-WU blocks is unsat. Otherwise (pre-registered)
           C_FE becomes T1975's c_required_mixed.cf.
  R6.5.7-e Bit-serial decoders. A decoder whose work grows with each unary bit needs the reference price reported
           by T1975 (at least 1,982 WU). Such a decoder is non-conforming for validating nodes at 1,602 WU.
  R6.5.7-f Freeze. The x86 FE-1 charge is frozen again. Only non-x86 T-304DS data whose binding uplift exceeds
           U_mix/2 may reopen it.

This script (1) checks the window arithmetic for every shift and run length, (2) compares the compiled kernel with
the normative Python unpack_signed (independent of the C reference used in T1975) on valid and mutated operands,
(3) shows kernel accepts that the full FE-1 verifier rejects at V4, and (4) reruns T1975 and prices its result.
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import random
import subprocess
import sys
import tempfile
import time
from fractions import Fraction as F
from pathlib import Path

import z3

T0 = time.monotonic()
ROOT = Path(__file__).resolve().parents[2]
DR = ROOT / 'specs' / 'drafts'
FE1P = DR / 'sit_bip_0304_falcon_evaluation_committed_key.py'
R656P = DR / 'sit_bip_0304_r6_5_6_mixed_block_freeze.py'
RTP = ROOT / 'implementation' / 'redteam' / 'sit_bip_0304_r656_f3_constant_flow_decoder_audit.py'
BLOCK = 4000000
C_FE, K_FE = 1602, 3
U_MIX_NS = 251.21
SEED = 0x6557
NL = chr(10)


def log(m):
    print('[r6.5.7 %6.2fs] %s' % (time.monotonic() - T0, m), file=sys.stderr, flush=True)


def require(c, m):
    if not c:
        print('FAIL: ' + m)
        sys.exit(1)


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def load(name, path):
    require(Path(path).exists(), 'missing %s' % path)
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


def window_lemma(kcap, rng):
    m64 = (1 << 64) - 1
    require(7 + 8 + kcap + 1 <= 64, 'coefficient plus shift exceeds the 64-bit window')
    cases = 0
    for s in range(8):
        for z in range(kcap + 2):
            for hdr in (0x00, 0x7f, 0x80, 0xff, rng.randrange(256), rng.randrange(256)):
                for _ in range(3):
                    bits = [rng.randrange(2) for _ in range(s)]
                    bits += [(hdr >> (7 - i)) & 1 for i in range(8)] + [0] * z + [1]
                    bits = bits[:64]
                    bits += [rng.randrange(2) for _ in range(64 - len(bits))]
                    word = int(''.join(str(b) for b in bits), 2)
                    w = (word << s) & m64
                    x = ((w << 8) & m64) | (1 << 14)
                    zc = 64 - x.bit_length()
                    require((w >> 56) == hdr, 'header misread at shift %d' % s)
                    require(zc == min(z, kcap + 1), 'run %d misread as %d at shift %d' % (z, zc, s))
                    cases += 1
    return cases


def oracle(fe, x):
    if len(x) < 1 or len(x) > 8192 or x[0] != fe.OP_TAG:
        return None
    try:
        vals, n1 = fe.unpack_signed(x[1:], fe.S1_BOUND)
    except fe.Reject:
        return None
    tail = x[1 + n1:]
    acc = sum(vals)
    for j in range(0, len(tail) - 1, 2):
        v = int.from_bytes(tail[j:j + 2], 'big')
        if v >= fe.Q:
            return None
        acc += v
    return n1, acc


def conformance(fe, kdec, rng):
    n, bound, q = fe.N, fe.S1_BOUND, fe.Q

    def vec(kind):
        if kind == 'small':
            return [rng.randint(-200, 200) for _ in range(n)]
        if kind == 'zeros':
            return [0] * n
        if kind == 'max':
            return [rng.choice((-bound, bound)) for _ in range(n)]
        if kind == 'near':
            return [rng.choice((-1, 1)) * rng.randint(bound - 300, bound) if rng.random() < 0.5 else 0 for _ in range(n)]
        return [rng.choice((-1, 1)) * min(bound, int(rng.expovariate(1 / 900.0))) for _ in range(n)]

    def tail(k):
        return b''.join(rng.randrange(q).to_bytes(2, 'big') for _ in range(k))

    def op_of(v, t, nz=None):
        return bytes([fe.OP_TAG]) + fe.encode_signed(v, neg_zero_at=nz) + t

    stats = {'inputs': 0, 'oracle_accept': 0, 'oracle_reject': 0, 'mismatch': 0,
             'odd_tail_kernel_accepts': 0, 'max_len': 0}
    mism = []

    def check(x):
        o = oracle(fe, x)
        r, acc = kdec(x)
        stats['inputs'] += 1
        stats['max_len'] = max(stats['max_len'], len(x))
        stats['oracle_accept' if o is not None else 'oracle_reject'] += 1
        bad = ((r >= 0) != (o is not None)) or (o is not None and (r != o[0] or acc != o[1]))
        if bad:
            stats['mismatch'] += 1
            if len(mism) < 5:
                mism.append({'len': len(x), 'kernel': r, 'oracle': o})
        if r >= 0 and (len(x) - 1 - r) % 2 == 1:
            stats['odd_tail_kernel_accepts'] += 1
        return o

    for kind in ('small', 'zeros', 'max', 'near', 'geo'):
        for k in (0, 1, 4, 9):
            for _ in range(6):
                v, t = vec(kind), tail(k)
                op = op_of(v, t)
                require(check(op) is not None, 'valid %s operand rejected by oracle' % kind)
                L = len(op)
                muts = []
                for _ in range(3):
                    b = bytearray(op)
                    for _ in range(rng.randint(1, 3)):
                        p = rng.randrange(8, L * 8)
                        b[p >> 3] ^= 1 << (7 - (p & 7))
                    muts.append(bytes(b))
                muts.append(op[:L - rng.randint(1, min(8, L - 1))])
                muts.append(op + bytes(rng.randrange(256) for _ in range(rng.randint(1, 5))))
                muts.append(op + bytes([1]))
                muts.append(bytes([fe.OP_TAG ^ 1]) + op[1:])
                zs = [i for i, x in enumerate(v) if x == 0]
                if zs:
                    muts.append(op_of(v, t, nz=zs[rng.randrange(len(zs))]))
                j = rng.randrange(n)
                w = list(v)
                w[j] = bound + 1
                muts.append(op_of(w, t))
                w = list(v)
                w[j] = -(bound // 128 + 1) * 128
                muts.append(op_of(w, t))
                if k:
                    muts.append(op[:L - len(t)] + bytes([0xff, 0xff]) + t[2:])
                enc = fe.encode_signed(v)
                used = sum(9 + abs(x) // 128 for x in v)
                if len(enc) * 8 > used:
                    e = bytearray(enc)
                    e[-1] |= 1
                    muts.append(bytes([fe.OP_TAG]) + bytes(e) + t)
                for x in muts:
                    check(x)
    return stats, mism


def kernel_vs_validator(fe, kdec, rng):
    n = fe.N
    while True:
        s2 = [rng.randint(-100, 100) for _ in range(n)]
        if all(fe.evals(s2)):
            break
    sig = bytes([fe.SIG_HDR]) + bytes(rng.randrange(256) for _ in range(40)) + fe.encode_signed(s2)
    require(len(sig) <= 666, 'stand-in signature too long')
    sig = sig + bytes(666 - len(sig))
    s1 = [rng.randint(-100, 100) for _ in range(n)]
    base = bytes([fe.OP_TAG]) + fe.encode_signed(s1)
    com = bytes(32)
    msg = b'sit-bip-0304 r6.5.7 kernel scope'
    out = {}
    for name, t in (('empty', b''), ('odd1', bytes([0])), ('pair', bytes([0, 1])), ('odd3', bytes([0, 1, 2]))):
        op = base + t
        r, _ = kdec(op)
        try:
            fe.fe1_verify(com, msg, sig, op)
            why = 'ACCEPT'
        except fe.Reject as ex:
            why = str(ex)
        out[name] = {'kernel_n1': r, 'fe1_verify': why}
    require(all(v['kernel_n1'] >= 0 for v in out.values()), 'kernel rejected a scope fixture: %s' % out)
    require(out['empty']['fe1_verify'] == 'commitment', 'empty-tail fixture should reach V5: %s' % out)
    for name in ('odd1', 'pair', 'odd3'):
        require(out[name]['fe1_verify'] == 'tail_trailing', 'V4 did not reject %s: %s' % (name, out))
    return out


def rerun_t1975():
    p = subprocess.run([sys.executable, str(RTP)], cwd=str(ROOT), capture_output=True, text=True, timeout=200)
    require(p.returncode == 0, 'T1975 rerun failed: ' + p.stdout[-600:] + p.stderr[-600:])
    out = p.stdout
    i = out.rfind('PASS: 0304-R656-F3')
    j = out.find('{')
    require(0 <= j < i, 'T1975 report not found')
    return json.loads(out[j:i]), out[i:].strip()


def main():
    rng = random.Random(SEED)
    fe = load('fe1_r657', FE1P)
    r656 = load('r656_r657', R656P)
    rt = load('rt656f3_r657', RTP)
    require((fe.N, fe.Q, fe.S1_BOUND, fe.OP_TAG) == (512, 12289, 6144, 0xd1), 'FE-1 constants moved')
    require(r656.C_FE == C_FE and r656.K_FE == K_FE, 'R6.5.6 constants moved')
    require(rt.C_NEW == C_FE and 'fe1b_decode_acc' in rt.BL_SRC, 'T1975 kernel missing')
    kcap = fe.S1_BOUND // 128
    anch = F(r656.ANCHOR)
    u1602 = r656.u_mix(C_FE)
    u_ns = float(u1602 * anch)
    require(abs(u_ns - U_MIX_NS) < 0.01, 'U_mix(1602) %.3f ns moved' % u_ns)

    cases = window_lemma(kcap, rng)
    log('window lemma: %d cases, 8 shifts x runs 0..%d' % (cases, kcap + 1))

    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp) / 'k.c', Path(tmp) / 'k.so'
        src.write_text('#include <stdint.h>' + NL + '#include <stddef.h>' + NL + rt.BL_SRC)
        subprocess.run(['gcc', '-O2', '-std=c99', '-fPIC', '-shared', str(src), '-o', str(so)], check=True)
        lib = ct.CDLL(str(so))
        lib.fe1b_decode_acc.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_int, ct.c_int, ct.c_int,
                                        ct.POINTER(ct.c_longlong)]
        lib.fe1b_decode_acc.restype = ct.c_int
        acc = ct.c_longlong(0)

        def kdec(x):
            acc.value = 0
            r = lib.fe1b_decode_acc(x, len(x), fe.S1_BOUND, fe.Q, fe.N, ct.byref(acc))
            return r, acc.value

        stats, mism = conformance(fe, kdec, rng)
        require(stats['mismatch'] == 0, 'kernel differs from unpack_signed: %s' % mism)
        require(stats['oracle_accept'] >= 300 and stats['oracle_reject'] >= 600, 'corpus too one-sided %s' % stats)
        log('conformance vs Python unpack_signed: %s' % stats)
        scope = kernel_vs_validator(fe, kdec, rng)
        log('kernel scope: %s' % scope)

    rep, rt_line = rerun_t1975()
    log('T1975 rerun: ' + rt_line[:200])
    require(abs(float(rep['u_mix_1602_ns']) - U_MIX_NS) < 0.01, 'T1975 u_mix differs')
    require(rep['equivalence']['mismatch'] == 0, 'T1975 equivalence mismatch')
    cf_bind = float(rep['bind_ns']['cf'])
    ref_bind = float(rep['bind_ns']['ref'])

    def fr(x):
        return F(str(round(x, 3))) / anch

    U_cf, U_ref = fr(cf_bind), fr(ref_bind)
    c_ref = r656.ceil_frac((r656.STAR + U_ref) / r656.ALPHA_PUB)
    zr = {
        'cf_at_1602': r656.z3_exceeds(C_FE, U_cf, BLOCK)[0],
        'ref_at_1602': r656.z3_exceeds(C_FE, U_ref, BLOCK)[0],
        'ref_at_c_ref': r656.z3_exceeds(c_ref, U_ref, BLOCK)[0],
        'ref_at_c_ref_minus_1': r656.z3_exceeds(c_ref - 1, U_ref, BLOCK)[0],
    }
    require(zr['cf_at_1602'] == ('unsat' if U_cf <= u1602 else 'sat'), 'z3 disagrees with u_mix (cf) %s' % zr)
    require(zr['ref_at_1602'] == ('unsat' if U_ref <= u1602 else 'sat'), 'z3 disagrees with u_mix (ref) %s' % zr)
    require(zr['ref_at_c_ref'] == 'unsat', 'z3 overrun at reference price %s' % zr)
    keep = (str(rep['verdict']).startswith('CONSTANT_FLOW_DECODER_KEEPS_1602') and U_cf <= u1602
            and zr['cf_at_1602'] == 'unsat')
    c_final = C_FE if keep else max(int(rep['c_required_mixed']['cf']), C_FE)
    verdict = 'KEEP_1602_WITH_CONSTANT_FLOW_DECODER' if keep else 'FALLBACK_REPRICE_%d' % c_final
    runtime = time.monotonic() - T0
    require(runtime < 230, 'runtime %.1f s' % runtime)
    report = {
        'rule': 'SIT-BIP-0304 R6.5.7 constant-flow s1 decode obligation; 0 consensus bytes',
        'source_sha256': sha(__file__), 'fe1_sha256': sha(FE1P), 'r6_5_6_sha256': sha(R656P),
        't1975_sha256': sha(RTP),
        'appendix_a_kernel_sha256': hashlib.sha256(rt.BL_SRC.encode()).hexdigest(),
        'window_lemma_cases': cases,
        'conformance_vs_unpack_signed': stats,
        'kernel_scope_vs_fe1_verify': scope,
        't1975_rerun': {'verdict': rep['verdict'], 'bind_ns': rep['bind_ns'],
                        'c_required_mixed': rep['c_required_mixed'], 'equivalence': rep['equivalence'],
                        'cf_uplift_vs_own_even_ns': rep.get('cf_uplift_vs_own_even_ns'),
                        'cf_cost_vs_ref_even_ns': rep.get('cf_cost_vs_ref_even_ns'),
                        'alpha_fu_per_byte': rep.get('alpha_fu_per_byte'), 'host': rep.get('host')},
        'u_mix_1602_ns': round(u_ns, 3),
        'cf_headroom_x': round(u_ns / cf_bind, 2) if cf_bind > 0 else None,
        'reference_decoder_price_wu': c_ref,
        'z3': zr, 'z3_version': z3.get_version_string(),
        'c_fe_wu': c_final, 'k_fe': K_FE,
        'verdict': verdict,
        'scope': ('One x86 host. The kernel covers V2 and tail-entry range only; V4 exact tail consumption and V5 '
                  'stay normative. Non-x86 decode uplift remains with bounty T-304DS.'),
        'status': 'PASS', 'runtime_s': round(runtime, 2),
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS: R6.5.7 | window %d cases | conformance %d inputs 0 mismatch (%d odd-tail kernel accepts) | V4 rejects odd tails | '
          'cf bind %.1f ns vs U_mix %.2f | ref price %d WU | C_FE %d | %s | %.1f s' % (
              cases, stats['inputs'], stats['odd_tail_kernel_accepts'], cf_bind, u_ns, c_ref, c_final, verdict, runtime))


if __name__ == '__main__':
    main()
