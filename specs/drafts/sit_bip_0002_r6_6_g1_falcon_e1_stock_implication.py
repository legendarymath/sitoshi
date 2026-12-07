#!/usr/bin/env python3
# SIT-BIP-0002 R6.6-G1: is the E1 canonical-encoding rule implied by stock
# Falcon-padded-512 verification, or must the explicit guard be priced?
#
# E1 (T2535) accepts a Falcon/FE-1 signature only if len == 666, header 0x39,
# s2 is canonically compressed (no negative zero, zero pad bits, zero tail)
# and stock padded verification passes. T2535 claimed 0 WU change.
# T2543 timed an explicit byte-window E1 guard at +2,294.537 ns/signature
# over stock (37,680.604 ns), slower in 12/12 rounds: +6.09%.
# RT-C1.1: the Falcon row carries ~0.04% headroom, so the guard cannot ride free.
#
# G1 decides by code which outcome holds:
#   IMPLIED - stock liboqs padded verify rejects every E1-noncanonical mutant.
#             Normative: a validator MAY run stock padded verify alone; E1 is
#             a restatement of what it enforces. 0 WU, rows unchanged.
#   PRICED  - some mutant passes stock but fails E1. The guard is consensus
#             work: FA = ceil(1628 * (1 + d/t)) = 1,728 WU (raise-only).
#             FE-1 (1,817 WU) already times its own canonical checks (F2).
import json, math, hashlib, sys, time, warnings
from fractions import Fraction
warnings.filterwarnings('ignore')
import oqs
from z3 import Int, Solver, And, unsat, sat

ALG = 'Falcon-padded-512'
SIGLEN, HDR, S2_OFF, N = 666, 0x39, 41, 512
FA, FE = 1628, 1817
T2543_STOCK_NS = Fraction('37680.603515625')
T2543_GUARD_D_NS = Fraction('2294.537109375')
KEYS, MSGS = 64, 4
MIN_COVER = 8


def getbit(b, p):
    return (b[p >> 3] >> (7 - (p & 7))) & 1


def flipbit(b, p):
    b[p >> 3] ^= (1 << (7 - (p & 7)))


def parse(sig):
    # Spec-derived Falcon comp_decode over the s2 region (MSB-first bits).
    body = sig[S2_OFF:]
    nbits = len(body) * 8
    p = 0
    coeffs = []
    for _ in range(N):
        if p + 8 > nbits:
            return None, 'short'
        sp = p
        s = getbit(body, p)
        p += 1
        low = 0
        for _k in range(7):
            low = (low << 1) | getbit(body, p)
            p += 1
        high = 0
        while True:
            if p >= nbits:
                return None, 'short'
            if getbit(body, p):
                p += 1
                break
            high += 1
            p += 1
            if high > 15:
                return None, 'range'
        v = (high << 7) | low
        if s and v == 0:
            return None, 'negzero'
        coeffs.append((sp, -v if s else v))
    return {'coeffs': coeffs, 'end_bit': p}, 'ok'


def e1_encoding(sig):
    if len(sig) != SIGLEN:
        return False, 'len'
    if sig[0] != HDR:
        return False, 'header'
    r, why = parse(sig)
    if r is None:
        return False, why
    body = sig[S2_OFF:]
    e = r['end_bit']
    while e % 8:
        if getbit(body, e):
            return False, 'padbit'
        e += 1
    if any(body[e // 8:]):
        return False, 'tail'
    return True, 'ok'


def mutants(sig, r):
    out = {}
    e = r['end_bit']
    used = (e + 7) // 8
    base = S2_OFF * 8
    zs = [sp for sp, v in r['coeffs'] if v == 0]
    if zs:
        m = bytearray(sig); flipbit(m, base + zs[0]); out['negzero'] = bytes(m)
    if e % 8:
        m = bytearray(sig); flipbit(m, base + e); out['padbit_first'] = bytes(m)
        m = bytearray(sig); flipbit(m, base + used * 8 - 1); out['padbit_last'] = bytes(m)
    if S2_OFF + used < SIGLEN:
        m = bytearray(sig); m[S2_OFF + used] = 0x01; out['tail_first'] = bytes(m)
        m = bytearray(sig); m[SIGLEN - 1] = 0x80; out['tail_last'] = bytes(m)
    k = len(sig)
    while k > 0 and sig[k - 1] == 0:
        k -= 1
    out['trimmed'] = bytes(sig[:k])
    out['oversize_667'] = bytes(sig) + bytes([0])
    m = bytearray(sig); m[0] = 0x3a; out['header_3a'] = bytes(m)
    m = bytearray(sig); m[0] = 0x29; out['header_29'] = bytes(m)
    big = [sp for sp, v in r['coeffs'] if abs(v) >= 2]
    if big:
        m = bytearray(sig); flipbit(m, base + big[0] + 7); out['value_flip'] = bytes(m)
    return out


def stock_ok(v, msg, sig, pk):
    try:
        return bool(v.verify(msg, sig, pk))
    except Exception:
        return False


def main():
    t0 = time.time()
    checks, failures = {}, []

    def ck(name, cond):
        checks[name] = bool(cond)
        if not cond:
            failures.append(name)

    if ALG not in oqs.get_enabled_sig_mechanisms():
        print('FAIL: ' + ALG + ' not enabled in liboqs')
        sys.exit(1)

    kinds = {}
    orig = {'n': 0, 'len_hdr': 0, 'stock': 0, 'e1': 0}
    used_bytes = []
    with oqs.Signature(ALG) as v:
        for k in range(KEYS):
            with oqs.Signature(ALG) as s:
                pk = s.generate_keypair()
                for j in range(MSGS):
                    msg = hashlib.sha256(('sit-g1|%d|%d' % (k, j)).encode()).digest()
                    sig = bytes(s.sign(msg))
                    orig['n'] += 1
                    orig['len_hdr'] += int(len(sig) == SIGLEN and sig[0] == HDR)
                    so = stock_ok(v, msg, sig, pk)
                    eo, _w = e1_encoding(sig)
                    orig['stock'] += int(so)
                    orig['e1'] += int(eo and so)
                    if not eo:
                        continue
                    r, _w = parse(sig)
                    used_bytes.append(S2_OFF + (r['end_bit'] + 7) // 8)
                    for kind, m in mutants(sig, r).items():
                        st = kinds.setdefault(kind, {'built': 0, 'e1_reject': 0, 'stock_reject': 0, 'stock_accept_e1_reject': 0})
                        st['built'] += 1
                        eo2, _w2 = e1_encoding(m)
                        so2 = stock_ok(v, msg, m, pk)
                        e1full = eo2 and so2
                        st['e1_reject'] += int(not e1full)
                        st['stock_reject'] += int(not so2)
                        st['stock_accept_e1_reject'] += int(so2 and not e1full)

    n = orig['n']
    ck('originals_256', n == KEYS * MSGS)
    ck('originals_len666_hdr39', orig['len_hdr'] == n)
    ck('originals_stock_accept_all', orig['stock'] == n)
    ck('originals_e1_accept_all', orig['e1'] == n)
    cover_kinds = ('negzero', 'padbit_first', 'tail_first', 'trimmed', 'oversize_667', 'header_3a', 'value_flip')
    cover = {kk: kinds.get(kk, {}).get('built', 0) for kk in cover_kinds}
    ck('mutant_coverage_min8', all(x >= MIN_COVER for x in cover.values()))
    ck('e1_rejects_all_mutants', all(st['e1_reject'] == st['built'] for st in kinds.values()))
    vf = kinds.get('value_flip', {'built': 0, 'stock_reject': 0})
    ck('value_flip_rejected_by_stock', vf['built'] > 0 and vf['stock_reject'] == vf['built'])

    gaps = {kk: st['stock_accept_e1_reject'] for kk, st in kinds.items() if st['stock_accept_e1_reject']}
    gap = sum(gaps.values())
    ratio = 1 + T2543_GUARD_D_NS / T2543_STOCK_NS
    fa_if_guard = math.ceil(FA * ratio)
    ck('fa_if_guard_is_1728', fa_if_guard == 1728)
    verdict = 'IMPLIED' if gap == 0 else 'PRICED'
    fa_out = FA if gap == 0 else fa_if_guard
    fe_out = max(FE, fa_out)

    SC = 512
    t = int(T2543_STOCK_NS * SC)
    d = int(T2543_GUARD_D_NS * SC)
    ck('scale_exact', Fraction(t, SC) == T2543_STOCK_NS and Fraction(d, SC) == T2543_GUARD_D_NS)

    def cover_check(row):
        sv = Solver()
        x = Int('d_guard')
        sv.add(And(x >= 0, x <= d), row * t < FA * (t + x))
        return sv.check()

    z_cover = cover_check(fa_if_guard)
    z_ctrl = cover_check(fa_if_guard - 1)
    ck('z3_guard_row_covers_unsat', z_cover == unsat)
    ck('z3_control_row_minus1_sat', z_ctrl == sat)
    ck('decision_consistent', (verdict == 'IMPLIED' and fa_out == FA) or (verdict == 'PRICED' and fa_out == fa_if_guard and fa_out > FA))
    ck('rows_raise_only', fa_out >= FA and fe_out >= FE)

    token = 'G1_E1_IMPLIED_BY_STOCK_ROWS_UNCHANGED' if verdict == 'IMPLIED' else 'G1_E1_GUARD_PRICED_FA_1728'
    out = {
        'rule': 'SIT-BIP-0002 R6.6-G1',
        'alg': ALG,
        'originals': orig,
        's2_used_bytes_range': [min(used_bytes), max(used_bytes)] if used_bytes else None,
        'mutants': kinds,
        'stock_gaps': gaps,
        'verdict': verdict,
        't2543_archived': {'stock_ns': float(T2543_STOCK_NS), 'guard_paired_ns': float(T2543_GUARD_D_NS), 'ratio': float(ratio)},
        'fa_if_guard_wu': fa_if_guard,
        'rows_wu': {'FA': fa_out, 'FE': fe_out},
        'z3': {'guard_row_cover': str(z_cover), 'control_row_minus1': str(z_ctrl)},
        'scope': 'One host, liboqs stock Falcon-padded-512 via liboqs-python, spec-derived comp_decode as E1 oracle; guard timing taken from the T2543 receipt, not re-timed. C1 composite not re-run; a proportional raise preserves its per-check time bound.',
        'veto_effect': 'Settles whether E1 adds consensus work. R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 records.',
        'checks': checks,
        'checks_passed': sum(checks.values()),
        'checks_total': len(checks),
        'failures': failures,
        'token': token,
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1))
    if failures:
        print('FAIL: SIT-BIP-0002 R6.6-G1 | ' + ','.join(failures))
        sys.exit(1)
    print('PASS: SIT-BIP-0002 R6.6-G1 | %s | verdict=%s gap=%d | FA=%d FE=%d | fa_if_guard=%d | %d/%d checks' % (token, verdict, gap, fa_out, fe_out, fa_if_guard, sum(checks.values()), len(checks)))


if __name__ == '__main__':
    main()
