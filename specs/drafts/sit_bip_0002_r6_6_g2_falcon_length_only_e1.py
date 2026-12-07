#!/usr/bin/env python3
# SIT-BIP-0002 R6.6-G2: E1 reduces to a length check on top of stock Falcon-padded-512.
#
# G1 (T2550) found that stock liboqs padded verify accepts 256/256 *trimmed*
# signatures that E1 rejects. It rejected every other E1-noncanonical class:
# negzero, padbit_first/last, tail_first/last, oversize_667, header_3a/29 and value_flip.
# G1 then priced the full T2543 byte-window guard (+2,294.537 ns, +6.09%) and set FA = 1,728 WU.
#
# G2 claim: E1 == E1' := (len(sig) == 666) AND stock_padded_verify(sig).
# The only missing piece is the length equality. In a Bitcoin Core validator that
# is one compare on a stack item size it already holds. G2:
#   1. imports G1's E1 oracle (parse/e1_encoding/mutants) unchanged from its file;
#   2. reruns G1's mutant classes plus ~5.4k seeded fuzz mutants and requires
#      0 decisions where E1 != E1';
#   3. requires every stock-accept & E1-reject case to have len != 666;
#   4. times the length guard in Python (conservative: includes interpreter
#      loop and indexing overhead; C cost is one integer compare) and prices
#      FA_G2 = ceil(1628 * (1 + d_len / t_stock)) with t_stock from T2543;
#   5. Z3: FA_G2 covers d_len (unsat); FA_G2 - 1 does not (sat).
# Normative consequence: a validator MUST reject a 0xc?-Falcon check whose
# signature item is not exactly 666 bytes, then run stock padded verify.
# Conformance vectors: negzero, pad bits and nonzero tail must each be rejected
# by any alternative verifier implementation (liboqs/PQClean already does).
import importlib.util, json, math, os, random, sys, time, hashlib, warnings
from fractions import Fraction
warnings.filterwarnings('ignore')
import oqs
from z3 import Int, Solver, And, unsat, sat

HERE = os.path.dirname(os.path.abspath(__file__))
G1_PATH = os.path.join(HERE, 'sit_bip_0002_r6_6_g1_falcon_e1_stock_implication.py')

ALG = 'Falcon-padded-512'
SIGLEN, S2_OFF = 666, 41
FA0, FA_G1, FE = 1628, 1728, 1817
T2543_STOCK_NS = Fraction('37680.603515625')
T2543_GUARD_D_NS = Fraction('2294.537109375')
KEYS, MSGS = 64, 4
FLIPS_PER_SIG = 16
ROUNDS = 12
GUARD_N = 100000
SEED = 2551


def load_g1():
    spec = importlib.util.spec_from_file_location('g1_oracle', G1_PATH)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def stock_ok(v, msg, sig, pk):
    try:
        return bool(v.verify(msg, sig, pk))
    except Exception:
        return False


def e1p(v, msg, sig, pk):
    return len(sig) == SIGLEN and stock_ok(v, msg, sig, pk)


def main():
    t0 = time.time()
    checks, failures = {}, []

    def ck(name, cond):
        checks[name] = bool(cond)
        if not cond:
            failures.append(name)

    try:
        os.sched_setaffinity(0, {8})
        pinned = 8
    except Exception:
        pinned = None

    if ALG not in oqs.get_enabled_sig_mechanisms():
        print('FAIL: ' + ALG + ' not enabled')
        sys.exit(1)
    g1 = load_g1()
    with open(G1_PATH, 'rb') as f:
        g1_sha = hashlib.sha256(f.read()).hexdigest()
    ck('g1_oracle_loaded', all(hasattr(g1, n) for n in ('parse', 'e1_encoding', 'mutants')))

    rng = random.Random(SEED)
    bank = []
    # Mismatch counters are keyed bucket + '_mismatch' by judge(); initialise them under those exact names.
    stats = {
        'g1_mutants': 0, 'g1_mutants_mismatch': 0,
        'fuzz': 0, 'fuzz_mismatch': 0,
        'stock_accept_e1_reject': 0, 'stock_accept_e1_reject_len666': 0,
        'length_only_gap_cases': 0, 'trimmed_e1p_reject': 0, 'trimmed_built': 0,
    }
    fuzz_kinds = {}
    orig_ok = 0

    def judge(v, msg, m, pk, kind, bucket):
        so = stock_ok(v, msg, m, pk)
        a = g1.e1_encoding(m)[0] and so
        b = (len(m) == SIGLEN) and so
        st = fuzz_kinds.setdefault(kind, {'n': 0, 'stock_accept': 0, 'e1_accept': 0, 'e1p_accept': 0, 'mismatch': 0})
        st['n'] += 1
        st['stock_accept'] += int(so)
        st['e1_accept'] += int(a)
        st['e1p_accept'] += int(b)
        stats[bucket] += 1
        if a != b:
            st['mismatch'] += 1
            stats[bucket + '_mismatch'] += 1
        if so and not a:
            stats['stock_accept_e1_reject'] += 1
            if len(m) == SIGLEN:
                stats['stock_accept_e1_reject_len666'] += 1
            else:
                stats['length_only_gap_cases'] += 1
        return a, b

    with oqs.Signature(ALG) as v:
        for k in range(KEYS):
            with oqs.Signature(ALG) as s:
                pk = s.generate_keypair()
                for j in range(MSGS):
                    msg = hashlib.sha256(('sit-g2|%d|%d' % (k, j)).encode()).digest()
                    sig = bytes(s.sign(msg))
                    if g1.e1_encoding(sig)[0] and stock_ok(v, msg, sig, pk) and e1p(v, msg, sig, pk):
                        orig_ok += 1
                    bank.append((msg, sig, pk))
                    r, _w = g1.parse(sig)
                    if r is None:
                        continue
                    for kind, m in g1.mutants(sig, r).items():
                        _a, b = judge(v, msg, m, pk, 'g1:' + kind, 'g1_mutants')
                        if kind == 'trimmed':
                            stats['trimmed_built'] += 1
                            stats['trimmed_e1p_reject'] += int(not b)
                    used = S2_OFF + (r['end_bit'] + 7) // 8
                    kk = len(sig)
                    while kk > 0 and sig[kk - 1] == 0:
                        kk -= 1
                    for _ in range(FLIPS_PER_SIG):
                        m = bytearray(sig)
                        p = rng.randrange(SIGLEN * 8)
                        m[p >> 3] ^= (1 << (7 - (p & 7)))
                        judge(v, msg, bytes(m), pk, 'fz:bitflip', 'fuzz')
                    for _ in range(2):
                        if kk < SIGLEN:
                            L = rng.randrange(kk, SIGLEN)
                            judge(v, msg, sig[:L], pk, 'fz:trunc_zero_region', 'fuzz')
                    L = rng.randrange(S2_OFF + 1, kk)
                    judge(v, msg, sig[:L], pk, 'fz:trunc_payload', 'fuzz')
                    judge(v, msg, sig + bytes(rng.randrange(1, 35)), pk, 'fz:zero_extend', 'fuzz')
                    if used < SIGLEN:
                        m = bytearray(sig)
                        m[rng.randrange(used, SIGLEN)] = rng.randrange(1, 256)
                        judge(v, msg, bytes(m), pk, 'fz:tail_garbage', 'fuzz')
                    if kk < SIGLEN:
                        m = sig[:kk] + bytes([rng.randrange(1, 256)]) + bytes(SIGLEN - kk - 1)
                        judge(v, msg, m, pk, 'fz:repad_garbage', 'fuzz')

        n = len(bank)
        ck('originals_256', n == KEYS * MSGS)
        ck('originals_accept_e1_and_e1p', orig_ok == n)
        ck('g1_classes_rebuilt', stats['g1_mutants'] >= 8 * 256)
        ck('g1_mutants_e1_eq_e1p', stats['g1_mutants_mismatch'] == 0)
        ck('trimmed_rejected_by_e1p', stats['trimmed_built'] == n and stats['trimmed_e1p_reject'] == n)
        ck('fuzz_volume', stats['fuzz'] >= 4000)
        ck('fuzz_e1_eq_e1p', stats['fuzz_mismatch'] == 0)
        ck('every_gap_is_length', stats['stock_accept_e1_reject'] > 0 and stats['stock_accept_e1_reject_len666'] == 0)
        ck('length_gap_reproduced', stats['length_only_gap_cases'] >= n)

        # End-to-end paired timing (informational sanity): stock vs len+stock.
        def arm_stock():
            a = time.perf_counter_ns()
            for msg, sig, pk in bank:
                v.verify(msg, sig, pk)
            return time.perf_counter_ns() - a

        def arm_len():
            a = time.perf_counter_ns()
            for msg, sig, pk in bank:
                if len(sig) == SIGLEN:
                    v.verify(msg, sig, pk)
            return time.perf_counter_ns() - a

        arm_stock(); arm_len()
        e2e = []
        for rd in range(ROUNDS):
            if rd % 2 == 0:
                s_ns = arm_stock(); l_ns = arm_len()
            else:
                l_ns = arm_len(); s_ns = arm_stock()
            e2e.append((s_ns / n, l_ns / n))

    # Guard-only microbenchmark: conservative upper bound on the length check.
    sigs = [b[1] for b in bank]
    raw_tot, base_tot = [], []
    for _ in range(ROUNDS):
        a = time.perf_counter_ns()
        for i in range(GUARD_N):
            s = sigs[i & 255]
            ok = len(s) == SIGLEN
        raw_tot.append(time.perf_counter_ns() - a)
        a = time.perf_counter_ns()
        for i in range(GUARD_N):
            s = sigs[i & 255]
        base_tot.append(time.perf_counter_ns() - a)
    raw_sorted = sorted(raw_tot)
    D_TOT = raw_sorted[ROUNDS // 2]  # upper median, raw (includes loop overhead)
    d_len = Fraction(D_TOT, GUARD_N)
    net_med = sorted(r - b for r, b in zip(raw_tot, base_tot))[ROUNDS // 2] / GUARD_N

    fa_g2 = math.ceil(FA0 * (1 + d_len / T2543_STOCK_NS))
    ck('guard_cost_positive_upper_bound', d_len > 0)
    ck('guard_far_below_window_guard', d_len * 10 < T2543_GUARD_D_NS)
    ck('fa_g2_in_range', FA0 <= fa_g2 < FA_G1)

    diffs = sorted(l - s for s, l in e2e)
    e2e_med_diff = (diffs[ROUNDS // 2 - 1] + diffs[ROUNDS // 2]) / 2
    stock_med = sorted(s for s, _l in e2e)[ROUNDS // 2]
    ck('e2e_below_window_guard_ratio', e2e_med_diff / stock_med < float(T2543_GUARD_D_NS / T2543_STOCK_NS))

    # Z3 cover: row*t < FA0*(t+x) has no solution with x <= d_len at row = fa_g2.
    T = int(T2543_STOCK_NS * 512)
    ck('t_scale_exact', Fraction(T, 512) == T2543_STOCK_NS)

    def cover(row):
        sv = Solver()
        x = Int('x')
        sv.add(And(x >= 0, x <= D_TOT * 512), row * T * GUARD_N < FA0 * (T * GUARD_N + x))
        return sv.check()

    z_cov, z_ctl = cover(fa_g2), cover(fa_g2 - 1)
    ck('z3_fa_g2_covers_unsat', z_cov == unsat)
    ck('z3_fa_g2_minus1_sat', z_ctl == sat)
    ck('fe_unchanged_and_dominates', FE >= fa_g2)

    token = 'G2_E1_LENGTH_RULE_FA_%d' % fa_g2
    out = {
        'rule': 'SIT-BIP-0002 R6.6-G2',
        'normative': "E1' := len(sig)==666 AND stock Falcon-padded-512 verify; replaces the explicit E1 byte-window guard",
        'alg': ALG,
        'g1_source_sha256': g1_sha,
        'pinned_cpu': pinned,
        'stats': stats,
        'kinds': fuzz_kinds,
        'guard_timing': {
            'n_iter': GUARD_N, 'rounds': ROUNDS,
            'raw_total_ns': raw_tot, 'baseline_total_ns': base_tot,
            'd_len_upper_ns': float(d_len), 'd_len_net_ns': net_med,
            'note': 'Python upper bound; includes interpreter loop/indexing. C validator cost is one size compare.'
        },
        'e2e_paired_ns_per_sig': {'rounds': [[round(s, 1), round(l, 1)] for s, l in e2e],
                                  'median_paired_diff': e2e_med_diff, 'stock_median': stock_med},
        'rows_wu': {'FA_G1_provisional': FA_G1, 'FA_G2': fa_g2, 'FE': FE},
        'z3': {'cover': str(z_cov), 'control_minus1': str(z_ctl)},
        'scope': 'One host, liboqs Falcon-padded-512 via liboqs-python; E1 oracle imported from G1. Equivalence is empirical over the G1 classes and seeded fuzz, not a proof over all 666-byte strings. Alternative verifiers must reject negzero/padbit/tail vectors.',
        'veto_effect': 'Replaces G1 pricing of the byte-window guard with the length rule. R6.5 veto stands pending physical arm64/apple_m/riscv64 sit-z9-report/1 records.',
        'checks': checks,
        'checks_passed': sum(checks.values()),
        'checks_total': len(checks),
        'failures': failures,
        'token': token,
        'runtime_s': round(time.time() - t0, 2),
    }
    print(json.dumps(out, indent=1))
    if failures:
        print('FAIL: SIT-BIP-0002 R6.6-G2 | ' + ','.join(failures))
        sys.exit(1)
    print('PASS: SIT-BIP-0002 R6.6-G2 | %s | mismatches g1=%d fuzz=%d/%d | gap_len666=%d | d_len<=%.1f ns | FA %d->%d FE=%d | %d/%d checks' % (
        token, stats['g1_mutants_mismatch'], stats['fuzz_mismatch'], stats['fuzz'],
        stats['stock_accept_e1_reject_len666'], float(d_len), FA_G1, fa_g2, FE,
        sum(checks.values()), len(checks)))


if __name__ == '__main__':
    main()
