#!/usr/bin/env python3
'''RT-R7.1: Red-Team gate on SIT-BIP-0002 R7.1 (T2447), the Elias-Fano ML-DSA-44 relay hint decoder.

R7.1 admits a relay codec when its slowest measured shape decodes in at most 5% of native ML-DSA-44
verify time. Its shapes are the top-packed set (64 identical copies, which the branch predictor
learns) and 64 random sets per hint count. The relaying peer chooses every record, so this gate
attacks R7.1 four ways:
  A1 adversarial families, each batch 64 distinct records: one position per high bucket, mixed
     same/new bucket branches, a unary run of >= 57 zeros, two such runs; plus a timing-guided
     hill climb at n = 79 and n = 80;
  A2 late-reject records (duplicated last position) that pay the whole decode and are then rejected;
  A3 the R7.1 C source rebuilt with a software clz (a proxy for release builds that target baseline
     rv64gc, which has no clz instruction) and with a 256-byte table clz (portable candidate fix).
     No riscv64 or arm64 core is measured here;
  A4 differential fuzzing of the R7.1 C decoder against the R7 Python reference on 60,000 records.
The R7.1 decoder source is loaded from its file unchanged; A3 swaps only the two clz call sites.
Relay policy only: 0 consensus bytes, no R6.5 price or cap touched (Z4 freeze 535d800c00b75bd4).
'''
import ctypes as ct
import hashlib
import importlib.util
import json
import random
import statistics
import sys
import tempfile
import time
import traceback
from pathlib import Path

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
R71_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r7_1_worst_case_decode_gate.py'
R7_PATH = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r7_mldsa44_ef_relay_codec.py'
NL = chr(10)
U, OMEGA, HINT_OFF, SIG_BYTES = 1024, 80, 2336, 2420
BATCH, DREPS, VREPS, ROUNDS, PAYMENTS = 64, 20, 8, 12, 96
SHARE_MAX = 0.05
R71_PUBLISHED = {'ef_worst_ns': 401.8, 'shape': 'n=79/random', 'share': 0.02493, 'verify_ns': 16115.4}
CHECKS = []
M = None
R = None
BASE = b''


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def sha16(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()[:16]


SOFT_DEFS = '''
__attribute__((noinline)) static int soft_clz64(uint64_t x) {
  int n = 0;
  if (!(x >> 32)) { n += 32; x <<= 32; }
  if (!(x >> 48)) { n += 16; x <<= 16; }
  if (!(x >> 56)) { n += 8; x <<= 8; }
  if (!(x >> 60)) { n += 4; x <<= 4; }
  if (!(x >> 62)) { n += 2; x <<= 2; }
  if (!(x >> 63)) { n += 1; }
  return n;
}
__attribute__((noinline)) static int soft_clz32(unsigned x) { return soft_clz64((uint64_t)x << 32); }
'''

LZ8 = [8 - i.bit_length() for i in range(256)]
TABLE_DEFS = ('static const uint8_t LZ8[256] = {' + ','.join(str(v) for v in LZ8) + '};' + NL +
              'static inline int tab_clz64(uint64_t x) { int n = 0; while (!(x >> 56)) { n += 8; x <<= 8; } return n + LZ8[x >> 56]; }' + NL +
              'static inline int tab_clz32(unsigned x) { return tab_clz64((uint64_t)x << 32); }' + NL)


def variant(src, defs, f64, f32):
    inc = '#include <oqs/oqs.h>' + NL
    a, b = '__builtin_clzll(w)', '__builtin_clz((unsigned)(U / n))'
    if src.count(inc) != 1 or src.count(a) != 1 or src.count(b) != 1:
        raise RuntimeError('R7.1 native source changed: clz call sites not found exactly once')
    return src.replace(inc, inc + defs).replace(a, f64 + '(w)').replace(b, f32 + '((unsigned)(U / n))')


def lowb(n):
    return (U // n).bit_length() - 1


def ef_raw(pos):
    n = len(pos)
    if n == 0:
        return bytes([0])
    l = lowb(n)
    bits = []
    for p in pos:
        bits += [(p >> k) & 1 for k in range(l - 1, -1, -1)]
    prev = 0
    for p in pos:
        hi = p >> l
        bits += [0] * (hi - prev) + [1]
        prev = hi
    while len(bits) % 8:
        bits.append(0)
    out = bytearray([n])
    for i in range(0, len(bits), 8):
        v = 0
        for bt in bits[i:i + 8]:
            v = (v << 1) | bt
        out.append(v)
    return bytes(out)


def f_random(rng, n):
    return sorted(rng.sample(range(U), n))


def f_bucket_distinct(rng, n):
    l = lowb(n)
    B = U >> l
    if n > B:
        return None
    return [(b << l) | rng.randrange(1 << l) for b in sorted(rng.sample(range(B), n))]


def f_branch_mix(rng, n):
    l = lowb(n)
    B = U >> l
    cap = 1 << l
    k = rng.randint(-(-n // cap), min(n, B))
    bs = sorted(rng.sample(range(B), k))
    cnt = [1] * k
    rem = n - k
    while rem:
        i = rng.randrange(k)
        if cnt[i] < cap:
            cnt[i] += 1
            rem -= 1
    out = []
    for b, c in zip(bs, cnt):
        out += [(b << l) | x for x in sorted(rng.sample(range(cap), c))]
    return out


def f_w0_run(rng, n):
    l = lowb(n)
    B = U >> l
    if B - 1 < 57:
        return None
    for _ in range(64):
        b0 = rng.randint(57, B - 1)
        pool = range(b0 << l, U)
        if len(pool) >= n:
            return sorted(rng.sample(pool, n))
    return None


def f_w0_double(rng, n):
    l = lowb(n)
    B = U >> l
    cap = 1 << l
    if n < 2 or B - 1 < 114:
        return None
    for _ in range(64):
        b0 = rng.randint(57, B - 1 - 57)
        p0 = (b0 << l) | rng.randrange(cap)
        pool = range((b0 + 57) << l, U)
        if len(pool) >= n - 1:
            return [p0] + sorted(rng.sample(pool, n - 1))
    return None


FAMILIES = [('r71_random', f_random), ('bucket_distinct', f_bucket_distinct), ('branch_mix', f_branch_mix),
            ('w0_run', f_w0_run), ('w0_double', f_w0_double)]


def reject_late_set(rng, n):
    s = sorted(rng.sample(range(U), n - 1))
    return s + [s[-1]]


def c_from(lib, rec):
    out = ct.create_string_buffer(SIG_BYTES)
    return out.raw if lib.c_ef_from(bytes(rec), len(rec), out) else None


def make_rows(rng):
    import oqs
    rows = []
    for _ in range(PAYMENTS):
        s = oqs.Signature('ML-DSA-44')
        pk = s.generate_keypair()
        m = rng.getrandbits(256).to_bytes(32, 'big')
        rows.append((m, s.sign(m), pk))
    return rows


def climb(lib, rng, n, steps):
    sets = [f_random(rng, n) for _ in range(BATCH)]
    recs = [BASE + ef_raw(s) for s in sets]
    okv = ct.c_int()

    def meas(rs):
        buf, lens, cnt = M.make_batch(rs)
        ts = []
        for _ in range(3):
            t = lib.c_time_from(0, buf, lens, cnt, SIG_BYTES, 10, ct.byref(okv))
            ts.append(t / (cnt * 10))
        return statistics.median(ts)
    best = meas(recs)
    start = best
    acc = 0
    for _ in range(steps):
        ns, nr = list(sets), list(recs)
        for j in rng.sample(range(BATCH), 8):
            s = set(ns[j])
            x = rng.choice(sorted(s))
            s.discard(x)
            y = rng.randrange(U)
            while y in s or y == x:
                y = rng.randrange(U)
            s.add(y)
            ns[j] = sorted(s)
            nr[j] = BASE + ef_raw(ns[j])
        v = meas(nr)
        if v > best:
            best, sets, recs, acc = v, ns, nr, acc + 1
    return sets, recs, {'n': n, 'steps': steps, 'accepted': acc, 'start_ns': round(start, 1), 'climbed_ns_noisy': round(best, 1)}


def timed_rounds(lib, batches, expect, blob):
    msgs, sigs, pks = blob
    okv = ct.c_int()
    keys = list(batches)

    def tv():
        t = lib.c_time_verify(msgs, sigs, pks, PAYMENTS, VREPS, ct.byref(okv))
        return t / (PAYMENTS * VREPS), okv.value == PAYMENTS * VREPS

    def tb(k):
        buf, lens, cnt = batches[k]
        t = lib.c_time_from(0, buf, lens, cnt, SIG_BYTES, DREPS, ct.byref(okv))
        return t / (cnt * DREPS), okv.value == expect[k] * DREPS
    tv()
    for k in keys:
        tb(k)
    V, D, allok = [], {k: [] for k in keys}, True
    for r in range(ROUNDS):
        order = keys if r % 2 == 0 else keys[::-1]
        if r % 2 == 0:
            x, a = tv()
            V.append(x)
            allok = allok and a
        for k in order:
            x, a = tb(k)
            D[k].append(x)
            allok = allok and a
        if r % 2 == 1:
            x, a = tv()
            V.append(x)
            allok = allok and a
    return statistics.median(V), {k: statistics.median(v) for k, v in D.items()}, allok, len(V)


def summarize(vmed, med, keys_valid, keys_reject, keys_r71):
    def worst(ks):
        k = max(ks, key=lambda x: med[x])
        return {'shape': '%s/n=%d' % k, 'ns': round(med[k], 1), 'share': round(med[k] / vmed, 5)}
    top5 = sorted(((med[k], k) for k in keys_valid), reverse=True)[:5]
    fw = {}
    for f in sorted(set(k[0] for k in med)):
        v, n = max((med[k], k[1]) for k in med if k[0] == f)
        fw[f] = {'n': n, 'ns': round(v, 1), 'share': round(v / vmed, 5)}
    return {'verify_ns_median': round(vmed, 1), 'worst_valid': worst(keys_valid),
            'worst_reject_late': worst(keys_reject), 'r71_replica_worst': worst(keys_r71),
            'slowest5_valid': [['%s/n=%d' % k, round(v, 1)] for v, k in top5], 'family_worst': fw}


def fuzz(libs, rng, valid_recs):
    mism = {k: 0 for k in libs}
    st = {'cases': 0, 'rejected': 0, 'cross': 0}

    def one(rec):
        ref = R.from_relay(bytes(rec))
        st['cases'] += 1
        if ref is None:
            st['rejected'] += 1
        outs = {k: c_from(lib, rec) for k, lib in libs.items()}
        for k, o in outs.items():
            if o != ref:
                mism[k] += 1
        if len(set(outs.values())) != 1:
            st['cross'] += 1
    for _ in range(30000):
        L = rng.randint(0, 60)
        tail = bytearray(rng.getrandbits(8) for _ in range(L))
        if L and rng.random() < 0.7:
            tail[0] = rng.randint(0, OMEGA)
        one(BASE + bytes(tail))
    for _ in range(30000):
        rec = bytearray(rng.choice(valid_recs))
        m = rng.randrange(5)
        if m == 0:
            rec = rec[:-1]
        elif m == 1:
            rec = rec + bytes([rng.getrandbits(8)])
        elif m == 2:
            for _ in range(rng.randint(1, 3)):
                j = rng.randrange(HINT_OFF, len(rec))
                rec[j] ^= 1 << rng.randrange(8)
        elif m == 3:
            rec[HINT_OFF] = (rec[HINT_OFF] + rng.choice((-1, 1))) % 256
        else:
            j = rng.randrange(HINT_OFF + 1, len(rec)) if len(rec) > HINT_OFF + 1 else HINT_OFF
            rec[j] = rng.getrandbits(8)
        one(bytes(rec))
    return {'cases': st['cases'], 'reference_rejected': st['rejected'], 'mismatch_vs_r7_reference': mism,
            'cross_variant_disagreements': st['cross']}


def z3_lemma():
    import z3
    sat_any = False
    for l in range(11):
        s = z3.Solver()
        n, z = z3.Ints('n z')
        s.add(n >= 1, n <= OMEGA, n * (2 ** l) <= U, n * (2 ** (l + 1)) > U, z * (2 ** l) <= U - 1, z >= 168)
        if s.check() == z3.sat:
            sat_any = True
    mx = max((U - 1) >> lowb(n) for n in range(1, OMEGA + 1))
    return {'three_all_zero_windows_possible': 'sat' if sat_any else 'unsat', 'max_unary_zeros': mx,
            'two_windows_reachable': mx >= 114, 'version': z3.get_version_string()}


def run(report, rng, libs):
    global BASE
    rows = make_rows(rng)
    BASE = rows[0][1][:HINT_OFF]
    blob = (b''.join(r[0] for r in rows), b''.join(r[1] for r in rows), b''.join(r[2] for r in rows))
    fresh_ok = {}
    for k, lib in libs.items():
        good = 0
        for m, s, p in rows:
            back = c_from(lib, R.to_relay(s))
            if back == s and lib.c_verify(m, back, SIG_BYTES, p) == 1:
                tam = bytearray(back)
                tam[5] ^= 1
                if lib.c_verify(m, bytes(tam), SIG_BYTES, p) == 0:
                    good += 1
        fresh_ok[k] = good
    check('fresh_96_rebuild_verify_and_tamper_reject_all_builds', all(v == PAYMENTS for v in fresh_ok.values()), fresh_ok)

    sets_by_key = {}
    for n in range(OMEGA + 1):
        sets_by_key[('r71_top_identical', n)] = [list(range(U - n, U))] * BATCH
        if n == 0:
            sets_by_key[('r71_random', 0)] = [[] for _ in range(BATCH)]
            continue
        for name, f in FAMILIES:
            ss = [f(rng, n) for _ in range(BATCH)]
            if all(s is not None for s in ss):
                sets_by_key[(name, n)] = ss
    climbs = []
    for n in (79, 80):
        ss, rs, info = climb(libs['hw_clz'], rng, n, 250)
        sets_by_key[('hw_climb', n)] = ss
        climbs.append(info)
    report['climb'] = climbs
    recs_by_key = {k: [BASE + ef_raw(s) for s in ss] for k, ss in sets_by_key.items()}
    enc_ok = all(ef_raw(s) == R.ef_encode(s) for ss in sets_by_key.values() for s in ss)
    check('adversarial_sets_encode_identically_to_r7_reference', enc_ok)
    valid_ok = True
    for lib in libs.values():
        for k, ss in sets_by_key.items():
            for s, rec in zip(ss, recs_by_key[k]):
                if c_from(lib, rec) != BASE + R.pack_hint(s):
                    valid_ok = False
    check('all_adversarial_valid_records_rebuild_byte_exact_all_builds', valid_ok,
          sum(len(v) for v in sets_by_key.values()))

    rej_keys = []
    for n in range(2, OMEGA + 1):
        k = ('reject_late_dup', n)
        recs_by_key[k] = [BASE + ef_raw(reject_late_set(rng, n)) for _ in range(BATCH)]
        rej_keys.append(k)
    rej_recs = [r for k in rej_keys for r in recs_by_key[k]]
    rej_ok = all(len(r) <= 2393 and R.from_relay(r) is None for r in rej_recs) and \
        all(c_from(lib, r) is None for lib in libs.values() for r in rej_recs)
    check('late_reject_records_rejected_by_reference_and_all_builds', rej_ok, len(rej_recs))

    batches = {k: M.make_batch(v) for k, v in recs_by_key.items()}
    expect = {k: (0 if k[0] == 'reject_late_dup' else BATCH) for k in batches}
    keys_valid = [k for k in batches if k[0] != 'reject_late_dup']
    keys_r71 = [k for k in batches if k[0] in ('r71_random', 'r71_top_identical')]
    timing = {}
    complete = True
    for name, lib in libs.items():
        vmed, med, allok, nv = timed_rounds(lib, batches, expect, blob)
        complete = complete and allok and nv == ROUNDS
        timing[name] = summarize(vmed, med, keys_valid, rej_keys, keys_r71)
    check('timing_complete_expected_accept_counts_all_builds', complete, len(batches))
    report['timing'] = timing
    report['batches'] = {'total': len(batches), 'valid': len(keys_valid), 'reject_late': len(rej_keys), 'records_per_batch': BATCH}

    valid_recs = [r for k in keys_valid for r in recs_by_key[k] if k[1] > 0]
    fz = fuzz(libs, rng, valid_recs)
    report['fuzz'] = fz
    check('fuzz_builds_agree_with_each_other', fz['cross_variant_disagreements'] == 0 and fz['cases'] == 60000,
          fz['cross_variant_disagreements'])

    zl = z3_lemma()
    report['z3'] = zl
    check('z3_at_most_two_zero_windows_per_record', zl['three_all_zero_windows_possible'] == 'unsat'
          and zl['max_unary_zeros'] == 127 and zl['two_windows_reachable'], zl)

    def ws(t):
        return max(t['worst_valid']['share'], t['worst_reject_late']['share'])
    hw, soft, tab = timing['hw_clz'], timing['soft_clz'], timing['table_clz']
    v = {'hw_clz_worst_share': ws(hw), 'soft_clz_worst_share': ws(soft), 'table_clz_worst_share': ws(tab),
         'x86_hw_clz_within_5pct': ws(hw) <= SHARE_MAX, 'soft_clz_within_5pct': ws(soft) <= SHARE_MAX,
         'table_clz_within_5pct': ws(tab) <= SHARE_MAX,
         'adversarial_uplift_vs_r71_replica_hw': round(hw['worst_valid']['ns'] / hw['r71_replica_worst']['ns'], 4),
         'r71_replica_vs_published_ns': round(hw['r71_replica_worst']['ns'] / R71_PUBLISHED['ef_worst_ns'], 4),
         'hw_mismatches_vs_r7_reference': fz['mismatch_vs_r7_reference']['hw_clz']}
    report['verdict'] = v
    eff = []
    if v['x86_hw_clz_within_5pct'] and v['hw_mismatches_vs_r7_reference'] == 0:
        eff.append('R7.1 x86 admission of Elias-Fano survives adversarial distinct-record batches, late rejects and the climb: credited.')
    else:
        eff.append('R7.1 x86 admission broken: worst %s at share %s, reference mismatches %d.' % (
            hw['worst_valid']['shape'], v['hw_clz_worst_share'], v['hw_mismatches_vs_r7_reference']))
    if not v['soft_clz_within_5pct']:
        if v['table_clz_within_5pct']:
            eff.append('Software clz (baseline rv64gc proxy) exceeds 5%; R7.1 must mandate the 256 B table clz or a per-CPU decode receipt.')
        else:
            eff.append('Software and table clz both exceed 5%; R7.1 needs a per-CPU decode receipt before relay use.')
    else:
        eff.append('Decode share stays within 5% without a hardware clz instruction (proxy).')
    eff.append('R7.1 decode share must ride in the physical arm64/apple_m/riscv64 reports; SIT-BIP-0002 veto stands on R6.5 cross-CPU, P1 provenance and K1 rebind blockers.')
    report['red_team_effect'] = ' '.join(eff)
    return v


def main():
    global M, R
    report = {'gate': 'RT-R7.1', 'target': 'SIT-BIP-0002 R7.1 (T2447) R71_WORST_CASE_DECODE_GATE', 'r71_published': R71_PUBLISHED}
    rng = random.Random(2448)
    libs = {}
    v = None
    try:
        M = load(R71_PATH, 'r71_target')
        R = load(R7_PATH, 'r7_reference')
        M.R = R
        report['bound_sources'] = {'r71_sha16': sha16(R71_PATH), 'r7_sha16': sha16(R7_PATH)}
        report['pinned_cpu'] = M.pin()
        hw_src = M.NATIVE
        srcs = {'hw_clz': hw_src,
                'soft_clz': variant(hw_src, SOFT_DEFS, 'soft_clz64', 'soft_clz32'),
                'table_clz': variant(hw_src, TABLE_DEFS, 'tab_clz64', 'tab_clz32')}
        for k, src in srcs.items():
            M.NATIVE = src
            try:
                libs[k] = M.build(tempfile.mkdtemp(prefix='rtr71_' + k + '_'))
            finally:
                M.NATIVE = hw_src
        ok = check('build_three_builds_from_r71_source', all(l.c_init() == 1 for l in libs.values()), list(libs))
    except Exception:
        ok = check('build_three_builds_from_r71_source', False, traceback.format_exc()[-600:])
    if ok:
        try:
            v = run(report, rng, libs)
        except Exception:
            check('run_completed', False, traceback.format_exc()[-900:])
    failures = [c for c in CHECKS if not c['ok']]
    if v is not None and not failures:
        token = 'RTR71_%s_%s_%s' % ('X86_HOLDS' if v['x86_hw_clz_within_5pct'] else 'X86_BREAKS',
                                    'SOFTCLZ_HOLDS' if v['soft_clz_within_5pct'] else 'SOFTCLZ_BREAKS',
                                    'EQUIV' if v['hw_mismatches_vs_r7_reference'] == 0 else 'DIVERGES')
    else:
        token = 'RTR71_FAIL'
    report.update({'scope': 'Relay-only. One x86 host, thread CPU time, pinned core, 12 alternating rounds, 64 distinct records per batch. Software clz and table clz are x86 proxies, not riscv64/arm64 measurements. 0 consensus bytes; no R6.5 price or cap changed.',
                   'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS), 'failures': failures,
                   'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    t = report.get('timing', {})
    hw = t.get('hw_clz', {}).get('worst_valid', {})
    print('%s: RT-R7.1 | %s | hw_worst=%sns(%s) share=%s | soft_clz=%s | table_clz=%s | ref_mismatch=%s | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, hw.get('ns'), hw.get('shape'),
        (v or {}).get('hw_clz_worst_share'), (v or {}).get('soft_clz_worst_share'),
        (v or {}).get('table_clz_worst_share'), (v or {}).get('hw_mismatches_vs_r7_reference'),
        report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
