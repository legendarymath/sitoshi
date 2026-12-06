#!/usr/bin/env python3
# RT-WRF2 (Red-Team): counter-free, key-bound fixed-sum Winternitz encoding for SIT-BIP-0414.
# Closes RT-WRF R2 (counter-reuse forgery) and RT-WFS R1 (unpinned short last chain) by construction:
#   digits = unrank(top_b(SHA256('SIT0414/enc' || key_root || sighash))) over the layer sum == T,
#   every chain has the same cap w-1, and there is no counter field.
# Tests the new pin R5: the encoding hash must commit to the key root, which removes the multi-target gain.
# The gates check consistency only. The sweep optimum and the verdict are computed from the run.
import hashlib, itertools, json, math, random, statistics, sys, time
import z3

T0 = time.time()
STEP_NS_NATIVE = 60.93      # Turn 2207 W14 native SHA-256 chain step
ML_NS_NATIVE = 15818.2      # Turn 2207 W14 native ML-DSA-44 verify
ML_WU, FA_WU, SLH_WU = 3907, 1471, 28105
PRICE_HI = ML_WU * STEP_NS_NATIVE / ML_NS_NATIVE   # dearest anchor (W14-F5)
PRICE_LO = 360637 / 47085                           # RT-WFS host price for 0414 as written
T2216_RATIO = 0.9375075912878447                   # native radix-8 verify / ML-DSA-44 (Turn 2216)
FAIL = []


def gate(name, ok, detail=''):
    if not ok:
        FAIL.append(name + ': ' + str(detail))


def count_rows(lmax, cap):
    rows = [[1]]
    for _ in range(lmax):
        prev = rows[-1]
        n = len(prev) + cap
        out = [0] * n
        s = 0
        for t in range(n):
            if t < len(prev):
                s += prev[t]
            k = t - cap - 1
            if 0 <= k < len(prev):
                s -= prev[k]
            out[t] = s
        rows.append(out)
    return rows


def top_layer(row, bits):
    thr = 1 << bits
    for t in range(len(row) - 1, -1, -1):
        if row[t] >= thr:
            return t
    return None


def unrank(r, L, T, cap, rows):
    out = []
    for i in range(L):
        row = rows[L - 1 - i]
        lo = max(0, T - (len(row) - 1))
        hi = min(cap, T)
        for d in range(lo, hi + 1):
            c = row[T - d]
            if r < c:
                out.append(d)
                T -= d
                break
            r -= c
        else:
            raise ValueError('rank out of range')
    if T != 0 or r != 0:
        raise ValueError('residual')
    return out


def rank(digits, cap, rows):
    L = len(digits)
    T = sum(digits)
    r = 0
    for i, d in enumerate(digits):
        row = rows[L - 1 - i]
        lo = max(0, T - (len(row) - 1))
        for dd in range(lo, d):
            r += row[T - dd]
        T -= d
    return r


def H(*parts):
    return hashlib.sha256(b''.join(parts)).digest()


def F(seed, key, i, j, x):
    # WOTS+-style tweak: public seed, key id, chain index, step index (pin R7)
    return H(seed, key.to_bytes(4, 'big'), i.to_bytes(2, 'big'), j.to_bytes(2, 'big'), x)


class Key:
    def __init__(self, seed, key, L, cap):
        self.seed, self.key, self.L, self.cap = seed, key, L, cap
        self.sk = [H(seed, b'sk', key.to_bytes(4, 'big'), i.to_bytes(2, 'big')) for i in range(L)]
        ends = [self.walk(i, self.sk[i], 0, cap) for i in range(L)]
        self.root = H(b'SIT0414/pk', b''.join(ends))

    def walk(self, i, x, start, steps):
        for j in range(start, start + steps):
            x = F(self.seed, self.key, i, j, x)
        return x


def encode(root, msg, bits, L, T, cap, rows):
    e = int.from_bytes(H(b'SIT0414/enc', root, msg), 'big')
    return unrank(e >> (256 - bits), L, T, cap, rows)


def sign(k, msg, bits, T, rows):
    d = encode(k.root, msg, bits, k.L, T, k.cap, rows)
    return [k.walk(i, k.sk[i], 0, d[i]) for i in range(k.L)]


def verify(seed, key, root, msg, sig, bits, L, T, cap, rows):
    d = encode(root, msg, bits, L, T, cap, rows)
    steps = 0
    ends = []
    for i in range(L):
        x = sig[i]
        for j in range(d[i], cap):
            x = F(seed, key, i, j, x)
            steps += 1
        ends.append(x)
    return H(b'SIT0414/pk', b''.join(ends)) == root, steps


rng = random.Random(2219)

# 1. Exhaustive bijection toys
toys = []
for L, cap, T in ((6, 7, 21), (8, 3, 12), (5, 15, 30)):
    rows = count_rows(L, cap)
    n = rows[L][T]
    seen = set()
    bad = 0
    for r in range(n):
        d = unrank(r, L, T, cap, rows)
        if rank(d, cap, rows) != r or sum(d) != T or max(d) > cap:
            bad += 1
        seen.add(tuple(d))
    brute = sum(1 for c in itertools.product(range(cap + 1), repeat=L) if sum(c) == T)
    toys.append({'L': L, 'cap': cap, 'T': T, 'codewords': n, 'brute': brute, 'distinct': len(seen), 'bad': bad})
    gate('toy_bijection_L%d_cap%d' % (L, cap), bad == 0 and len(seen) == n == brute, toys[-1])

# 2. Forgery sets: same digest (deterministic) versus two distinct digests (one-time limit still applies)
L, cap, T = 6, 7, 21
rows = count_rows(L, cap)
N = rows[L][T]
cws = [tuple(unrank(r, L, T, cap, rows)) for r in range(N)]


def forge_set(a, b):
    m = [min(x, y) for x, y in zip(a, b)]
    return sum(1 for c in cws if c != a and c != b and all(ci >= mi for ci, mi in zip(c, m)))


same = [forge_set(cws[r], cws[r]) for r in rng.sample(range(N), 32)]
diff = []
for _ in range(32):
    r1, r2 = rng.sample(range(N), 2)
    diff.append(forge_set(cws[r1], cws[r2]))
gate('same_digest_forgery_zero', max(same) == 0, same)
gate('distinct_digest_forgery_nonzero', statistics.median(diff) > 0, diff)

# 3. Z3 lemmas

def z3_lemmas():
    out = {}
    Lz, cz = 86, 7
    a = [z3.Int('a%d' % i) for i in range(Lz)]
    b = [z3.Int('b%d' % i) for i in range(Lz)]
    s = z3.Solver()
    for x, y in zip(a, b):
        s.add(x >= 0, x <= cz, y >= x, y <= cz)
    s.add(z3.Sum(a) == z3.Sum(b))
    s.add(z3.Or([x != y for x, y in zip(a, b)]))
    out['single_sig_advance_L86'] = str(s.check())
    Tz = z3.Int('T')
    s2 = z3.Solver()
    for y in b:
        s2.add(y >= 0, y <= cz)
    s2.add(z3.Sum(b) == Tz, z3.Sum([cz - y for y in b]) != Lz * cz - Tz)
    out['verify_steps_vary'] = str(s2.check())
    Ls = 6
    a6 = [z3.Int('p%d' % i) for i in range(Ls)]
    b6 = [z3.Int('q%d' % i) for i in range(Ls)]
    c6 = [z3.Int('f%d' % i) for i in range(Ls)]
    s3 = z3.Solver()
    for x, y, f in zip(a6, b6, c6):
        s3.add(x >= 0, x <= cz, y >= 0, y <= cz, f >= z3.If(x < y, x, y), f <= cz)
    s3.add(z3.Sum(a6) == z3.Sum(b6), z3.Sum(c6) == z3.Sum(a6))
    s3.add(z3.Or([x != y for x, y in zip(a6, b6)]))
    s3.add(z3.Or([f != x for f, x in zip(c6, a6)]), z3.Or([f != y for f, y in zip(c6, b6)]))
    out['two_codeword_forgery'] = str(s3.check())
    return out


Z3 = z3_lemmas()
gate('z3_single_sig', Z3['single_sig_advance_L86'] == 'unsat', Z3)
gate('z3_constant_steps', Z3['verify_steps_vary'] == 'unsat', Z3)
gate('z3_two_codeword_forgery', Z3['two_codeword_forgery'] == 'sat', Z3)

# 4. Parameter sweep (uniform caps, no counter)
WCFG = {4: (2, 24), 8: (3, 14), 16: (4, 10), 32: (5, 8), 64: (6, 6), 256: (8, 4), 4096: (12, 4)}
ROWS = {}
best = {}
for w, (logw, extra) in WCFG.items():
    cap = w - 1
    lmax = -(-256 // logw) + extra
    rows = count_rows(lmax, cap)
    ROWS[w] = rows
    for bits in (224, 240, 256):
        lmin = -(-bits // logw)
        cands = []
        for L in range(lmin, lmax + 1):
            t = top_layer(rows[L], bits)
            if t is None:
                continue
            steps = L * cap - t
            comp = steps + -(-(L * 32 + 11) // 64) + 2
            wit = 32 * L
            cands.append({'w': w, 'bits': bits, 'L': L, 'T': t, 'verify_steps': steps, 'sign_steps': t,
                          'compressions': comp, 'witness_B': wit,
                          'charged_hi': max(wit, math.ceil(comp * PRICE_HI)),
                          'charged_lo': max(wit, math.ceil(comp * PRICE_LO)),
                          'quantum_bits_single_target': bits / 2})
        gate('sweep_nonempty_w%d_b%d' % (w, bits), len(cands) > 0)
        if cands:
            best[(w, bits)] = min(cands, key=lambda c: (c['charged_hi'], c['witness_B']))

# 5. Full-size round-trips
rt = {}
for w, n in ((8, 400), (16, 400), (256, 100), (4096, 12)):
    c = best[(w, 240)]
    rows = ROWS[w]
    cap = w - 1
    rs = [0, (1 << 240) - 1] + [rng.getrandbits(240) for _ in range(n)]
    ok = 0
    for r in rs:
        d = unrank(r, c['L'], c['T'], cap, rows)
        if sum(d) == c['T'] and max(d) <= cap and rank(d, cap, rows) == r:
            ok += 1
    rt[str(w)] = {'checked': len(rs), 'ok': ok}
    gate('roundtrip_w%d' % w, ok == len(rs), rt[str(w)])

# 6. Real tweaked SHA-256 chains at w=16, b=240
c16 = best[(16, 240)]
seed = H(b'RT-WRF2 fixture seed')
fs = {'keys': 0, 'verified': 0, 'tamper_rejected': 0, 'resign_identical': 0, 'steps_exact': 0}
vt = []
for kid in range(8):
    k = Key(seed, kid, c16['L'], 15)
    msg = H(b'payment', bytes([kid]))
    s1 = sign(k, msg, 240, c16['T'], ROWS[16])
    s2 = sign(k, msg, 240, c16['T'], ROWS[16])
    t = time.perf_counter_ns()
    ok, steps = verify(seed, kid, k.root, msg, s1, 240, c16['L'], c16['T'], 15, ROWS[16])
    vt.append(time.perf_counter_ns() - t)
    bad, _ = verify(seed, kid, k.root, H(b'other', msg), s1, 240, c16['L'], c16['T'], 15, ROWS[16])
    fs['keys'] += 1
    fs['verified'] += int(ok)
    fs['tamper_rejected'] += int(not bad)
    fs['resign_identical'] += int(s1 == s2)
    fs['steps_exact'] += int(steps == c16['verify_steps'])
fs['py_verify_us_median'] = round(statistics.median(vt) / 1000, 1)
for kk in ('verified', 'tamper_rejected', 'resign_identical', 'steps_exact'):
    gate('fullsize_' + kk, fs[kk] == 8, fs)

# 7. Multi-target gain without the key root in the encoding hash (pin R5)
BT, NK, M = 12, 32, 131072
roots = [H(b'root', bytes([i])) for i in range(NK)]
targets = [rng.getrandbits(BT) for _ in range(NK)]
tset = set(targets)
ub = 0
bd = 0
for j in range(M):
    m = j.to_bytes(4, 'big')
    if (int.from_bytes(H(b'SIT0414/enc', m), 'big') >> (256 - BT)) in tset:
        ub += 1
    kk = j % NK
    if (int.from_bytes(H(b'SIT0414/enc', roots[kk], m), 'big') >> (256 - BT)) == targets[kk]:
        bd += 1
exp_ub = M * len(tset) / 2 ** BT
exp_bd = M / 2 ** BT
kb = {'toy_bits': BT, 'keys': NK, 'trials': M, 'unbound_hits': ub, 'expected_unbound': round(exp_ub, 1),
      'bound_hits': bd, 'expected_bound': round(exp_bd, 1), 'gain': round(ub / max(bd, 1), 2)}
gate('keybind_unbound_rate', 0.6 * exp_ub <= ub <= 1.4 * exp_ub, kb)
gate('keybind_bound_rate', 0.4 * exp_bd <= bd <= 1.8 * exp_bd, kb)

# 8. Model must not undercharge Turn 2216's measured native radix-8 verify
comp_rtwfs = 219 + -(-(86 * 32 + 11) // 64) + 2
cross = {'rtwfs_layout_compressions': comp_rtwfs, 'model_hi_WU': math.ceil(comp_rtwfs * PRICE_HI),
         'measured_T2216_WU': round(T2216_RATIO * ML_WU, 1)}
gate('model_not_undercharging_T2216', cross['model_hi_WU'] >= cross['measured_T2216_WU'], cross)

# 9. Host information only (does not affect the verdict)
host = {}
x72 = bytes(72)
t = time.perf_counter_ns()
for _ in range(200000):
    hashlib.sha256(x72).digest()
host['py_sha256_72B_ns'] = round((time.perf_counter_ns() - t) / 200000, 1)
try:
    import oqs
    sg = oqs.Signature('ML-DSA-44')
    pk = sg.generate_keypair()
    mm = b'rt-wrf2'
    ss = sg.sign(mm)
    ts = []
    for _ in range(200):
        t = time.perf_counter_ns()
        sg.verify(mm, ss, pk)
        ts.append(time.perf_counter_ns() - t)
    host['oqs_mldsa44_verify_ns_median'] = statistics.median(ts)
except Exception as e:
    host['oqs'] = 'unavailable: ' + type(e).__name__

b240 = [best[(w, 240)] for w in WCFG]
opt = min(b240, key=lambda c: (c['charged_hi'], c['witness_B']))
verdict = 'RTWRF2_UNRANK_KEYBOUND_CLOSES_R1_R2' + ('_BELOW_MLDSA_CHARGE' if opt['charged_hi'] < ML_WU else '_ABOVE_MLDSA_CHARGE')
report = {
    'rule': 'RT-WRF2',
    'price_WU_per_compression': {'hi_ML_anchor_W14': round(PRICE_HI, 4), 'lo_RTWFS': round(PRICE_LO, 4)},
    'toys': toys,
    'forgery_same_digest_max': max(same),
    'forgery_distinct_digest_median': statistics.median(diff),
    'z3': Z3,
    'roundtrip': rt,
    'fullsize_w16_b240': dict(fs, L=c16['L'], T=c16['T'], verify_steps=c16['verify_steps']),
    'keybind_toy': kb,
    't2216_crosscheck': cross,
    'best_per_w_bits': [best[k] for k in sorted(best)],
    'optimum_b240': opt,
    'anchors_WU': {'ML': ML_WU, 'FA': FA_WU, 'SLH': SLH_WU},
    'required_rule_pins': [
        'R1 closed by construction: all chains share cap w-1; no bit profile, no short last chain',
        'R2 digits = unrank(top_b(SHA256(SIT0414/enc || key_root || sighash))) over sum == T; no counter field',
        'R3 0414 keys spend only under the SIT-BIP-0413 SIGHASH_OTS digest pin',
        'R5 the encoding hash commits to the 32-byte key root (removes the multi-target gain)',
        'R6 one digest per key: deterministic re-signing is byte-identical, but a different digest after a stale restore still forges (T2215 scope limit)',
        'R7 chain steps are tweaked by (public seed, key id, chain index, step index)'],
    'host_info': host,
    'failures': FAIL,
    'verdict': verdict if not FAIL else 'RTWRF2_GATE_FAILED',
    'scope': 'Own reference encoding and Python chains; counts are exact big-integer DP; charge model = max(witness bytes, compressions x price). No Core acceptance test, 0 consensus bytes, frozen v1.2 table unchanged.',
    'runtime_s': round(time.time() - T0, 2),
}
print(json.dumps(report, indent=1, default=str))
if FAIL:
    print('FAIL: RT-WRF2 | ' + ' ; '.join(FAIL))
    sys.exit(1)
print('PASS: RT-WRF2 | %s | opt w=%d L=%d T=%d steps=%d %dB %d WU (ML %d) | keybind gain %.1fx | same-digest forgeries 0' % (
    verdict, opt['w'], opt['L'], opt['T'], opt['verify_steps'], opt['witness_B'], opt['charged_hi'], ML_WU, kb['gain']))
