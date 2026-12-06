#!/usr/bin/env python3
'''SIT-BIP-0414 R3 (Architect): deterministic fixed-sum Winternitz.

RT-WRF (Turn 2218) showed that the R2 signer counter is not bound to the
digest. Signing one SIGHASH_OTS digest twice with different counters
publishes two fixed-sum codewords a and a2, and anyone can then advance the
chains to any b with min(a_i, a2_i) <= b_i and sum(b) = T.
R3 removes the counter. The top 240 bits of the digest are unranked
directly into the r-th codeword of the sum-T layer in lexicographic order.
  * The codeword is a function of (K, sighash). Re-signing the same digest
    reproduces identical bytes and opens zero extra forgeries.
  * There is no signer search, and the witness item drops the 4-byte counter.
  * Unranking does exactly T + L compare/subtract steps on 256-bit integers,
    a per-profile constant, charged at 4 steps per SHA-256 compression.
The gate re-sweeps logw = 1..8 with the unrank charge included. It checks
the unrank bijection exhaustively on toys and by round trip at full size,
cross-checks a native C unranker against Python, times it against SHA-256
compressions, signs and verifies live, and counts the forgery set that a
stale restore (two distinct digests) still opens.
'''
import hashlib, json, math, os, statistics, struct, subprocess, sys, tempfile, time
from itertools import accumulate, product
from z3 import Int, Solver, Sum, Or

T0 = time.time()


def log(*a):
    print('[0414r3 %6.2fs]' % (time.time() - T0), *a, flush=True)


NBITS = 256
TOT = 1 << NBITS
N = 32
SEED_B = 16
B_RANK = 240
B_ALT = 224
BLOCK_WU = 4000000
ML_WU = 3907
SLH_WU = 28105
W14_STEP_NS = 60.93
W14_ML_NS = 15818.2
W14_ML_WU_PER_STEP = 15.049
R2_PIN_WU = 4119
P_STEP = 16
OPS_PER_COMP = 4
LOGW_MAX = 8
DIGEST_IN_B = 64 + 32 + 32
CHECKS = {}


def check(name, ok, detail=None):
    CHECKS[name] = bool(ok)
    log('CHECK', name, 'ok' if ok else 'FAIL', '' if detail is None else detail)


def comps(nbytes):
    return (nbytes + 9 + 63) // 64


def cs_len(n):
    return 1 if n < 253 else (3 if n <= 0xffff else 5)


def profile(logw):
    w = 1 << logw
    L = -(-NBITS // logw)
    last = NBITS - (L - 1) * logw
    caps = [w - 1] * (L - 1) + [(1 << last) - 1]
    return w, L, last, caps


def box(counts, width):
    pre = [0]
    pre.extend(accumulate(counts))
    Lc = len(counts)
    out = []
    for s in range(Lc + width - 1):
        a = max(0, s - width + 1)
        b = s if s < Lc else Lc - 1
        out.append(pre[b + 1] - pre[a])
    return out


def sum_dist(caps):
    c = [1]
    for m in caps:
        c = box(c, m + 1)
    return c


def suffix(caps, T):
    L = len(caps)
    suf = [None] * (L + 1)
    suf[L] = [1] + [0] * T
    for i in range(L - 1, -1, -1):
        nxt = suf[i + 1]
        c = caps[i]
        pre = [0]
        pre.extend(accumulate(nxt))
        suf[i] = [pre[s + 1] - pre[max(0, s - c)] for s in range(T + 1)]
    return suf


def unrank(r, caps, suf, T):
    out = []
    rem = T
    ops = 0
    for i, c in enumerate(caps):
        nxt = suf[i + 1]
        top = c if c < rem else rem
        ch = None
        for d in range(top + 1):
            ops += 1
            k = nxt[rem - d]
            if r < k:
                ch = d
                break
            r -= k
        if ch is None:
            raise ValueError('rank out of range')
        out.append(ch)
        rem -= ch
    if rem != 0 or r != 0:
        raise ValueError('unrank residue')
    return out, ops


def rank(cw, caps, suf, T):
    r = 0
    rem = T
    for i, d in enumerate(cw):
        nxt = suf[i + 1]
        for e in range(d):
            r += nxt[rem - e]
        rem -= d
    return r


def valid_cw(cw, caps, T):
    return len(cw) == len(caps) and sum(cw) == T and all(0 <= d <= c for d, c in zip(cw, caps))


def count_dom(mins, caps, T):
    slack = T - sum(mins)
    if slack < 0:
        return 0
    d = sum_dist([c - m for c, m in zip(caps, mins)])
    return d[slack] if slack < len(d) else 0


DIGEST_COMPS = comps(DIGEST_IN_B)


def costs(T, L, caps):
    S = sum(caps)
    steps = S - T
    wire = SEED_B + N * L
    wit = wire + cs_len(wire)
    pkc = comps(SEED_B + N * L)
    ops = T + L
    uc = -(-ops // OPS_PER_COMP)
    sha = steps + pkc + DIGEST_COMPS
    tot = sha + uc
    return {'steps': steps, 'wire_B': wire, 'witness_wu': wit, 'pk_comps': pkc, 'digest_comps': DIGEST_COMPS,
            'unrank_ops': ops, 'unrank_comps': uc, 'sha_comps': sha, 'total_comps': tot,
            'cpu_wu': P_STEP * tot, 'charge_wu': max(wit, P_STEP * tot), 'table_B': (L + 1) * (T + 1) * 32}


# ---------------- sweep ----------------
rows = []
mass_ok = True
for logw in range(1, LOGW_MAX + 1):
    w, L, last, caps = profile(logw)
    dist = sum_dist(caps)
    S = sum(caps)
    mass_ok = mass_ok and sum(dist) == TOT and len(dist) == S + 1
    for b in (B_RANK, B_ALT):
        thr = 1 << b
        T = max(t for t in range(S + 1) if dist[t] >= thr)
        r = {'logw': logw, 'w': w, 'L': L, 'last_bits': last, 'max_sum': S, 'rank_bits': b, 'T': T,
             'layer_log2': round(math.log2(dist[T]), 3)}
        r.update(costs(T, L, caps))
        rows.append(r)
    log('sweep w=%d L=%d' % (w, L), [(x['rank_bits'], x['T'], x['steps'], x['unrank_comps'], x['charge_wu']) for x in rows[-2:]])
check('M0_exact_mass_2^256_all_profiles', mass_ok)
cand = [r for r in rows if r['rank_bits'] == B_RANK]
pin = min(cand, key=lambda r: (r['charge_wu'], r['witness_wu']))
alt = min([r for r in rows if r['rank_bits'] == B_ALT], key=lambda r: (r['charge_wu'], r['witness_wu']))
log('pinned', pin)

# ---------------- toy bijection ----------------
toys = []
toy_ok = True
for caps_t in ([3] * 5, [7, 7, 7, 1], [3] * 6 + [1]):
    dist_t = sum_dist(caps_t)
    T_t = max(range(len(dist_t)), key=dist_t.__getitem__)
    suf_t = suffix(caps_t, T_t)
    n_t = suf_t[0][T_t]
    allcw = sorted(cw for cw in product(*[range(c + 1) for c in caps_t]) if sum(cw) == T_t)
    un = [tuple(unrank(r, caps_t, suf_t, T_t)[0]) for r in range(n_t)]
    rk = all(rank(list(un[r]), caps_t, suf_t, T_t) == r for r in range(n_t))
    oor = False
    try:
        unrank(n_t, caps_t, suf_t, T_t)
    except ValueError:
        oor = True
    ok = n_t == dist_t[T_t] == len(allcw) and un == allcw and rk and oor
    toy_ok = toy_ok and ok
    toys.append({'caps': caps_t, 'T': T_t, 'codewords': n_t, 'bijection_exhaustive': ok})
check('U0_toy_unrank_bijection_exhaustive', toy_ok, toys)

# ---------------- pinned profile ----------------
logw = pin['logw']
w, L, last, caps = profile(logw)
T = pin['T']
S = sum(caps)
dist = sum_dist(caps)
suf = suffix(caps, T)
NT = suf[0][T]
check('U1_layer_ge_2^240', NT >= (1 << B_RANK) and NT == dist[T], round(math.log2(NT), 3))

rs = [0, (1 << B_RANK) - 1] + [int.from_bytes(hashlib.sha256(b'0414r3/r' + j.to_bytes(4, 'big')).digest(), 'big') >> (NBITS - B_RANK) for j in range(2000)]
py_cw = []
rt_ok = True
ops_const = True
for r in rs:
    cw, ops = unrank(r, caps, suf, T)
    rt_ok = rt_ok and valid_cw(cw, caps, T) and rank(cw, caps, suf, T) == r
    ops_const = ops_const and ops == T + L
    py_cw.append(cw)
check('U2_full_size_round_trip', rt_ok, len(rs))
check('U3_unrank_ops_constant_T_plus_L', ops_const, T + L)

# ---------------- calibration ----------------
blob = bytes(64 << 20)
ts = []
for _ in range(3):
    t = time.perf_counter_ns()
    hashlib.sha256(blob).digest()
    ts.append(time.perf_counter_ns() - t)
ns_comp = min(ts) / (len(blob) / 64)
log('ns per compression (bulk hashlib) %.3f' % ns_comp)

# ---------------- native unranker ----------------
C_SRC = r'''#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <time.h>
typedef struct { uint64_t w[4]; } u256;
static int lt(const u256 *a, const u256 *b) {
  int i;
  for (i = 3; i >= 0; i--) { if (a->w[i] != b->w[i]) return a->w[i] < b->w[i]; }
  return 0;
}
static void sub(u256 *a, const u256 *b) {
  unsigned __int128 br = 0; int i;
  for (i = 0; i < 4; i++) {
    unsigned __int128 t = (unsigned __int128)a->w[i] - (unsigned __int128)b->w[i] - br;
    a->w[i] = (uint64_t)t; br = (t >> 64) & 1;
  }
}
static int unrank(u256 r, int L, int T, const uint32_t *caps, const u256 *tab, uint32_t *out, long *ops) {
  int rem = T, i, d; long op = 0;
  for (i = 0; i < L; i++) {
    const u256 *nxt = tab + (size_t)(i + 1) * (size_t)(T + 1);
    int c = (int)caps[i]; int top = c < rem ? c : rem; int ch = -1;
    for (d = 0; d <= top; d++) {
      const u256 *k = &nxt[rem - d]; op++;
      if (lt(&r, k)) { ch = d; break; }
      sub(&r, k);
    }
    if (ch < 0) return 1;
    out[i] = (uint32_t)ch; rem -= ch;
  }
  *ops = op;
  if (rem) return 2;
  for (i = 0; i < 4; i++) if (r.w[i]) return 3;
  return 0;
}
static double nsnow(void) { struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t); return (double)t.tv_sec * 1e9 + (double)t.tv_nsec; }
int main(int argc, char **argv) {
  FILE *f; uint32_t h[4]; int L, T, nr, reps, j, q, i, rc; size_t nt;
  uint32_t *caps, *out; u256 *tab, *rs; volatile uint32_t sink = 0;
  if (argc < 2) return 2;
  f = fopen(argv[1], "rb"); if (!f) return 2;
  if (fread(h, 4, 4, f) != 4) return 3;
  L = (int)h[0]; T = (int)h[1]; nr = (int)h[2]; reps = (int)h[3];
  caps = (uint32_t *)malloc(4 * (size_t)L); out = (uint32_t *)malloc(4 * (size_t)L);
  if (fread(caps, 4, (size_t)L, f) != (size_t)L) return 4;
  nt = (size_t)(L + 1) * (size_t)(T + 1);
  tab = (u256 *)malloc(32 * nt); if (fread(tab, 32, nt, f) != nt) return 5;
  rs = (u256 *)malloc(32 * (size_t)nr); if (fread(rs, 32, (size_t)nr, f) != (size_t)nr) return 6;
  fclose(f);
  for (j = 0; j < nr; j++) {
    long ops = 0; double t0, t1;
    rc = unrank(rs[j], L, T, caps, tab, out, &ops);
    if (rc) return 10 + rc;
    t0 = nsnow();
    for (q = 0; q < reps; q++) { rc |= unrank(rs[j], L, T, caps, tab, out, &ops); sink ^= out[q % L]; }
    t1 = nsnow();
    if (rc) return 20;
    printf("%.2f %ld", (t1 - t0) / reps, ops);
    for (i = 0; i < L; i++) printf(" %u", out[i]);
    putchar(10);
  }
  return (int)(sink & 0);
}
'''
tmp = tempfile.mkdtemp(prefix='0414r3_')
src = os.path.join(tmp, 'unrank.c')
exe = os.path.join(tmp, 'unrank')
inp = os.path.join(tmp, 'in.bin')
with open(src, 'w') as fh:
    fh.write(C_SRC)
built = None
for cc in ('gcc', 'cc', 'g++'):
    try:
        p = subprocess.run([cc, '-O2', '-o', exe, src], capture_output=True, text=True)
    except FileNotFoundError:
        continue
    if p.returncode == 0:
        built = cc
        break
    log('compile failed', cc, p.stderr[-400:])
check('N0_native_unranker_built', built is not None, built)
REPS = 50
with open(inp, 'wb') as fh:
    fh.write(struct.pack('<IIII', L, T, len(rs), REPS))
    fh.write(struct.pack('<%dI' % L, *caps))
    for i in range(L + 1):
        row = suf[i]
        for s in range(T + 1):
            fh.write(row[s].to_bytes(32, 'little'))
    for r in rs:
        fh.write(r.to_bytes(32, 'little'))
nat = {'compiler': built, 'samples': len(rs), 'reps': REPS}
ns_list = []
nat_ok = False
if built:
    p = subprocess.run([exe, inp], capture_output=True, text=True, timeout=900)
    lines = p.stdout.splitlines()
    match = p.returncode == 0 and len(lines) == len(rs)
    opsn = True
    if match:
        for ln, cw in zip(lines, py_cw):
            fl = ln.split()
            ns_list.append(float(fl[0]))
            opsn = opsn and int(fl[1]) == T + L
            match = match and [int(x) for x in fl[2:]] == cw
    nat_ok = match and opsn
    nat.update({'returncode': p.returncode, 'lines': len(lines), 'matches_python': match, 'ops_constant': opsn})
check('N1_native_matches_python_and_constant_ops', nat_ok, nat)
if ns_list:
    srt = sorted(ns_list)
    n_mean = statistics.fmean(ns_list)
    n_p99 = srt[int(0.99 * (len(srt) - 1))]
    n_max = srt[-1]
else:
    n_mean = n_p99 = n_max = float('inf')
budget_host = pin['unrank_comps'] * ns_comp
budget_w14 = pin['unrank_comps'] * W14_STEP_NS
check('P3_unrank_charge_covers_native_host', n_mean <= budget_host and n_p99 <= budget_host,
      {'mean_ns': round(n_mean, 1), 'p99_ns': round(n_p99, 1), 'budget_ns': round(budget_host, 1)})
tight_comps = math.ceil(n_p99 / ns_comp) if ns_list else None
tight_charge = max(pin['witness_wu'], P_STEP * (pin['sha_comps'] + tight_comps)) if ns_list else None

# ---------------- ML-DSA calibration ----------------
import oqs
with oqs.Signature('ML-DSA-44') as sg:
    mpk = sg.generate_keypair()
    mm = hashlib.sha256(b'0414r3/mldsa').digest()
    msig = sg.sign(mm)
    for _ in range(20):
        sg.verify(mm, msig, mpk)
    mts = []
    mok = True
    for _ in range(400):
        t = time.perf_counter_ns()
        mok = sg.verify(mm, msig, mpk) and mok
        mts.append(time.perf_counter_ns() - t)
ml_ns = statistics.median(mts)
check('C0_mldsa_verifies', mok)
host_wu_per_comp = ML_WU * ns_comp / ml_ns
check('P1_price_covers_w14_native', P_STEP >= W14_ML_WU_PER_STEP)
check('P2_price_covers_host', P_STEP >= host_wu_per_comp, round(host_wu_per_comp, 3))
per_in_w14 = pin['sha_comps'] * W14_STEP_NS + n_mean
per_in_host = pin['sha_comps'] * ns_comp + n_mean
r_w14 = (per_in_w14 / pin['charge_wu']) / (W14_ML_NS / ML_WU)
r_host = (per_in_host / pin['charge_wu']) / (ml_ns / ML_WU)
check('B1_block_work_le_mldsa_w14', r_w14 <= 1.0, round(r_w14, 4))
check('B2_block_work_le_mldsa_host', r_host <= 1.0, round(r_host, 4))

# ---------------- live ----------------
TAG = hashlib.sha256(b'SIT-BIP-0414/digest').digest()


def H(m, cnt):
    cnt[0] += comps(len(m))
    return hashlib.sha256(m).digest()


def F(seed, i, j, x, cnt):
    return H(seed + i.to_bytes(2, 'big') + bytes((j, 0)) + x, cnt)


def chain(seed, i, x, start, n, cnt):
    for j in range(start, start + n):
        x = F(seed, i, j, x, cnt)
    return x


def keygen(master):
    cnt = [0]
    seed = hashlib.sha256(b'SIT0414/seed' + master).digest()[:SEED_B]
    sks = [hashlib.sha256(b'SIT0414/sk' + master + i.to_bytes(2, 'big')).digest() for i in range(L)]
    ends = [chain(seed, i, sks[i], 0, caps[i], cnt) for i in range(L)]
    return seed, sks, H(seed + b''.join(ends), cnt)


def codeword(pk, sighash, cnt):
    D = H(TAG + TAG + pk + sighash, cnt)
    return unrank(int.from_bytes(D, 'big') >> (NBITS - B_RANK), caps, suf, T)


def sign(key, sighash):
    seed, sks, pk = key
    cnt = [0]
    ds, _ = codeword(pk, sighash, cnt)
    return seed + b''.join(chain(seed, i, sks[i], 0, ds[i], cnt) for i in range(L)), ds


def verify(pk, sighash, item):
    cnt = [0]
    if len(item) != SEED_B + N * L:
        return False, 0, 0, 0
    seed = item[:SEED_B]
    ds, ops = codeword(pk, sighash, cnt)
    ends = []
    steps = 0
    for i in range(L):
        off = SEED_B + N * i
        ends.append(chain(seed, i, item[off:off + N], ds[i], caps[i] - ds[i], cnt))
        steps += caps[i] - ds[i]
    return H(seed + b''.join(ends), cnt) == pk, steps, cnt[0], ops


live = []
live_ok = True
det_ok = True
neg_ok = True
stale = []
for k in range(6):
    key = keygen(b'fx' + bytes([k]))
    sh = hashlib.sha256(b'0414r3/sighash' + bytes([k])).digest()
    t = time.perf_counter()
    item, ds = sign(key, sh)
    st = time.perf_counter() - t
    t = time.perf_counter()
    ok, steps, vc, ops = verify(key[2], sh, item)
    vt = time.perf_counter() - t
    live_ok = live_ok and ok and steps == pin['steps'] and vc == pin['sha_comps'] and ops == pin['unrank_ops'] and len(item) == pin['wire_B']
    item2, ds2 = sign(key, sh)
    det_ok = det_ok and item2 == item and ds2 == ds and count_dom(ds, caps, T) == 1
    bad = bytearray(item)
    bad[SEED_B + 5] ^= 1
    neg_ok = neg_ok and not verify(key[2], sh, bytes(bad))[0]
    neg_ok = neg_ok and not verify(key[2], hashlib.sha256(sh).digest(), item)[0]
    neg_ok = neg_ok and not verify(keygen(b'ot' + bytes([k]))[2], sh, item)[0]
    neg_ok = neg_ok and not verify(key[2], sh, item + bytes(4))[0]
    neg_ok = neg_ok and not verify(key[2], sh, item[:-1])[0]
    sh2 = hashlib.sha256(b'0414r3/restore' + bytes([k])).digest()
    _, ds3 = sign(key, sh2)
    mins = [min(a, b) for a, b in zip(ds, ds3)]
    fs = count_dom(mins, caps, T) - (2 if ds3 != ds else 1)
    stale.append({'forgeries_beyond_both': fs, 'log2': round(math.log2(fs), 2) if fs > 0 else None})
    live.append({'ok': ok, 'verify_steps': steps, 'verify_sha_comps': vc, 'unrank_ops': ops,
                 'sign_ms_py': round(st * 1000, 3), 'verify_ms_py': round(vt * 1000, 3)})
log('live', live)
log('stale restore', stale)
check('L1_live_constant_steps_compressions_ops', live_ok)
check('L2_negatives_reject_incl_r2_length', neg_ok)
check('D1_same_digest_identical_bytes_zero_new_forgeries', det_ok)
check('R0_distinct_digest_reuse_still_forges_wallet_rule_needed', all(x['forgeries_beyond_both'] > 0 for x in stale),
      min(x['log2'] for x in stale if x['log2'] is not None))

# ---------------- Z3 ----------------
d = [Int('d%d' % i) for i in range(L)]
e = [Int('e%d' % i) for i in range(L)]
s1 = Solver()
for i in range(L):
    s1.add(d[i] >= 0, d[i] <= caps[i], e[i] >= d[i], e[i] <= caps[i])
s1.add(Sum(d) == T, Sum(e) == T, Or([e[i] != d[i] for i in range(L)]))
z_forge = str(s1.check())
s2 = Solver()
for i in range(L):
    s2.add(d[i] >= 0, d[i] <= caps[i])
s2.add(Sum(d) == T, Sum([caps[i] - d[i] for i in range(L)]) != pin['steps'])
z_vary = str(s2.check())
check('Z1_no_chain_advance_forgery_constant_work', z_forge == 'unsat' and z_vary == 'unsat', {'forge': z_forge, 'vary': z_vary})

# ---------------- comparisons ----------------
check('C1_pinned_below_fifth_of_slh', pin['charge_wu'] * 5 < SLH_WU, pin['charge_wu'])
check('S1_rank_bits_grover_ge_112', B_RANK // 2 >= 112, B_RANK // 2)

RULE = f'''SIT-BIP-0414 R3 (deterministic fixed-sum Winternitz leaf, committed 32-byte key K)
1. Profile: logw={logw}, w={w}, L={L} digits. Digit i < L-1 has {logw} bits; digit L-1 has {last} bits. cap_i = 2^bits_i - 1. S = {S}. T = {T}. N_0(T) >= 2^240.
2. Witness item, exactly {pin['wire_B']} bytes: pk_seed[16] || s_0 .. s_(L-1) [32 bytes each]. No counter. Any other length fails.
3. D = SHA256(t || t || K || sighash), t = SHA256(SIT-BIP-0414/digest). sighash is the BIP-341 SIGHASH_DEFAULT digest; a hash_type byte present fails. Fee bumps use CPFP.
4. r = int(D, big-endian) >> 16. N_i(s) = number of (d_i..d_(L-1)) with 0 <= d_j <= cap_j summing to s. rem = T. For i = 0..L-1: for d = 0..min(cap_i, rem), if r < N_(i+1)(rem - d) set d_i = d and stop, else r -= N_(i+1)(rem - d). rem -= d_i. This is exactly T + L = {T + L} compare steps.
5. F(i, j, v) = SHA256(pk_seed || u16be(i) || u8(j) || 0x00 || v), 52 bytes, one compression. e_i = F applied for j = d_i .. cap_i - 1, starting from s_i.
6. Accept iff SHA256(pk_seed || e_0 || .. || e_(L-1)) = K.
7. Charged weight per input: max(witness item WU, 16 x C), C = (S - T) + {pin['pk_comps']} + {DIGEST_COMPS} + ceil((T + L)/4) = {pin['total_comps']} compressions, giving {pin['charge_wu']} WU.
8. Wallet policy (not consensus): commit a 0414 leaf only beside a stateless restore leaf (SLH-DSA-128s or ML-DSA-44) in the same script tree. A restored wallet never signs a 0414 leaf.
'''
rule_sha = hashlib.sha256(RULE.encode()).hexdigest()

out = {
    'rule': 'SIT-BIP-0414-R3',
    'rule_text': RULE,
    'rule_sha256': rule_sha,
    'pinned': pin,
    'alternative_224_rank_bits': alt,
    'delta_vs_r2_wu': pin['charge_wu'] - R2_PIN_WU,
    'native_unrank': {'mean_ns': n_mean, 'p99_ns': n_p99, 'max_ns': n_max, 'budget_ns_host': budget_host,
                      'budget_ns_w14': budget_w14, 'ns_per_op_mean': n_mean / (T + L),
                      'tight_unrank_comps_host_p99': tight_comps, 'tight_charge_wu': tight_charge,
                      'table_B': pin['table_B'], **nat},
    'calibration': {'ns_per_comp_host': round(ns_comp, 3), 'mldsa44_ns_host_incl_python': ml_ns,
                    'host_wu_per_comp': round(host_wu_per_comp, 4)},
    'block': {'inputs_per_block': BLOCK_WU // pin['charge_wu'], 'charge_over_mldsa': round(pin['charge_wu'] / ML_WU, 4),
              'slh_over_charge': round(SLH_WU / pin['charge_wu'], 2),
              'work_ratio_vs_mldsa_w14': round(r_w14, 4), 'work_ratio_vs_mldsa_host': round(r_host, 4)},
    'toys': toys,
    'live': live,
    'stale_restore_distinct_digests': stale,
    'z3': {'chain_advance_forgery': z_forge, 'steps_vary': z_vary},
    'sweep': rows,
    'checks': CHECKS,
    'scope': 'Own reference fixed-sum Winternitz (SHA-256, n=32, 16-byte pk_seed) with lexicographic unranking of the top 240 digest bits. SHA compressions counted per call without midstate caching. Unrank charged at 4 compare/subtract steps per compression and checked against a native C unranker on this host only. The unrank table is a per-profile constant. One-time key: distinct-digest reuse after a stale restore remains forgeable and is handled by wallet policy, not consensus. No Core acceptance test. Frozen v1.2 table unchanged; Winternitz has no entry in it.',
    'runtime_s': round(time.time() - T0, 2),
}
allok = all(CHECKS.values())
out['verdict'] = 'SIT0414_R3_DETERMINISTIC_UNRANK' if allok else 'SIT0414_R3_FAIL'
print(json.dumps(out, indent=1, sort_keys=True, default=str))
if allok:
    print('PASS: SIT-BIP-0414 R3 | w=%d L=%d T=%d | %d steps + %d unrank ops | %d WU/input (%.3fx ML-DSA, %d/block, R2 delta %+d) | item %d B | unrank p99 %.0f ns vs budget %.0f ns | stale-restore min log2 forgeries %.1f | rule %s' % (
        w, L, T, pin['steps'], pin['unrank_ops'], pin['charge_wu'], pin['charge_wu'] / ML_WU, BLOCK_WU // pin['charge_wu'],
        pin['charge_wu'] - R2_PIN_WU, pin['wire_B'], n_p99, budget_host,
        min(x['log2'] for x in stale if x['log2'] is not None), rule_sha[:12]))
    sys.exit(0)
print('FAIL: SIT-BIP-0414 R3', [k for k, v in CHECKS.items() if not v])
sys.exit(1)
