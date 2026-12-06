#!/usr/bin/env python3
'''SIT-BIP-0001 W4: OP_CAT hash-chain payments against the stock tapscript hash envelope.

Question. Turns 2121 and 2124 built OP_CAT Lamport and Winternitz payments that authorize with
SHA-256 chains, and Turn 2132 asked how much hashing the checksum allows. R6.5 prices PQ
signature checks against Falcon. Hash opcodes are stock BIP-342: OP_SHA256 and OP_HASH256 cost
one witness byte each and draw no sigop budget. Must SIT-BIP-0002 charge these payments?

Rule text (W4, 0 consensus bytes):
  W4.1 A tapscript that authorizes with hash chains (Lamport or Winternitz, under any future
       OP_CAT) receives no R6.5 charge. Its witness bytes are its price.
  W4.2 Each executed hash opcode is a script byte, so executed <= static hash opcodes <=
       script bytes < transaction weight. Its hash work per WU can never exceed a stock
       OP_SHA256 chain on 32 B items, which every node accepts today.
  W4.3 The SIT-BIP-0001 1.2x honest-work cap bounds work that SIT-BIP-0002 adds. Block work
       under the fork is at most 4,000,000 WU x max(stock density, R6.5 density). While the
       stock hash density exceeds the Falcon density, the fork adds nothing above the stock
       worst case.

Method.
  A. Rerun Turn 2124 unchanged and read its three payment rows.
  B. Exact worst-case executed hashes per radix by dynamic programming over all 32-byte
     scalars with the 16-bit checksum, cross-checked by sampling.
  C. One pinned core, native C loop: Falcon-padded-512 verification (stock liboqs, 64 keys) and
     SHA-256 of 32 B and 520 B through liboqs and, if present, OpenSSL, shuffled in each of 15
     rounds. Stock layouts: chained OP_SHA256 (1 WU per 32 B hash), chained OP_HASH256, and
     OP_3DUP followed by 3x(OP_HASHx OP_DROP) on three 520 B items (7 WU per 3 hashes).
  D. Z3: W4.2 as a lemma, plus the W4.3 mixture bound and its tightness.
Ignored, which lowers the stock work: OP_DUP copy cost, interpreter dispatch, sighash, and the
payment's single BIP-340 check, which the stock BIP-342 sigop budget already prices.
'''
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
import random
import statistics
import subprocess
import sys
import tempfile
import time
import warnings
from fractions import Fraction as Fr
from pathlib import Path

warnings.filterwarnings('ignore')
import numpy as np
import oqs
import z3

T0 = time.time()
ROOT = Path(__file__).resolve().parents[2]
SURVEY = ROOT / 'implementation' / 'crypto' / 'op_cat_winternitz_payment_radices.py'
WU = 4_000_000
RESERVE = 1600
FA_CHARGE = 1471
HONEST_FA = 2306
CAP = Fr(6, 5)
PQ_LIMIT = CAP * FA_CHARGE * HONEST_FA / WU
FROZEN = {'FA': 1471, 'FE': 1641, 'ML': 3907, 'SLH': 28105}
F1_MATCHED_MAX = {'FA': 1.0, 'ML': 0.180768, 'SLH': 0.746961}
KEYS, FA_PASSES, ROUNDS = 64, 4, 15
N_HASH = {0: 100_000, 1: 40_000, 2: 40_000}
STOCK = ['chain_sha256_32B', 'chain_hash256_32B', '3dup_sha256_520B', '3dup_hash256_520B']
fails, notes = [], []
KEEP = []

NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include <time.h>
typedef struct OQS_SIG OQS_SIG;
typedef int (*verify_fn)(const OQS_SIG *, const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);
typedef void (*oqs_sha_fn)(uint8_t *, const uint8_t *, size_t);
typedef unsigned char *(*ossl_sha_fn)(const unsigned char *, size_t, unsigned char *);
typedef void (*any_fn)(void);
struct row { const uint8_t *key, *message, *sig; size_t sig_len; };

static int64_t cpu_ns(void) {
    struct timespec ts;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) != 0) return -1;
    return (int64_t)ts.tv_sec * 1000000000LL + (int64_t)ts.tv_nsec;
}

static void sha(int impl, any_fn fn, uint8_t *md, const uint8_t *d, size_t n) {
    if (impl == 0) ((oqs_sha_fn)fn)(md, d, n);
    else ((ossl_sha_fn)fn)(d, n, md);
}

int64_t time_falcon(verify_fn verify, const OQS_SIG *ctx, const struct row *rows,
                    size_t count, size_t passes, int *failures) {
    int bad = 0;
    int64_t t0 = cpu_ns();
    for (size_t p = 0; p < passes; ++p)
        for (size_t i = 0; i < count; ++i)
            bad += verify(ctx, rows[i].message, 32, rows[i].sig, rows[i].sig_len, rows[i].key) != 0;
    int64_t t1 = cpu_ns();
    *failures = bad;
    return (t0 < 0 || t1 < 0) ? -1 : t1 - t0;
}

int64_t time_hash(int impl, any_fn fn, int mode, size_t n, uint8_t *out, const uint8_t *seed) {
    uint8_t item[520], h[32], t[32];
    memcpy(item, seed, 520);
    memcpy(h, seed, 32);
    int64_t t0 = cpu_ns();
    for (size_t i = 0; i < n; ++i) {
        if (mode == 0) { sha(impl, fn, t, h, 32); memcpy(h, t, 32); }
        else if (mode == 1) { sha(impl, fn, h, item, 520); }
        else { sha(impl, fn, t, item, 520); sha(impl, fn, h, t, 32); }
    }
    int64_t t1 = cpu_ns();
    memcpy(out, h, 32);
    return (t0 < 0 || t1 < 0) ? -1 : t1 - t0;
}
'''


class Row(ct.Structure):
    _fields_ = [('key', ct.c_char_p), ('message', ct.c_char_p),
                ('sig', ct.c_char_p), ('sig_len', ct.c_size_t)]


def need(c, m):
    if not c:
        fails.append(m)
    return bool(c)


def log(m):
    print(f'[w4 {time.time() - T0:7.2f}s] {m}', file=sys.stderr, flush=True)


def sha(b):
    return hashlib.sha256(b).digest()


def q(x):
    x = Fr(x).limit_denominator(10 ** 12)
    return z3.Q(x.numerator, x.denominator)


def digit_sum(v, bits):
    mask = (1 << bits) - 1
    return sum((v >> s) & mask for s in range(0, 8, bits))


def survey():
    p = subprocess.run([sys.executable, str(SURVEY)], capture_output=True, text=True, timeout=300, cwd=str(ROOT))
    need(p.returncode == 0, f'T2124 rc {p.returncode}: {p.stderr[-400:]}')
    rec = None
    for line in reversed(p.stdout.splitlines()):
        line = line.strip()
        if line.startswith('{'):
            rec = json.loads(line)
            break
    need(rec is not None and rec.get('status') == 'PASS', 'T2124 receipt missing or not PASS')
    rows = {r['radix']: r for r in (rec or {}).get('payment_rows', [])}
    need(sorted(rows) == [4, 16, 256], f'T2124 radices {sorted(rows)}')
    return rows


def max_exec(bits):
    ds = np.array([digit_sum(v, bits) for v in range(256)], dtype=np.int64)
    neg = -10 ** 9
    dp = np.full(8161, neg, dtype=np.int64)
    dp[0] = 0
    for _ in range(32):
        new = np.full(8161, neg, dtype=np.int64)
        for v in range(256):
            cand = np.full(8161, neg, dtype=np.int64)
            cand[v:] = dp[:8161 - v] + ds[v]
            np.maximum(new, cand, out=new)
        dp = new
    best, arg = -1, None
    for s in range(8161):
        if dp[s] < 0:
            continue
        c = 8160 - s
        tot = int(dp[s]) + int(ds[c >> 8]) + int(ds[c & 255])
        if tot > best:
            best, arg = tot, s
    return best, arg


def sample_max(bits, rng):
    top = 0
    for i in range(6000):
        lo = 0 if i % 2 == 0 else 200
        sc = [rng.randrange(lo, 256) for _ in range(32)]
        c = 8160 - sum(sc)
        tot = sum(digit_sum(v, bits) for v in sc) + digit_sum(c >> 8, bits) + digit_sum(c & 255, bits)
        top = max(top, tot)
    return top


def falcon_rows():
    keep = []
    for i in range(KEYS):
        msg = sha(f'Sitoshi/W4/falcon/{i}'.encode())
        with oqs.Signature('Falcon-padded-512') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            ok = signer.verify(msg, sig, pk)
            bad = signer.verify(bytes([msg[0] ^ 1]) + msg[1:], sig, pk)
        need(ok and not bad, f'falcon fixture {i}')
        keep.append((pk, msg, sig, len(sig)))
    tampered = list(keep)
    pk, msg, sig, n = tampered[0]
    tampered[0] = (pk, bytes([msg[0] ^ 1]) + msg[1:], sig, n)
    KEEP.extend([keep, tampered])
    good = (Row * KEYS)(*(Row(*r) for r in keep))
    bad = (Row * KEYS)(*(Row(*r) for r in tampered))
    KEEP.extend([good, bad])
    return good, bad


def liboqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        f = line.split(maxsplit=5)
        if len(f) == 6 and Path(f[5]).name.startswith('liboqs.so'):
            try:
                paths.add(str(Path(f[5]).resolve(strict=True)))
            except OSError:
                pass
    source = 'proc_maps'
    if len(paths) != 1:
        handle = getattr(oqs.oqs, '_liboqs', None)
        if handle is None and callable(getattr(oqs.oqs, 'native', None)):
            handle = oqs.oqs.native()
        if handle is None or not getattr(handle, '_name', None):
            raise RuntimeError(f'liboqs not located: {paths}')
        paths, source = {handle._name}, 'oqs_handle'
    path = paths.pop()
    lib = ct.CDLL(path)
    lib.OQS_SIG_new.argtypes = [ct.c_char_p]
    lib.OQS_SIG_new.restype = ct.c_void_p
    lib.OQS_SIG_free.argtypes = [ct.c_void_p]
    lib.OQS_SIG_free.restype = None
    return lib, path, source


def build(tmp):
    src, so = tmp / 'w4.c', tmp / 'w4.so'
    src.write_text(NATIVE, encoding='ascii')
    p = subprocess.run(['cc', '-std=c11', '-O2', '-Wall', '-Wextra', '-Werror', '-fPIC', '-shared', str(src), '-o', str(so)],
                       capture_output=True, text=True)
    if p.returncode != 0:
        raise RuntimeError('cc failed: ' + p.stderr[-800:])
    nat = ct.CDLL(str(so))
    nat.time_falcon.argtypes = [ct.c_void_p, ct.c_void_p, ct.POINTER(Row), ct.c_size_t, ct.c_size_t, ct.POINTER(ct.c_int)]
    nat.time_falcon.restype = ct.c_int64
    nat.time_hash.argtypes = [ct.c_int, ct.c_void_p, ct.c_int, ct.c_size_t, ct.c_char_p, ct.c_char_p]
    nat.time_hash.restype = ct.c_int64
    return nat


def hash_impls(lib, nat, seed):
    cands = {}
    try:
        cands['liboqs'] = (0, ct.cast(lib.OQS_SHA2_sha256, ct.c_void_p).value)
    except AttributeError:
        notes.append('liboqs exports no OQS_SHA2_sha256')
    name = ctypes.util.find_library('crypto')
    if name:
        try:
            crypto = ct.CDLL(name)
            KEEP.append(crypto)
            cands['openssl'] = (1, ct.cast(crypto.SHA256, ct.c_void_p).value)
        except (OSError, AttributeError):
            notes.append(f'libcrypto {name} has no SHA256')
    out = ct.create_string_buffer(32)
    h = seed[:32]
    for _ in range(1000):
        h = sha(h)
    good = {}
    for nm, (code, fn) in cands.items():
        ok = nat.time_hash(code, fn, 0, 1000, out, seed) > 0 and out.raw == h
        ok = ok and nat.time_hash(code, fn, 1, 3, out, seed) > 0 and out.raw == sha(seed)
        ok = ok and nat.time_hash(code, fn, 2, 3, out, seed) > 0 and out.raw == sha(sha(seed))
        if ok:
            good[nm] = (code, fn)
        else:
            notes.append(f'{nm} SHA-256 output mismatch; dropped')
    need(len(good) >= 1, 'no native SHA-256 implementation matched hashlib')
    return good


def derive(s, impl, worst):
    fa_wu = s['FA'] / FA_CHARGE
    s32, s520, h520 = s[impl + ':0'], s[impl + ':1'], s[impl + ':2']
    per_wu = {'chain_sha256_32B': s32, 'chain_hash256_32B': 2 * s32,
              '3dup_sha256_520B': 3 * s520 / 7, '3dup_hash256_520B': 3 * h520 / 7}
    dens = {k: v / fa_wu for k, v in per_wu.items()}
    honest = HONEST_FA * s['FA']
    blocks = {k: (WU - RESERVE) * v / honest for k, v in per_wu.items()}
    for radix, w in worst.items():
        dens[f'wots_r{radix}_worst'] = w['max_executed'] * s32 / w['weight_WU'] / fa_wu
        dens[f'wots_r{radix}_fixture'] = w['fixture_executed'] * s32 / w['weight_WU'] / fa_wu
        blocks[f'wots_r{radix}_worst'] = ((WU - RESERVE) // w['weight_WU']) * w['max_executed'] * s32 / honest
    return dens, blocks


def z3_lemmas(t32, ds, dpq):
    res = {}
    s = z3.Solver()
    s.set('timeout', 30000)
    ne, ns, sb, w = z3.Ints('ne ns sb w')
    s.add(ne >= 0, ne <= ns, ns <= sb, sb < w)
    s.add(z3.ToReal(ne) * q(t32) > z3.ToReal(w) * q(t32))
    res['Z1_w42_hash_per_wu_above_stock_chain'] = str(s.check())
    wp, wsk = z3.Reals('wp wsk')
    m = max(ds, dpq)
    for tag, bound in (('Z2_mixture_above_max', m), ('Z3_mixture_above_max_minus_1e-6', m * (1 - 1e-6))):
        s = z3.Solver()
        s.set('timeout', 30000)
        s.add(wp >= 0, wsk >= 0, wp + wsk <= WU)
        s.add(wp * q(dpq) + wsk * q(ds) > WU * q(bound))
        res[tag] = str(s.check())
    return res


def main():
    rows = survey()
    if fails:
        print(json.dumps({'fails': fails}, indent=1))
        print('FAIL: W4 | T2124 rerun failed')
        sys.exit(1)
    log('T2124 rerun PASS ' + str({r: (rows[r]['weight_WU'], rows[r]['script_SHA256_executed']) for r in rows}))
    rng = random.Random(2137)
    worst = {}
    for bits, radix in ((2, 4), (4, 16), (8, 256)):
        best, arg = max_exec(bits)
        row = rows[radix]
        static = row['script_SHA256_static_upper_bound']
        sampled = sample_max(bits, rng)
        worst[radix] = {'max_executed': best, 'argmax_byte_sum': arg, 'static_bound': static,
                        'sampled_max': sampled, 'fixture_executed': row['script_SHA256_executed'],
                        'script_B': row['script_B'], 'weight_WU': row['weight_WU'],
                        'max_executed_per_WU': round(best / row['weight_WU'], 6)}
        need(sampled <= best, f'r{radix}: sample {sampled} beats DP {best}')
        need(row['script_SHA256_executed'] <= best, f'r{radix}: fixture beats DP')
        need(best <= static <= row['script_B'] < row['weight_WU'], f'r{radix}: W4.2 byte chain broken')
    need(worst[256]['max_executed'] == 8160, 'radix-256 worst case is not 8160')
    log('worst-case executed ' + str({r: (w['max_executed'], w['static_bound']) for r, w in worst.items()}))

    good, bad = falcon_rows()
    lib, path, source = liboqs()
    with tempfile.TemporaryDirectory() as td:
        nat = build(Path(td))
        seed = b''.join(sha(b'Sitoshi/W4/item/' + bytes([i])) for i in range(17))[:520]
        impls = hash_impls(lib, nat, seed)
        ctx = lib.OQS_SIG_new(b'Falcon-padded-512')
        need(bool(ctx), 'OQS_SIG_new Falcon failed')
        verify = ct.cast(lib.OQS_SIG_verify, ct.c_void_p).value
        nf = ct.c_int(0)
        need(nat.time_falcon(verify, ctx, good, KEYS, 1, ct.byref(nf)) > 0 and nf.value == 0, 'native falcon rejects valid')
        need(nat.time_falcon(verify, ctx, bad, KEYS, 1, ct.byref(nf)) > 0 and nf.value == 1, 'native falcon tamper control')
        if fails:
            print(json.dumps({'fails': fails, 'notes': notes}, indent=1))
            print('FAIL: W4 | controls')
            sys.exit(1)
        saved = os.sched_getaffinity(0)
        aff = sorted(saved)
        cpu = aff[len(aff) // 2]
        os.sched_setaffinity(0, {cpu})
        out = ct.create_string_buffer(32)
        tasks = [('FA', None)] + [(nm, mode) for nm in impls for mode in (0, 1, 2)]
        samples = []
        try:
            for r in range(ROUNDS + 1):
                order = tasks[:]
                rng.shuffle(order)
                smp = {}
                for nm, mode in order:
                    if nm == 'FA':
                        e = nat.time_falcon(verify, ctx, good, KEYS, FA_PASSES, ct.byref(nf))
                        need(e > 0 and nf.value == 0, 'falcon timing round failed')
                        smp['FA'] = e / (KEYS * FA_PASSES)
                    else:
                        code, fn = impls[nm]
                        e = nat.time_hash(code, fn, mode, N_HASH[mode], out, seed)
                        need(e > 0, 'hash timing failed')
                        smp[f'{nm}:{mode}'] = e / N_HASH[mode]
                if r > 0:
                    samples.append(smp)
        finally:
            os.sched_setaffinity(0, saved)
            lib.OQS_SIG_free(ctx)
    need(len(samples) == ROUNDS, 'round count')
    fa_med = statistics.median(s['FA'] for s in samples)
    per_impl = {}
    for nm in impls:
        rd = [derive(s, nm, worst) for s in samples]
        dens = {k: round(statistics.median(d[k] for d, _ in rd), 6) for k in rd[0][0]}
        blocks = {k: round(statistics.median(b[k] for _, b in rd), 6) for k in rd[0][1]}
        per_impl[nm] = {'sha32_ns_med': round(statistics.median(s[nm + ':0'] for s in samples), 2),
                        'sha520_ns_med': round(statistics.median(s[nm + ':1'] for s in samples), 2),
                        'density_vs_falcon': dens, 'block_x_honest': blocks,
                        'stock_max_density': max(dens[k] for k in STOCK),
                        'wots_worst_max_density': max(dens[f'wots_r{r}_worst'] for r in worst)}
    fast = min(per_impl, key=lambda n: per_impl[n]['stock_max_density'])
    ds = per_impl[fast]['stock_max_density']
    dpq = max(F1_MATCHED_MAX.values())
    t32 = per_impl[fast]['sha32_ns_med']
    need(t32 > 0 and fa_med > 0, 'non-positive timing')
    zr = z3_lemmas(t32, ds, dpq)
    need(zr['Z1_w42_hash_per_wu_above_stock_chain'] == 'unsat', 'Z1 W4.2 lemma not unsat')
    need(zr['Z2_mixture_above_max'] == 'unsat', 'Z2 mixture bound not unsat')
    need(zr['Z3_mixture_above_max_minus_1e-6'] == 'sat', 'Z3 mixture bound not tight')
    for nm, v in per_impl.items():
        for r in worst:
            need(v['density_vs_falcon'][f'wots_r{r}_worst'] <= v['density_vs_falcon']['chain_sha256_32B'] * (1 + 1e-9),
                 f'{nm} r{r}: payment density above stock chain')
    fork_adds_nothing = ds > dpq
    verdict = ('W4_OPCAT_HASH_PAYMENTS_INSIDE_STOCK_ENVELOPE_FORK_ADDS_NOTHING' if fork_adds_nothing
               else 'W4_OPCAT_HASH_PAYMENTS_INSIDE_STOCK_ENVELOPE_PQ_TABLE_BINDS')
    findings = []
    if ds > float(PQ_LIMIT):
        findings.append(f'W4-N1: stock hash density {ds:.3f}x Falcon (fastest SHA, {fast}) exceeds the PQ limit {float(PQ_LIMIT):.6f}; the 1.2x cap must be read as a cap on work the fork adds (W4.3).')
    wmax = max(v['wots_worst_max_density'] for v in per_impl.values())
    if wmax > 1:
        findings.append(f'W4-N2: worst OP_CAT Winternitz payment hashes at {wmax:.3f}x Falcon density, but below the stock chain it is made of; no R6.5 charge (W4.1).')
    receipt = {
        'rule': ['W4.1 no R6.5 charge for hash-chain tapscripts', 'W4.2 executed <= static <= script bytes < weight',
                 'W4.3 block work <= 4 MWU x max(stock density, R6.5 density)'],
        'consensus_bytes': 0, 'frozen_v12_unchanged': FROZEN,
        't2124_source_sha256': hashlib.sha256(SURVEY.read_bytes()).hexdigest(),
        'worst_case_executed': worst, 'cpu': cpu, 'liboqs': path, 'liboqs_located_by': source,
        'hash_impls': sorted(impls), 'falcon_verify_ns_med': round(fa_med, 2),
        'per_impl': per_impl, 'conservative_impl': fast, 'stock_density_conservative': ds,
        'pq_density_f1_matched_max': dpq, 'pq_limit': float(PQ_LIMIT), 'z3': zr,
        'findings': findings, 'notes': notes, 'fails': fails, 'verdict': verdict,
        'scope': 'One host, one pinned core, 15 shuffled rounds, stock liboqs Falcon and SHA-256 via liboqs/OpenSSL. Bitcoin Core uses its own SHA-256; dispatch, OP_DUP copies and sighash are not timed. Not a hardware-wide bound.',
        'runtime_s': round(time.time() - T0, 2)}
    print(json.dumps(receipt, indent=1, sort_keys=True))
    log(f'falcon {fa_med:.0f} ns | stock max density {ds:.3f} ({fast}) | wots worst {wmax:.3f} | z3 {zr}')
    if fails:
        print('FAIL: W4 | ' + verdict + ' | ' + json.dumps(fails))
        sys.exit(1)
    print('PASS: W4 | ' + verdict + ' | ' + json.dumps({'stock_density': ds, 'wots_worst_density': wmax, 'radix256_max_exec': worst[256]['max_executed']}))


if __name__ == '__main__':
    main()
