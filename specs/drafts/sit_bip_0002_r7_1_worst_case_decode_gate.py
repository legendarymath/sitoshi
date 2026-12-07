#!/usr/bin/env python3
'''SIT-BIP-0002 R7.1: worst-case native decode gate for the ML-DSA-44 relay hint codec.

R7 (T2441) chose Elias-Fano (EF) from archived MEDIAN native decode times (T2433 harness) divided by
a Python-wrapper verify time (T2437). The relaying peer chooses the hint set, so the median over
honest signatures is the wrong statistic. R7.1 amends R7.3:

  R7.1a A relay codec is admissible only if its slowest per-shape median native decode time is
        <= 5% of median native OQS_SIG_verify(ML-DSA-44) on the same pinned core in the same
        alternating rounds. Shapes: every hint count n = 0..80 as the top-packed set
        {1024-n..1023} and as 64 distinct random sets, plus the fresh payment corpus.
  R7.1b Its decoder uses <= 65,536 B of static tables.
  R7.1c Its native decoder accepts exactly the records the reference decoder accepts and rebuilds
        byte-identical 2,420 B signatures.
  R7.1d Among admissible codecs plus 'native' (send the 2,420 B signature unchanged), relay uses the
        one with the fewest bytes on the fresh corpus.
No wire format, consensus byte or R6.5 price changes (Z4 freeze 535d800c00b75bd4).
'''
import ctypes as ct
import importlib.util
import json
import os
import random
import statistics
import subprocess
import sys
import tempfile
import time
import traceback
from pathlib import Path

import oqs

T0 = time.time()
HERE = Path(__file__).resolve().parent
R7_PATH = HERE / 'sit_bip_0002_r7_mldsa44_ef_relay_codec.py'
ALG = 'ML-DSA-44'
U, OMEGA, K = 1024, 80, 4
SIG_BYTES, HINT_OFF, PK_BYTES = 2420, 2336, 1312
EF_MAX_RECORD = 2393
ROUNDS, VREPS, DREPS, BATCH, PAYMENTS = 12, 8, 20, 64, 96
SHARE_MAX, TABLE_MAX = 0.05, 65536
NAMES = {0: 'elias_fano', 1: 'trim'}
ARCHIVED = {
    'colex_ranked_T2442': {'table_bytes': 4653992, 'table_init_thread_ns': 2646540, 'max_body_bytes': 2387},
    'remaining_count_rans_T2433': {'median_share_of_stock': 0.1221},
    'ranked_field_python_T2437': {'median_share_of_stock': 18.3693},
}
CHECKS = []
LIB = None
R = None

NATIVE = r'''
#include <stdint.h>
#include <string.h>
#include <time.h>
#include <oqs/oqs.h>
#define U 1024
#define OMEGA 80
#define KK 4
#define HINT_OFF 2336
#define SIG_BYTES 2420
#define MAXREC 2393
#define PKB 1312

static OQS_SIG *S = 0;
volatile uint8_t sink;

static inline int lowb(int n) { return 31 - __builtin_clz((unsigned)(U / n)); }

static inline uint64_t win(const uint8_t *b, size_t idx) {
  const uint8_t *p = b + (idx >> 3);
  uint64_t w = ((uint64_t)p[0] << 56) | ((uint64_t)p[1] << 48) | ((uint64_t)p[2] << 40) | ((uint64_t)p[3] << 32) |
               ((uint64_t)p[4] << 24) | ((uint64_t)p[5] << 16) | ((uint64_t)p[6] << 8) | (uint64_t)p[7];
  return w << (idx & 7);
}

int c_ef_enc(const uint16_t *pos, int n, uint8_t *out) {
  out[0] = (uint8_t)n;
  if (n == 0) return 1;
  int l = lowb(n); size_t bit = 0; uint8_t *b = out + 1;
  memset(b, 0, 64);
  for (int i = 0; i < n; i++)
    for (int k = l - 1; k >= 0; k--) { if ((pos[i] >> k) & 1) b[bit >> 3] |= (uint8_t)(0x80 >> (bit & 7)); bit++; }
  int prev = 0;
  for (int i = 0; i < n; i++) {
    int hi = pos[i] >> l; bit += (size_t)(hi - prev);
    b[bit >> 3] |= (uint8_t)(0x80 >> (bit & 7)); bit++; prev = hi;
  }
  return 1 + (int)((bit + 7) >> 3);
}

int c_ef_dec(const uint8_t *r, int len, uint16_t *pos) {
  if (len < 1 || len > 57) return -1;
  int n = r[0];
  if (n > OMEGA) return -1;
  if (n == 0) return len == 1 ? 0 : -1;
  int l = lowb(n);
  size_t nb = (size_t)(len - 1) * 8;
  if (nb < (size_t)n * (size_t)l) return -1;
  uint8_t b[80]; memset(b, 0, sizeof b); memcpy(b, r + 1, (size_t)(len - 1));
  size_t idx = 0;
  for (int i = 0; i < n; i++) { pos[i] = (uint16_t)(win(b, idx) >> (64 - l)); idx += (size_t)l; }
  int hi = 0;
  for (int c = 0; c < n; c++) {
    for (;;) {
      if (idx >= nb) return -1;
      uint64_t w = win(b, idx);
      if (w == 0) { hi += 56; idx += 56; if ((hi << l) >= U) return -1; continue; }
      int z = __builtin_clzll(w);
      if (z) { hi += z; idx += (size_t)z; if ((hi << l) >= U) return -1; if (idx >= nb) return -1; }
      break;
    }
    int p = (hi << l) | pos[c];
    if (p >= U) return -1;
    pos[c] = (uint16_t)p; idx++;
  }
  for (int i = 1; i < n; i++) if (pos[i - 1] >= pos[i]) return -1;
  size_t need = (idx + 7) >> 3;
  if (need != (size_t)(len - 1)) return -1;
  if ((idx & 7) && (b[need - 1] & (0xFF >> (idx & 7)))) return -1;
  return n;
}

static void pack(const uint16_t *pos, int n, uint8_t *h) {
  memset(h, 0, OMEGA + KK); int j = 0;
  for (int i = 0; i < KK; i++) {
    while (j < n && (pos[j] >> 8) == i) { h[j] = (uint8_t)(pos[j] & 255); j++; }
    h[OMEGA + i] = (uint8_t)j;
  }
}

int c_ef_from(const uint8_t *rec, int len, uint8_t *sig) {
  if (len < HINT_OFF + 1 || len > MAXREC) return 0;
  uint16_t pos[OMEGA];
  int n = c_ef_dec(rec + HINT_OFF, len - HINT_OFF, pos);
  if (n < 0) return 0;
  memcpy(sig, rec, HINT_OFF); pack(pos, n, sig + HINT_OFF); return 1;
}

int c_trim_from(const uint8_t *rec, int len, uint8_t *sig) {
  if (len < HINT_OFF + KK || len > SIG_BYTES) return 0;
  int n = len - HINT_OFF - KK; const uint8_t *body = rec + HINT_OFF; const uint8_t *cnt = rec + len - KK;
  if (cnt[KK - 1] != n) return 0;
  int idx = 0;
  for (int i = 0; i < KK; i++) {
    int c = cnt[i];
    if (c < idx || c > OMEGA) return 0;
    for (int j = idx + 1; j < c; j++) if (body[j - 1] >= body[j]) return 0;
    idx = c;
  }
  memcpy(sig, rec, HINT_OFF); memcpy(sig + HINT_OFF, body, (size_t)n);
  memset(sig + HINT_OFF + n, 0, (size_t)(OMEGA - n)); memcpy(sig + HINT_OFF + OMEGA, cnt, KK);
  return 1;
}

static inline int64_t tns(void) {
  struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID, &t);
  return (int64_t)t.tv_sec * 1000000000LL + t.tv_nsec;
}

int c_init(void) {
  if (!S) S = OQS_SIG_new(OQS_SIG_alg_ml_dsa_44);
  return S && S->length_signature == SIG_BYTES && S->length_public_key == PKB;
}

int c_verify(const uint8_t *m, const uint8_t *sig, int slen, const uint8_t *pk) {
  return OQS_SIG_verify(S, m, 32, sig, (size_t)slen, pk) == OQS_SUCCESS;
}

typedef int (*fromfn)(const uint8_t *, int, uint8_t *);
static fromfn pick(int codec) { return codec == 0 ? c_ef_from : c_trim_from; }

int64_t c_time_from(int codec, const uint8_t *recs, const int *lens, int cnt, int stride, int reps, int *ok) {
  fromfn f = pick(codec); uint8_t sig[SIG_BYTES]; int good = 0; uint8_t acc = 0;
  memset(sig, 0, sizeof sig);
  int64_t t0 = tns();
  for (int r = 0; r < reps; r++)
    for (int i = 0; i < cnt; i++) { good += f(recs + (size_t)i * stride, lens[i], sig); acc ^= sig[SIG_BYTES - 1] ^ sig[HINT_OFF]; }
  int64_t t1 = tns(); sink = acc; *ok = good; return t1 - t0;
}

int64_t c_time_verify(const uint8_t *msgs, const uint8_t *sigs, const uint8_t *pks, int cnt, int reps, int *ok) {
  int good = 0; int64_t t0 = tns();
  for (int r = 0; r < reps; r++)
    for (int i = 0; i < cnt; i++)
      good += OQS_SIG_verify(S, msgs + 32 * (size_t)i, 32, sigs + (size_t)i * SIG_BYTES, SIG_BYTES, pks + (size_t)i * PKB) == OQS_SUCCESS;
  int64_t t1 = tns(); *ok = good; return t1 - t0;
}

int64_t c_time_from_verify(int codec, const uint8_t *recs, const int *lens, int cnt, int stride,
                           const uint8_t *msgs, const uint8_t *pks, int reps, int *ok) {
  fromfn f = pick(codec); uint8_t sig[SIG_BYTES]; int good = 0; int64_t t0 = tns();
  for (int r = 0; r < reps; r++)
    for (int i = 0; i < cnt; i++)
      if (f(recs + (size_t)i * stride, lens[i], sig))
        good += OQS_SIG_verify(S, msgs + 32 * (size_t)i, 32, sig, SIG_BYTES, pks + (size_t)i * PKB) == OQS_SUCCESS;
  int64_t t1 = tns(); *ok = good; return t1 - t0;
}
'''


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def load(path, name):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def pin():
    try:
        cpus = sorted(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpus[-1]})
        return cpus[-1]
    except Exception:
        return None


def build(tmp):
    src, so = Path(tmp) / 'r71.c', Path(tmp) / 'r71.so'
    src.write_text(NATIVE, encoding='utf-8')
    flags = []
    for p in [x for x in (os.environ.get('OQS_PREFIX'), '/usr/local', '/opt/homebrew', '/usr') if x]:
        flags += ['-I' + p + '/include', '-L' + p + '/lib', '-L' + p + '/lib64', '-Wl,-rpath,' + p + '/lib', '-Wl,-rpath,' + p + '/lib64']
    base = ['cc', '-std=gnu11', '-O2', '-fPIC', '-shared', str(src)] + flags
    err, built = '', False
    for libs in (['-loqs', '-lcrypto', '-pthread'], ['-loqs', '-pthread']):
        p = subprocess.run(base + libs + ['-o', str(so)], capture_output=True, text=True, timeout=180)
        if p.returncode == 0:
            built = True
            break
        err = p.stderr[-400:]
    if not built:
        raise RuntimeError(err)
    lib = ct.CDLL(str(so))
    V, I, PI = ct.c_void_p, ct.c_int, ct.POINTER(ct.c_int)
    lib.c_init.argtypes, lib.c_init.restype = [], I
    lib.c_ef_enc.argtypes, lib.c_ef_enc.restype = [ct.POINTER(ct.c_uint16), I, V], I
    lib.c_ef_dec.argtypes, lib.c_ef_dec.restype = [V, I, ct.POINTER(ct.c_uint16)], I
    lib.c_ef_from.argtypes, lib.c_ef_from.restype = [V, I, V], I
    lib.c_trim_from.argtypes, lib.c_trim_from.restype = [V, I, V], I
    lib.c_verify.argtypes, lib.c_verify.restype = [V, V, I, V], I
    lib.c_time_from.argtypes, lib.c_time_from.restype = [I, V, PI, I, I, I, PI], ct.c_int64
    lib.c_time_verify.argtypes, lib.c_time_verify.restype = [V, V, V, I, I, PI], ct.c_int64
    lib.c_time_from_verify.argtypes, lib.c_time_from_verify.restype = [I, V, PI, I, I, V, V, I, PI], ct.c_int64
    return lib


def c_enc(s):
    arr = (ct.c_uint16 * OMEGA)(*s)
    out = ct.create_string_buffer(80)
    n = LIB.c_ef_enc(arr, len(s), out)
    return out.raw[:n]


def c_dec(b):
    arr = (ct.c_uint16 * OMEGA)()
    n = LIB.c_ef_dec(bytes(b), len(b), arr)
    return None if n < 0 else list(arr[:n])


def c_from(codec, rec):
    out = ct.create_string_buffer(SIG_BYTES)
    f = LIB.c_ef_from if codec == 0 else LIB.c_trim_from
    return out.raw if f(bytes(rec), len(rec), out) else None


def trim_encode(sig):
    if len(sig) != SIG_BYTES or R.unpack_hint(sig[HINT_OFF:]) is None:
        return None
    h = sig[HINT_OFF:]
    n = h[OMEGA + K - 1]
    return sig[:HINT_OFF] + h[:n] + h[OMEGA:OMEGA + K]


def trim_decode(rec):
    if not (HINT_OFF + K <= len(rec) <= SIG_BYTES):
        return None
    n = len(rec) - HINT_OFF - K
    body = rec[HINT_OFF:HINT_OFF + n]
    cnt = rec[len(rec) - K:]
    if cnt[K - 1] != n:
        return None
    h = body + bytes(OMEGA - n) + cnt
    if R.unpack_hint(h) is None:
        return None
    return rec[:HINT_OFF] + h


def structural(rng):
    sets = []
    for n in range(OMEGA + 1):
        sets.append(list(range(n)))
        sets.append(list(range(U - n, U)))
        for _ in range(20):
            sets.append(sorted(rng.sample(range(U), n)))
    return sets


def flip(b, lo, rng):
    m = bytearray(b)
    j = rng.randrange(lo, len(m))
    m[j] ^= 1 << rng.randrange(8)
    return bytes(m)


def equivalence(rng, rows, ef_recs, tr_recs):
    st = {'structural_sets': 0, 'ef_enc_mismatch': 0, 'ef_dec_cases': 0, 'ef_dec_mismatch': 0,
          'trim_cases': 0, 'trim_mismatch': 0, 'record_cases': 0, 'record_mismatch': 0, 'record_rejected': 0}
    base = rows[0][1][:HINT_OFF]
    for s in structural(rng):
        st['structural_sets'] += 1
        e = R.ef_encode(s)
        if c_enc(s) != e:
            st['ef_enc_mismatch'] += 1
        if c_dec(e) != s:
            st['ef_dec_mismatch'] += 1
        vs = [e, e[:-1], e + bytes(1), e + bytes([0x80])] + [flip(e, 0, rng) for _ in range(8)]
        for v in vs:
            st['ef_dec_cases'] += 1
            if c_dec(v) != R.ef_decode(v):
                st['ef_dec_mismatch'] += 1
        full = base + R.pack_hint(s)
        t = trim_encode(full)
        if t is None or c_from(1, t) != full:
            st['trim_mismatch'] += 1
            continue
        for v in [t, t[:-1], t + bytes(1)] + [flip(t, HINT_OFF, rng) for _ in range(8)]:
            st['trim_cases'] += 1
            if c_from(1, v) != trim_decode(v):
                st['trim_mismatch'] += 1
    for _ in range(3000):
        L = rng.randint(0, 60)
        tail = bytearray(rng.getrandbits(8) for _ in range(L))
        if L and rng.random() < 0.6:
            tail[0] = rng.randint(0, OMEGA)
        rec = base + bytes(tail)
        a, b = c_from(0, rec), R.from_relay(rec)
        st['record_cases'] += 1
        st['record_mismatch'] += int(a != b)
        st['record_rejected'] += int(b is None)
        n = rng.randint(0, OMEGA)
        if rng.random() < 0.5:
            body = bytes(sorted(rng.sample(range(256), n)))
        else:
            body = bytes(rng.getrandbits(8) for _ in range(n))
        if rng.random() < 0.5:
            cnt = sorted(rng.randint(0, n) for _ in range(3)) + [n]
        else:
            cnt = [rng.getrandbits(8) for _ in range(K)]
        rec = base + body + bytes(cnt)
        a, b = c_from(1, rec), trim_decode(rec)
        st['record_cases'] += 1
        st['record_mismatch'] += int(a != b)
        st['record_rejected'] += int(b is None)
    for (m, sig, pk), e, t in zip(rows, ef_recs, tr_recs):
        for codec, rec, ref, mx in ((0, e, R.from_relay, EF_MAX_RECORD), (1, t, trim_decode, SIG_BYTES)):
            vs = [rec[:-1], rec + bytes(1), rec + bytes(max(0, mx + 1 - len(rec)))]
            vs += [flip(rec, HINT_OFF, rng) for _ in range(16)]
            for v in vs:
                a, b = c_from(codec, v), ref(v)
                st['record_cases'] += 1
                st['record_mismatch'] += int(a != b)
                st['record_rejected'] += int(b is None)
    check('c_ef_encoder_matches_r7_on_1782_sets', st['ef_enc_mismatch'] == 0 and st['structural_sets'] == 1782,
          [st['ef_enc_mismatch'], st['structural_sets']])
    check('c_ef_decoder_matches_r7_accept_reject', st['ef_dec_mismatch'] == 0 and st['ef_dec_cases'] > 20000,
          [st['ef_dec_mismatch'], st['ef_dec_cases']])
    check('c_trim_decoder_matches_reference', st['trim_mismatch'] == 0 and st['trim_cases'] > 15000,
          [st['trim_mismatch'], st['trim_cases']])
    check('full_record_corpus_c_equals_reference', st['record_mismatch'] == 0 and st['record_rejected'] > 0,
          [st['record_mismatch'], st['record_cases'], st['record_rejected']])
    return st


def make_batch(recs):
    buf = b''.join(r + bytes(SIG_BYTES - len(r)) for r in recs)
    lens = (ct.c_int * len(recs))(*[len(r) for r in recs])
    return buf, lens, len(recs)


def timing(rng, rows, ef_recs, tr_recs):
    base = rows[0][1][:HINT_OFF]
    batches = []
    for n in range(OMEGA + 1):
        top = list(range(U - n, U))
        rnd = [sorted(rng.sample(range(U), n)) for _ in range(BATCH)]
        for shape, sets in (('top', [top] * BATCH), ('random', rnd)):
            ef = [base + R.ef_encode(s) for s in sets]
            tr = [trim_encode(base + R.pack_hint(s)) for s in sets]
            batches.append((0, n, shape) + make_batch(ef))
            batches.append((1, n, shape) + make_batch(tr))
    fresh = {0: make_batch(ef_recs), 1: make_batch(tr_recs)}
    msgs = b''.join(r[0] for r in rows)
    sigs = b''.join(r[1] for r in rows)
    pks = b''.join(r[2] for r in rows)
    okv = ct.c_int()

    def tv():
        t = LIB.c_time_verify(msgs, sigs, pks, PAYMENTS, VREPS, ct.byref(okv))
        return t / (PAYMENTS * VREPS), okv.value == PAYMENTS * VREPS

    def tb(b):
        codec, n, shape, buf, lens, cnt = b
        t = LIB.c_time_from(codec, buf, lens, cnt, SIG_BYTES, DREPS, ct.byref(okv))
        return t / (cnt * DREPS), okv.value == cnt * DREPS

    def tf(codec):
        buf, lens, cnt = fresh[codec]
        t = LIB.c_time_from(codec, buf, lens, cnt, SIG_BYTES, DREPS, ct.byref(okv))
        d, a = t / (cnt * DREPS), okv.value == cnt * DREPS
        t = LIB.c_time_from_verify(codec, buf, lens, cnt, SIG_BYTES, msgs, pks, VREPS, ct.byref(okv))
        return d, t / (cnt * VREPS), a and okv.value == cnt * VREPS

    tv()
    for b in batches:
        tb(b)
    tf(0)
    tf(1)
    V = []
    D = {(b[0], b[1], b[2]): [] for b in batches}
    FD, FV = {0: [], 1: []}, {0: [], 1: []}
    allok = True
    for r in range(ROUNDS):
        for step in (('v', 's', 'f') if r % 2 == 0 else ('f', 's', 'v')):
            if step == 'v':
                x, a = tv()
                V.append(x)
                allok = allok and a
            elif step == 's':
                for b in (batches if r % 2 == 0 else list(reversed(batches))):
                    x, a = tb(b)
                    D[(b[0], b[1], b[2])].append(x)
                    allok = allok and a
            else:
                for c in ((0, 1) if r % 2 == 0 else (1, 0)):
                    d, fv, a = tf(c)
                    FD[c].append(d)
                    FV[c].append(fv)
                    allok = allok and a
    vmed = statistics.median(V)
    out = {'verify_ns_median': round(vmed, 1), 'verify_ns_rounds': [round(x, 1) for x in V]}
    for c in (0, 1):
        med = {k: statistics.median(v) for k, v in D.items() if k[0] == c}
        wk = max(med, key=med.get)
        fdm = statistics.median(FD[c])
        worst = max(med[wk], fdm)
        slow = sorted(med.items(), key=lambda kv: -kv[1])[:5]
        out[NAMES[c]] = {
            'worst_ns': round(worst, 1),
            'worst_shape': ('n=%d/%s' % (wk[1], wk[2])) if med[wk] >= fdm else 'fresh',
            'worst_share': round(worst / vmed, 5),
            'fresh_decode_ns_median': round(fdm, 1),
            'fresh_share': round(fdm / vmed, 5),
            'paired_decode_plus_verify_added_share': round(statistics.median([(FV[c][i] - V[i]) / V[i] for i in range(ROUNDS)]), 5),
            'n80_top_ns': round(med[(c, 80, 'top')], 1),
            'n80_random_ns': round(med[(c, 80, 'random')], 1),
            'slowest5': [['n=%d/%s' % (k[1], k[2]), round(v, 1)] for k, v in slow],
            'static_table_bytes': 0,
        }
    check('timing_complete_all_records_decoded_and_verified', allok and len(V) == ROUNDS, len(V))
    return out


def run(report, rng):
    rows = []
    for _ in range(PAYMENTS):
        signer = oqs.Signature(ALG)
        pk = signer.generate_keypair()
        msg = rng.getrandbits(256).to_bytes(32, 'big')
        rows.append((msg, signer.sign(msg), pk))
    ef_recs = [R.to_relay(s) for _, s, _ in rows]
    tr_recs = [trim_encode(s) for _, s, _ in rows]
    ok = check('fresh_96_sizes_and_canonical', all(len(s) == SIG_BYTES and len(p) == PK_BYTES for _, s, p in rows)
               and all(e is not None for e in ef_recs) and all(t is not None for t in tr_recs))
    if not ok:
        return None, None
    rt = sum(1 for (m, s, p), e, t in zip(rows, ef_recs, tr_recs) if c_from(0, e) == s and c_from(1, t) == s)
    acc = sum(LIB.c_verify(m, c_from(0, e), SIG_BYTES, p) for (m, s, p), e in zip(rows, ef_recs))
    rej = sum(1 for m, s, p in rows if LIB.c_verify(m, s[:100] + bytes([s[100] ^ 1]) + s[101:], SIG_BYTES, p) == 0)
    check('fresh_96_c_rebuild_byte_exact_both_codecs', rt == PAYMENTS, rt)
    check('fresh_96_native_verify_accepts_and_tamper_rejects', acc == PAYMENTS and rej == PAYMENTS, [acc, rej])
    report['equivalence'] = equivalence(rng, rows, ef_recs, tr_recs)
    tm = timing(rng, rows, ef_recs, tr_recs)
    report['timing'] = tm
    fresh_bytes = {'native': PAYMENTS * SIG_BYTES, 'elias_fano': sum(len(e) for e in ef_recs), 'trim': sum(len(t) for t in tr_recs)}
    table_bytes = {'native': 0, 'elias_fano': 0, 'trim': 0}
    adm = {'native': True,
           'elias_fano': tm['elias_fano']['worst_share'] <= SHARE_MAX and table_bytes['elias_fano'] <= TABLE_MAX,
           'trim': tm['trim']['worst_share'] <= SHARE_MAX and table_bytes['trim'] <= TABLE_MAX}
    arch = {'colex_ranked_T2442': ARCHIVED['colex_ranked_T2442']['table_bytes'] <= TABLE_MAX,
            'remaining_count_rans_T2433': ARCHIVED['remaining_count_rans_T2433']['median_share_of_stock'] <= SHARE_MAX,
            'ranked_field_python_T2437': ARCHIVED['ranked_field_python_T2437']['median_share_of_stock'] <= SHARE_MAX}
    chosen = min((k for k in adm if adm[k]), key=lambda k: (fresh_bytes[k], k))
    report['selection'] = {'fresh_bytes': fresh_bytes, 'admissible_measured': adm, 'admissible_archived': arch,
                           'chosen': chosen, 'worst_record_bytes': {'elias_fano': EF_MAX_RECORD, 'trim': SIG_BYTES, 'native': SIG_BYTES},
                           'share_max': SHARE_MAX, 'table_max_bytes': TABLE_MAX}
    check('archived_codecs_fail_r7_1', not any(arch.values()), arch)
    check('selection_defined', chosen in ('native', 'elias_fano', 'trim'), chosen)
    check('worst_records_ef_2393_trim_2420',
          HINT_OFF + max(R.bound(n) for n in range(OMEGA + 1)) == EF_MAX_RECORD and HINT_OFF + OMEGA + K == SIG_BYTES)
    return chosen, tm


def main():
    global LIB, R
    report = {'spec': 'SIT-BIP-0002 R7.1', 'parent': 'R7 (T2441) R7_MLDSA44_EF_RELAY_CODEC',
              'archived': ARCHIVED, 'pinned_cpu': pin()}
    rng = random.Random(2443)
    chosen, tm = None, None
    try:
        R = load(R7_PATH, 'r7_base')
        LIB = build(tempfile.mkdtemp(prefix='r71_'))
        ok = check('build_and_init_native_mldsa44', LIB.c_init() == 1)
    except Exception as ex:
        ok = check('build_and_init_native_mldsa44', False, repr(ex)[-400:])
    if ok:
        try:
            chosen, tm = run(report, rng)
        except Exception:
            check('run_completed', False, traceback.format_exc()[-800:])
    failures = [c for c in CHECKS if not c['ok']]
    token = 'R71_WORST_CASE_DECODE_GATE' if not failures else 'R71_FAIL'
    report.update({
        'rules': {
            'R7.1a': 'Admissible only if slowest per-shape median native decode <= 5% of median native ML-DSA-44 verify, same pinned core, alternating rounds; shapes = n 0..80 top-packed and 64 random sets each, plus fresh corpus.',
            'R7.1b': 'Decoder static tables <= 65,536 B.',
            'R7.1c': 'Native decoder accept/reject and rebuilt bytes identical to the reference decoder.',
            'R7.1d': 'Relay uses the admissible codec (or native 2,420 B) with fewest fresh-corpus bytes.'},
        'scope': 'Relay-only policy. Native C decoders and native OQS_SIG_verify in one shared object, thread CPU time, batches of 64-96 records. Consensus signature stays 2,420 B; wtxid unchanged; no R6.5 price or cap changed (Z4 freeze 535d800c00b75bd4). One x86 host; other CPU classes not measured.',
        'checks_passed': len(CHECKS) - len(failures), 'checks_total': len(CHECKS), 'failures': failures,
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(report, indent=1, default=str))
    ef = (tm or {}).get('elias_fano', {})
    tr = (tm or {}).get('trim', {})
    print('%s: SIT-BIP-0002 R7.1 | %s | chosen=%s ef_worst=%sns(%s) share=%s trim_share=%s verify=%sns | %d/%d checks' % (
        'PASS' if not failures else 'FAIL', token, chosen, ef.get('worst_ns'), ef.get('worst_shape'), ef.get('worst_share'),
        tr.get('worst_share'), (tm or {}).get('verify_ns_median'), report['checks_passed'], report['checks_total']))
    sys.exit(0 if not failures else 1)


if __name__ == '__main__':
    main()
