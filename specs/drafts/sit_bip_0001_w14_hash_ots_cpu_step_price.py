'''SIT-BIP-0001 W14: price native hash-OTS chain steps against the frozen v1.2 table.

Turn 2198 brought 64 Winternitz inputs under 50,000 B by widening each chain
from radix 16 to radix 4096. Witness bytes are only half the price: a chain of
radix 2^w costs the verifier up to 2^w - 1 SHA-256 calls. This gate measures, on
one core and in one native binary, ML-DSA-44, Falcon-padded-512 and
SLH-DSA-SHA2-128s verification next to the 39-byte addressed chain step used by
Turn 2198. Each frozen v1.2 charge (3,907 / 1,471 / 28,105 WU) converts to a
price per chain step, and every radix w = 1..16 (256-bit digest, 32-byte chain
values, shared Merkle path assumed free) is charged
max(witness bytes, ceil(worst-case steps x price)).

Consistency gates (the verdict itself is computed, not asserted): liboqs
verification and tamper rejection, the native chain against hashlib, Turn
2198's published chain-step totals (32,055 and 3,374,280 over its 64 digests),
strides (2,144 and 768 B) and 49,286 B batch, a constructed digest attaining
each analytic worst case, 1,000 random digests per checked radix at or below
it, and the exact mean from the checksum distribution.
Scope: no script VM, no consensus change, frozen v1.2 table unchanged.
'''
import hashlib
import json
import math
import os
import platform
import random
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

import numpy as np

T0 = time.time()
OUT = Path(__file__).with_suffix('.json')
FROZEN = {'ML': 3907, 'FA': 1471, 'SLH': 28105}
ML_REF_WU = 3907
BLOCK_WU = 4_000_000
M_BITS = 256
HASH_B = 32
WIDTHS = range(1, 17)
RANDOM_W = (1, 2, 4, 8, 12, 16)
T2198_STEPS = {4: 32055, 12: 3374280}
T2198_STRIDE = {4: 2144, 12: 768}
T2198_MS64 = {4: 2.174712, 12: 208.73282}
T2198_BATCH64_B = 49286
SIG_B = {'ML': 2420, 'FA': 666, 'SLH': 7856}
fails = []


def log(tag, msg):
    print(f'[w14 {time.time() - T0:6.2f}s] {tag} {msg}', file=sys.stderr, flush=True)


def check(ok, msg):
    if not ok:
        fails.append(msg)
    return ok


CPP = r'''
#include <oqs/oqs.h>
#include <openssl/sha.h>
#include <time.h>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <string>
#include <vector>

static uint64_t now_ns() {
    timespec ts;
    clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ull + (uint64_t)ts.tv_nsec;
}

struct Scheme {
    std::string name;
    OQS_SIG *sig = nullptr;
    std::vector<uint8_t> pk, sk, s;
    size_t slen = 0;
    uint8_t msg[32];
    int batch = 0;
    std::vector<double> ns;
};

static bool open_scheme(Scheme &x, std::vector<const char *> names, int batch) {
    for (const char *n : names) {
        x.sig = OQS_SIG_new(n);
        if (x.sig) { x.name = n; break; }
    }
    if (!x.sig) return false;
    x.pk.resize(x.sig->length_public_key);
    x.sk.resize(x.sig->length_secret_key);
    x.s.resize(x.sig->length_signature);
    if (OQS_SIG_keypair(x.sig, x.pk.data(), x.sk.data()) != OQS_SUCCESS) return false;
    SHA256((const uint8_t *)x.name.data(), x.name.size(), x.msg);
    if (OQS_SIG_sign(x.sig, x.s.data(), &x.slen, x.msg, 32, x.sk.data()) != OQS_SUCCESS) return false;
    x.batch = batch;
    return true;
}

static int verify_batch(Scheme &x) {
    int bad = 0;
    uint64_t t0 = now_ns();
    for (int i = 0; i < x.batch; ++i)
        bad += OQS_SIG_verify(x.sig, x.msg, 32, x.s.data(), x.slen, x.pk.data()) != OQS_SUCCESS;
    uint64_t t1 = now_ns();
    x.ns.push_back((double)(t1 - t0) / x.batch);
    return bad;
}

/* One step of Turn 2198's addressed chain: SHA-256 over a 39-byte record. */
static void chain(uint8_t *value, uint32_t steps) {
    uint8_t rec[39] = {'C', 1, 0, 0, 0, 0, 0};
    for (uint32_t p = 0; p < steps; ++p) {
        rec[5] = (uint8_t)(p >> 8);
        rec[6] = (uint8_t)p;
        memcpy(rec + 7, value, 32);
        SHA256(rec, 39, value);
    }
}

static void put_hex(const uint8_t *v) {
    for (int i = 0; i < 32; ++i) printf("%02x", v[i]);
    printf(" ");
}

int main() {
    OQS_init();
    Scheme sc[3];
    const char *labels[3] = {"ML", "FA", "SLH"};
    bool ok = open_scheme(sc[0], {"ML-DSA-44"}, 400) &&
              open_scheme(sc[1], {"Falcon-padded-512"}, 400) &&
              open_scheme(sc[2], {"SLH_DSA_PURE_SHA2_128S", "SLH-DSA-SHA2-128s", "SPHINCS+-SHA2-128s-simple"}, 40);
    if (!ok) { fprintf(stderr, "liboqs scheme setup failed"); return 2; }
    int tamper = 0;
    for (int k = 0; k < 3; ++k) {
        uint8_t m2[32];
        memcpy(m2, sc[k].msg, 32);
        m2[0] ^= 1;
        tamper += OQS_SIG_verify(sc[k].sig, m2, 32, sc[k].s.data(), sc[k].slen, sc[k].pk.data()) != OQS_SUCCESS;
    }
    uint8_t v0[32], a[32], h1[32], h2[32], h3[32];
    SHA256((const uint8_t *)"w14-start", 9, v0);
    memcpy(h1, v0, 32); chain(h1, 1);
    memcpy(h2, v0, 32); chain(h2, 2);
    memcpy(h3, v0, 32); chain(h3, 4095);
    const int CHAINS = 192;
    const uint32_t LEN = 4095;
    std::vector<double> chain_ns;
    int bad = 0;
    memcpy(a, v0, 32);
    for (int r = 0; r < 9; ++r) {
        for (int k = 0; k < 4; ++k) {
            int task = (r + k) % 4;
            if (task < 3) { bad += verify_batch(sc[task]); continue; }
            uint64_t t0 = now_ns();
            for (int c = 0; c < CHAINS; ++c) { a[0] ^= (uint8_t)c; chain(a, LEN); }
            uint64_t t1 = now_ns();
            chain_ns.push_back((double)(t1 - t0) / ((double)CHAINS * LEN));
        }
    }
    for (int k = 0; k < 3; ++k) {
        printf("scheme %s %s %zu %zu %d", labels[k], sc[k].name.c_str(), sc[k].pk.size(), sc[k].slen, sc[k].batch);
        for (double t : sc[k].ns) printf(" %.3f", t);
        puts("");
    }
    printf("chain %u %d", LEN, CHAINS);
    for (double t : chain_ns) printf(" %.4f", t);
    puts("");
    printf("selftest ");
    put_hex(v0); put_hex(h1); put_hex(h2); put_hex(h3);
    puts("");
    printf("sink %02x", a[0]);
    puts("");
    printf("status %d %d", bad, tamper);
    puts("");
    for (int k = 0; k < 3; ++k) OQS_SIG_free(sc[k].sig);
    return 0;
}
'''


def native():
    with tempfile.TemporaryDirectory() as tmp:
        src, exe = Path(tmp) / 'w14.cpp', Path(tmp) / 'w14'
        src.write_text(CPP)
        subprocess.run(['g++', '-std=c++17', '-O2', str(src), '-loqs', '-lcrypto',
                        '-Wno-deprecated-declarations', '-o', str(exe)], check=True, timeout=180)
        out = subprocess.run([str(exe)], check=True, capture_output=True, text=True, timeout=900).stdout
    res = dict(schemes={})
    for line in out.splitlines():
        p = line.split()
        if not p:
            continue
        if p[0] == 'scheme':
            res['schemes'][p[1]] = dict(liboqs_name=p[2], pk_B=int(p[3]), sig_B=int(p[4]),
                                        batch=int(p[5]), ns=[float(x) for x in p[6:]])
        elif p[0] == 'chain':
            res['chain_len'], res['chains'] = int(p[1]), int(p[2])
            res['chain'] = [float(x) for x in p[3:]]
        elif p[0] == 'selftest':
            res['selftest'] = p[1:5]
        elif p[0] == 'status':
            res['bad'], res['tamper_rejected'] = int(p[1]), int(p[2])
    return res


def py_chain(v, steps):
    for p in range(steps):
        v = hashlib.sha256(bytes([67, 1, 0, 0, 0, (p >> 8) & 255, p & 255]) + v).digest()
    return v


def layout(w):
    W = (1 << w) - 1
    l1 = -(-M_BITS // w)
    top = M_BITS - w * (l1 - 1)
    maxm = [W] * (l1 - 1) + [(1 << top) - 1]
    cmin = sum(W - x for x in maxm)
    cmax = l1 * W
    l2 = 1
    while (1 << (w * l2)) <= cmax:
        l2 += 1
    return dict(w=w, W=W, l1=l1, l2=l2, top_bits=top, maxm=maxm, cmin=cmin, cmax=cmax,
                bytes=HASH_B * (l1 + l2))


def checksum_steps_vec(C, L):
    w, W = L['w'], L['W']
    s = np.zeros_like(C)
    c = C.copy()
    for _ in range(L['l2']):
        s += W - (c & W)
        c >>= w
    return s


def worst(L):
    # Verify steps = C + sum_j (W - checksum digit j), where C = sum_i (W - m_i)
    # takes every integer value in [cmin, cmax].
    C = np.arange(L['cmin'], L['cmax'] + 1, dtype=np.int64)
    tot = C + checksum_steps_vec(C, L)
    i = int(np.argmax(tot))
    return int(tot[i]), int(C[i])


def mean_steps(L):
    W = L['W']
    pmf = np.array([1.0])
    for mx in L['maxm']:
        d = np.zeros(W + 1)
        d[W - mx:] = 1.0 / (mx + 1)
        n = len(pmf) + len(d) - 1
        if n < 4096:
            pmf = np.convolve(pmf, d)
        else:
            size = 1 << (n - 1).bit_length()
            pmf = np.fft.irfft(np.fft.rfft(pmf, size) * np.fft.rfft(d, size), size)[:n]
        pmf = np.clip(pmf, 0, None)
        pmf /= pmf.sum()
    C = np.arange(len(pmf), dtype=np.int64)
    exact_c = sum(W - mx / 2 for mx in L['maxm'])
    mean_c = float((pmf * C).sum())
    total = float((pmf * (C + checksum_steps_vec(C, L))).sum())
    return total, mean_c, exact_c


def count_steps(digest, L):
    # Independent per-digest count with Turn 2198's digit semantics.
    w, W = L['w'], L['W']
    v = int.from_bytes(digest, 'little')
    digits = []
    for _ in range(L['l1']):
        digits.append(v & W)
        v >>= w
    if v:
        raise ValueError('digest exceeds message digits')
    c = sum(W - d for d in digits)
    for _ in range(L['l2']):
        digits.append(c & W)
        c >>= w
    if c:
        raise ValueError('checksum exceeds checksum digits')
    return sum(W - d for d in digits)


def worst_digest(L, C):
    W = L['W']
    d = [W - mx for mx in L['maxm']]
    R = C - L['cmin']
    for i, mx in enumerate(L['maxm']):
        add = min(R, mx)
        d[i] += add
        R -= add
    if R:
        raise ValueError('unreachable checksum')
    v = 0
    for i, di in enumerate(d):
        v |= (W - di) << (L['w'] * i)
    return v.to_bytes(32, 'little')


def main():
    try:
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
    except (AttributeError, OSError):
        cpu = None
    layouts = {w: layout(w) for w in WIDTHS}
    for w, b in T2198_STRIDE.items():
        got = layouts[w]['bytes']
        check(got == b, f'stride w={w}: {got} != {b}')
    check(64 * layouts[12]['bytes'] + 6 + 32 * 4 == T2198_BATCH64_B, 'T2198 64-input batch bytes not reproduced')

    digs = [hashlib.sha256(b'Sitoshi/radix-batch/message/' + i.to_bytes(4, 'big')).digest() for i in range(64)]
    digs[0], digs[1] = bytes(32), bytes([255]) * 32
    t2198 = {}
    for w, want in T2198_STEPS.items():
        got = sum(count_steps(d, layouts[w]) for d in digs)
        t2198[w] = got
        check(got == want, f'T2198 steps w={w}: {got} != {want}')
    log('R', f'T2198 64-input chain steps {t2198} published {T2198_STEPS}')

    rows = {}
    rng = random.Random(14)
    for w in WIDTHS:
        L = layouts[w]
        ws, wc = worst(L)
        mean, mean_c, exact_c = mean_steps(L)
        check(abs(mean_c - exact_c) <= 1e-6 * max(exact_c, 1.0), f'checksum mean w={w}: {mean_c} vs {exact_c}')
        check(count_steps(worst_digest(L, wc), L) == ws, f'constructed worst digest w={w}')
        row = dict(w=w, chains=L['l1'] + L['l2'], l1=L['l1'], l2=L['l2'], bytes=L['bytes'],
                   worst_steps=ws, worst_checksum=wc, mean_steps=round(mean, 3))
        if w in RANDOM_W:
            counts = [count_steps(rng.getrandbits(256).to_bytes(32, 'little'), L) for _ in range(1000)]
            emp = statistics.fmean(counts)
            check(max(counts) <= ws, f'random digest above worst w={w}')
            check(abs(emp - mean) <= 0.025 * mean, f'random mean w={w}: {emp:.1f} vs {mean:.1f}')
            row.update(random_max=max(counts), random_mean=round(emp, 3))
        rows[w] = row
    check(rows[4]['worst_steps'] == 990 and rows[12]['worst_steps'] == 94185, 'hand-derived worst cases 990 / 94185')
    log('W', ' '.join(f'w{w}:{rows[w][chr(98)+chr(121)+chr(116)+chr(101)+chr(115)]}B/{rows[w][chr(119)+chr(111)+chr(114)+chr(115)+chr(116)+chr(95)+chr(115)+chr(116)+chr(101)+chr(112)+chr(115)]}st' for w in WIDTHS))

    nat = native()
    check(nat.get('bad') == 0, f'native verify failures {nat.get(chr(98)+chr(97)+chr(100))}')
    check(nat.get('tamper_rejected') == 3, 'tampered message accepted')
    v0 = hashlib.sha256(b'w14-start').digest()
    st = nat.get('selftest', [])
    check(st == [v0.hex(), py_chain(v0, 1).hex(), py_chain(v0, 2).hex(), py_chain(v0, 4095).hex()],
          'native chain differs from hashlib')
    for k, b in SIG_B.items():
        got = nat['schemes'][k]['sig_B']
        check(got == b, f'{k} signature {got} != {b} B')
    t_step = statistics.median(nat['chain'])
    check(t_step > 0 and all(min(s['ns']) > 0 for s in nat['schemes'].values()), 'non-positive timing')

    anchors = {}
    for k in ('ML', 'FA', 'SLH'):
        s = nat['schemes'][k]
        t = statistics.median(s['ns'])
        anchors[k] = dict(liboqs_name=s['liboqs_name'], frozen_wu=FROZEN[k], verify_ns_median=round(t, 1),
                          chain_steps_per_verify=round(t / t_step, 1), wu_per_step=FROZEN[k] * t_step / t)
    log('N', f'step {t_step:.2f} ns | ' + ' | '.join(
        f'{k} {a[chr(118)+chr(101)+chr(114)+chr(105)+chr(102)+chr(121)+chr(95)+chr(110)+chr(115)+chr(95)+chr(109)+chr(101)+chr(100)+chr(105)+chr(97)+chr(110)]} ns' for k, a in anchors.items()))

    for r in rows.values():
        for k, a in anchors.items():
            p = a['wu_per_step']
            cpu_wu = math.ceil(r['worst_steps'] * p)
            r['cpu_worst_' + k] = cpu_wu
            r['charged_' + k] = max(r['bytes'], cpu_wu)
            r['metered_mean_' + k] = max(r['bytes'], math.ceil(r['mean_steps'] * p))
    best = {k: min(rows.values(), key=lambda r, k=k: (r['charged_' + k], r['w'])) for k in anchors}
    best_metered = {k: min(rows.values(), key=lambda r, k=k: (r['metered_mean_' + k], r['w'])) for k in anchors}
    cheap = min(anchors, key=lambda k: anchors[k]['wu_per_step'])
    dear = max(anchors, key=lambda k: anchors[k]['wu_per_step'])
    r12, r4 = rows[12], rows[4]
    radix4096 = dict(bytes=r12['bytes'], worst_steps=r12['worst_steps'], mean_steps=r12['mean_steps'],
                     cpu_worst={k: r12['cpu_worst_' + k] for k in anchors},
                     charged={k: r12['charged_' + k] for k in anchors},
                     inputs_per_block={k: BLOCK_WU // r12['charged_' + k] for k in anchors},
                     batch64_charged_wu={k: 64 * r12['charged_' + k] + 6 + 128 for k in anchors},
                     batch64_bytes=T2198_BATCH64_B)
    radix16 = dict(bytes=r4['bytes'], worst_steps=r4['worst_steps'],
                   cpu_worst={k: r4['cpu_worst_' + k] for k in anchors},
                   charged={k: r4['charged_' + k] for k in anchors})
    undercut = {k: best[k]['charged_' + k] < ML_REF_WU for k in anchors}
    cpu_bound_4096 = all(r12['cpu_worst_' + k] > r12['bytes'] for k in anchors)
    if not any(undercut.values()):
        verdict = 'W14_HASH_OTS_NEVER_UNDERCUTS_MLDSA_REFERENCE'
    elif all(undercut.values()):
        verdict = 'W14_HASH_OTS_UNDERCUTS_MLDSA_UNDER_ALL_ANCHORS'
    else:
        verdict = 'W14_HASH_OTS_RESULT_ANCHOR_DEPENDENT'
    implied = {w: T2198_MS64[w] * 1e6 / T2198_STEPS[w] for w in T2198_STEPS}
    findings = [
        f'W14-F1: worst-case verify steps per input are exact: radix-16 {r4[chr(119)+chr(111)+chr(114)+chr(115)+chr(116)+chr(95)+chr(115)+chr(116)+chr(101)+chr(112)+chr(115)]}, radix-4096 {r12[chr(119)+chr(111)+chr(114)+chr(115)+chr(116)+chr(95)+chr(115)+chr(116)+chr(101)+chr(112)+chr(115)]}; bytes fall 2144 -> 768.',
        f'W14-F2: one chain step costs {t_step:.2f} ns; frozen charges price it at ' + ', '.join(f'{k} {anchors[k][chr(119)+chr(117)+chr(95)+chr(112)+chr(101)+chr(114)+chr(95)+chr(115)+chr(116)+chr(101)+chr(112)]:.3f}' for k in anchors) + ' WU/step.',
        f'W14-F3: radix-4096 worst-case CPU charge is ' + ', '.join(f'{k} {radix4096[chr(99)+chr(112)+chr(117)+chr(95)+chr(119)+chr(111)+chr(114)+chr(115)+chr(116)][k]}' for k in anchors) + f' WU per 768 B input (CPU-bound under every anchor: {cpu_bound_4096}); the 49,286 B 64-input batch charges ' + ', '.join(f'{k} {radix4096[chr(98)+chr(97)+chr(116)+chr(99)+chr(104)+chr(54)+chr(52)+chr(95)+chr(99)+chr(104)+chr(97)+chr(114)+chr(103)+chr(101)+chr(100)+chr(95)+chr(119)+chr(117)][k]}' for k in anchors) + ' WU.',
        'W14-F4: cheapest fixed-charge radix per anchor: ' + ', '.join(f'{k} w={best[k][chr(119)]} at {best[k][chr(99)+chr(104)+chr(97)+chr(114)+chr(103)+chr(101)+chr(100)+chr(95)+k]} WU' for k in anchors) + f' vs ML-DSA reference {ML_REF_WU} WU.',
        'W14-F5 rule: any native hash-OTS or Winternitz batch check must carry a per-input floor of ceil(worst-case chain steps x step price) priced from the dearest anchor, alongside its witness bytes; byte-only targets such as 50 KB per 64 inputs do not bound verification work.',
    ]
    result = dict(
        verdict=verdict, fails=fails, runtime_s=round(time.time() - T0, 2), cpu_affinity=cpu,
        machine=platform.machine(), compiler=subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
        native=dict(chain_ns_per_step_median=t_step, chain_ns=nat['chain'], chain_len=nat['chain_len'],
                    chains_per_round=nat['chains'], schemes=nat['schemes'], bad=nat['bad'],
                    tamper_rejected=nat['tamper_rejected']),
        anchors=anchors, cheapest_anchor=cheap, dearest_anchor=dear, undercuts_ml_reference=undercut,
        t2198=dict(steps_reproduced=t2198, implied_ns_per_step_including_python_framing=implied,
                   implied_over_native={w: implied[w] / t_step for w in implied}),
        radix4096=radix4096, radix16=radix16,
        best_fixed={k: dict(w=best[k]['w'], bytes=best[k]['bytes'], worst_steps=best[k]['worst_steps'],
                            charged=best[k]['charged_' + k]) for k in anchors},
        best_metered_mean={k: dict(w=best_metered[k]['w'], charged=best_metered[k]['metered_mean_' + k]) for k in anchors},
        rows=[rows[w] for w in WIDTHS], findings=findings,
        scope='Native C++17 on one pinned core, thread CPU clock, OpenSSL SHA256 over 39-byte records, liboqs verification of one resident signature per scheme, 9 order-rotated rounds. Charges are ratio-priced from the frozen v1.2 table on the same binary and core. Merkle authentication bytes are assumed fully shared (favours hash-OTS). No script VM, no consensus change, frozen v1.2 table unchanged.')
    OUT.write_text(json.dumps(result, indent=1, sort_keys=True))
    print(json.dumps({k: result[k] for k in ('verdict', 'fails', 'anchors', 'radix4096', 'radix16', 'best_fixed', 'best_metered_mean', 'findings', 'runtime_s')}, indent=1))
    status = 'PASS' if not fails else 'FAIL'
    print(f'{status}: W14 | {verdict} | step {t_step:.2f} ns | r4096 worst {r12[chr(119)+chr(111)+chr(114)+chr(115)+chr(116)+chr(95)+chr(115)+chr(116)+chr(101)+chr(112)+chr(115)]} steps cpu {min(radix4096[chr(99)+chr(112)+chr(117)+chr(95)+chr(119)+chr(111)+chr(114)+chr(115)+chr(116)].values())}..{max(radix4096[chr(99)+chr(112)+chr(117)+chr(95)+chr(119)+chr(111)+chr(114)+chr(115)+chr(116)].values())} WU vs 768 B | best ' + ' '.join(f'{k}:w{best[k][chr(119)]}={best[k][chr(99)+chr(104)+chr(97)+chr(114)+chr(103)+chr(101)+chr(100)+chr(95)+k]}' for k in anchors))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
