#!/usr/bin/env python3
'''Red-Team: does Falcon-padded-512 free its secret sampler seed unwiped?

Turn 554 (implementation/crypto/falcon_reusable_signing_slot.c) wipes its
224-byte slot on every free. When the slot is one byte short, both
aligned_alloc(32, 224) requests fall back to the glibc heap and are freed
without that wipe. In PQClean-derived Falcon signing the second SHAKE256
context absorbs a fresh 48-byte random seed that drives the Gaussian
sampler's PRNG, so its contents must stay secret.

The embedded C probe (liboqs, host glibc interposition):
  * replaces OQS randomness with a logged deterministic generator;
  * snapshots each 224-byte context at the moment liboqs calls free();
  * reads the freed glibc chunk back after OQS_SIG_sign returns
    (identical to Turn 554's one-byte-short fallback path);
  * replays Turn 554's slot with its wipe and with the wipe removed.
Every buffer is searched for the 17 rate lanes of SHAKE256(seed); a lane counts
if it appears plain or bitwise-complemented (XKCP opt64 stores some lanes
complemented). Leak results are findings. The script fails only if the harness
itself is unsound.
Scope: host x86-64 glibc, liboqs as installed; no physical wallet; the
sampler's on-stack ChaCha state is outside this probe.
'''
import hashlib
import json
import os
import subprocess
import sys
import tempfile

C_SOURCE = r'''
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);

enum { ALIGN = 32, PAYLOAD = 224, MAXREQ = 8, MAXRNG = 16, RNGCAP = 64 };
enum { MODE_HEAP = 0, MODE_SLOT_WIPE = 1, MODE_SLOT_NOWIPE = 2 };

static int active, mode, in_use;
static unsigned nreq, nsnap, nfreed, borrows, misses, nrng;
static void *live[MAXREQ];
static void *freed_chunks[MAXREQ];
static unsigned char snap[MAXREQ][PAYLOAD];
static unsigned char post[MAXREQ][PAYLOAD];
_Alignas(ALIGN) static unsigned char slot[PAYLOAD];
static uint8_t rng_log[MAXRNG][RNGCAP];
static size_t rng_len[MAXRNG];
static uint64_t rng_state;
static OQS_SIG *alg;
static uint8_t *sig;

static void det_rng(uint8_t *out, size_t n) {
    for (size_t i = 0; i < n; ++i) {
        rng_state ^= rng_state << 13;
        rng_state ^= rng_state >> 7;
        rng_state ^= rng_state << 17;
        out[i] = (uint8_t)(rng_state >> 29);
    }
    if (active && nrng < MAXRNG) {
        rng_len[nrng] = n;
        memcpy(rng_log[nrng], out, n < RNGCAP ? n : RNGCAP);
        ++nrng;
    }
}

static void wipe(void *ptr, size_t n) {
    volatile unsigned char *p = ptr;
    while (n--) *p++ = 0;
}

static void capture(const void *ptr) {
    if (nsnap < MAXREQ) memcpy(snap[nsnap++], ptr, PAYLOAD);
}

void *aligned_alloc(size_t alignment, size_t bytes) {
    if (active && alignment == ALIGN && bytes == PAYLOAD) {
        ++nreq;
        if (mode != MODE_HEAP) {
            if (!in_use) { in_use = 1; ++borrows; return slot; }
            ++misses;
        }
        void *p = __libc_memalign(alignment, bytes);
        for (unsigned i = 0; p && i < MAXREQ; ++i) {
            if (!live[i]) { live[i] = p; break; }
        }
        return p;
    }
    return __libc_memalign(alignment, bytes);
}

void free(void *ptr) {
    if (active && ptr) {
        if (mode != MODE_HEAP && ptr == (void *)slot) {
            capture(slot);
            if (mode == MODE_SLOT_WIPE) wipe(slot, PAYLOAD);
            in_use = 0;
            return;
        }
        for (unsigned i = 0; i < MAXREQ; ++i) {
            if (live[i] == ptr) {
                capture(ptr);
                live[i] = NULL;
                if (nfreed < MAXREQ) freed_chunks[nfreed++] = ptr;
                break;
            }
        }
    }
    __libc_free(ptr);
}

static void hex_line(const char *tag, const unsigned char *p, size_t n) {
    printf("%s ", tag);
    for (size_t i = 0; i < n; ++i) printf("%02x", p[i]);
    printf("\n");
}

static int run(const char *label, int m, const uint8_t *pk, const uint8_t *sk,
               const char *msg, uint64_t seed) {
    size_t mlen = strlen(msg), slen = 0;
    memset(live, 0, sizeof live);
    memset(freed_chunks, 0, sizeof freed_chunks);
    memset(slot, 0, sizeof slot);
    nreq = nsnap = nfreed = borrows = misses = nrng = 0;
    in_use = 0;
    mode = m;
    rng_state = seed;
    active = 1;
    OQS_STATUS st = OQS_SIG_sign(alg, sig, &slen, (const uint8_t *)msg, mlen, sk);
    active = 0;
    for (unsigned i = 0; i < nfreed; ++i) {
        volatile const unsigned char *q = freed_chunks[i];
        for (size_t j = 0; j < PAYLOAD; ++j) post[i][j] = q[j];
    }
    int ok = st == OQS_SUCCESS &&
             OQS_SIG_verify(alg, (const uint8_t *)msg, mlen, sig, slen, pk) == OQS_SUCCESS;
    printf("RUN %s %d %d %zu %u %u %u %d\n", label, m, ok, slen, nreq, borrows, misses, in_use);
    for (unsigned i = 0; i < nrng; ++i) {
        size_t n = rng_len[i] < RNGCAP ? rng_len[i] : RNGCAP;
        printf("RNG %zu ", rng_len[i]);
        for (size_t j = 0; j < n; ++j) printf("%02x", rng_log[i][j]);
        printf("\n");
    }
    for (unsigned i = 0; i < nsnap; ++i) hex_line("SNAP", snap[i], PAYLOAD);
    for (unsigned i = 0; i < nfreed; ++i) hex_line("FREED", post[i], PAYLOAD);
    hex_line("SLOT", slot, PAYLOAD);
    return ok;
}

int main(void) {
    OQS_init();
    OQS_randombytes_custom_algorithm(det_rng);
    alg = OQS_SIG_new("Falcon-padded-512");
    if (!alg) { fputs("Falcon-padded-512 unavailable\n", stderr); return 2; }
    printf("VER %s\n", OQS_version());
    uint8_t *pka = malloc(alg->length_public_key), *ska = malloc(alg->length_secret_key);
    uint8_t *pkb = malloc(alg->length_public_key), *skb = malloc(alg->length_secret_key);
    sig = malloc(alg->length_signature);
    if (!pka || !ska || !pkb || !skb || !sig) return 2;
    rng_state = 0x9e3779b97f4a7c15ULL;
    if (OQS_SIG_keypair(alg, pka, ska) != OQS_SUCCESS) return 2;
    rng_state = 0xd1b54a32d192ed03ULL;
    if (OQS_SIG_keypair(alg, pkb, skb) != OQS_SUCCESS) return 2;
    const uint64_t s1 = 0x0123456789abcdefULL, s2 = 0x0fedcba987654321ULL;
    const char *m1 = "SITOSHI-FALCON-RESIDUE-1", *m2 = "SITOSHI-FALCON-RESIDUE-2";
    int ok = 1;
    ok &= run("heap_base", MODE_HEAP, pka, ska, m1, s1);
    ok &= run("heap_repeat", MODE_HEAP, pka, ska, m1, s1);
    ok &= run("heap_new_rng", MODE_HEAP, pka, ska, m1, s2);
    ok &= run("heap_new_msg", MODE_HEAP, pka, ska, m2, s1);
    ok &= run("heap_new_key", MODE_HEAP, pkb, skb, m1, s1);
    ok &= run("slot_wipe", MODE_SLOT_WIPE, pka, ska, m1, s1);
    ok &= run("slot_nowipe", MODE_SLOT_NOWIPE, pka, ska, m1, s1);
    wipe(ska, alg->length_secret_key);
    wipe(skb, alg->length_secret_key);
    free(sig); free(skb); free(pkb); free(ska); free(pka);
    OQS_SIG_free(alg);
    OQS_destroy();
    return ok ? 0 : 1;
}
'''

SEEDLEN = 48
LANES = 17
PAYLOAD = 224
LABELS = ['heap_base', 'heap_repeat', 'heap_new_rng', 'heap_new_msg',
          'heap_new_key', 'slot_wipe', 'slot_nowipe']


def check(cond, msg):
    if not cond:
        print('FAIL ' + msg)
        sys.exit(1)


def rate_lanes(seed):
    out = hashlib.shake_256(seed).digest(8 * LANES)
    return [out[8 * j:8 * j + 8] for j in range(LANES)]


def complement(b):
    return bytes(x ^ 0xFF for x in b)


def lane_hits(buf, lanes):
    present = {buf[o:o + 8] for o in range(0, len(buf) - 7, 8)}
    return sum(1 for lane in lanes if lane in present or complement(lane) in present)


def detector_controls():
    a = rate_lanes(b'\x01' * SEEDLEN)
    b = rate_lanes(b'\x02' * SEEDLEN)
    stored = b''.join(complement(l) if j in (1, 2, 8, 12) else l for j, l in enumerate(a))
    stored = (bytes(8) + stored).ljust(PAYLOAD, b'\x00')
    other = b''.join(b).ljust(PAYLOAD, b'\x00')
    result = {
        'complemented_state_at_offset_8': lane_hits(stored, a),
        'zero_buffer': lane_hits(bytes(PAYLOAD), a),
        'other_seed_state': lane_hits(other, a),
    }
    check(result == {'complemented_state_at_offset_8': LANES, 'zero_buffer': 0,
                     'other_seed_state': 0}, 'lane detector controls: %r' % result)
    return result


def build_and_run():
    with tempfile.TemporaryDirectory() as tmp:
        src = os.path.join(tmp, 'probe.c')
        exe = os.path.join(tmp, 'probe')
        with open(src, 'w') as fh:
            fh.write(C_SOURCE)
        cmd = ['gcc', '-std=c11', '-O1', '-Wall', '-D_GNU_SOURCE', src, '-o', exe,
               '-I/usr/local/include', '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib',
               '-loqs', '-pthread']
        cc = subprocess.run(cmd, capture_output=True, text=True)
        check(cc.returncode == 0, 'compile: ' + cc.stderr[-2000:])
        res = subprocess.run([exe], capture_output=True, text=True, timeout=180)
        check(res.returncode == 0, 'probe exit %d: %s' % (res.returncode, res.stderr[-2000:]))
        return res.stdout


def parse(text):
    runs, cur, version = {}, None, None
    for line in text.splitlines():
        parts = line.split()
        if not parts:
            continue
        tag = parts[0]
        if tag == 'VER':
            version = parts[1] if len(parts) > 1 else None
        elif tag == 'RUN':
            cur = {'mode': int(parts[2]), 'sig_ok': parts[3] == '1', 'sig_len': int(parts[4]),
                   'requests': int(parts[5]), 'borrows': int(parts[6]), 'misses': int(parts[7]),
                   'in_use': int(parts[8]), 'rng': [], 'snapshots': [], 'freed_heap': [],
                   'slot_final': None}
            runs[parts[1]] = cur
        elif tag == 'RNG':
            cur['rng'].append((int(parts[1]), bytes.fromhex(parts[2]) if len(parts) > 2 else b''))
        elif tag == 'SNAP':
            cur['snapshots'].append(bytes.fromhex(parts[1]))
        elif tag == 'FREED':
            cur['freed_heap'].append(bytes.fromhex(parts[1]))
        elif tag == 'SLOT':
            cur['slot_final'] = bytes.fromhex(parts[1])
    return version, runs


def nonzero(b):
    return sum(1 for x in b if x)


def main():
    controls = detector_controls()
    version, runs = parse(build_and_run())
    check(set(LABELS) <= set(runs), 'missing runs: %r' % sorted(set(LABELS) - set(runs)))
    for name in LABELS:
        r = runs[name]
        check(r['sig_ok'] and r['sig_len'] == 666, name + ': signature did not verify at 666 bytes')
        check(r['requests'] >= 1 and len(r['snapshots']) == r['requests'],
              '%s: %d requests, %d freed during the call' % (name, r['requests'], len(r['snapshots'])))
    base, rep = runs['heap_base'], runs['heap_repeat']
    check(base['snapshots'] == rep['snapshots'] and base['rng'] == rep['rng'],
          'probe is not deterministic under a fixed RNG seed')
    wipe = runs['slot_wipe']
    check(wipe['borrows'] >= 1 and wipe['in_use'] == 0 and wipe['slot_final'] == bytes(PAYLOAD),
          'Turn 554 wiping slot left residue or stayed busy')

    draws = [n for n, _ in base['rng']]
    seeds = [b for n, b in base['rng'] if n == SEEDLEN]
    seed = seeds[0] if len(seeds) == 1 else None
    lanes = rate_lanes(seed) if seed else None

    def hits(buf):
        return lane_hits(buf, lanes) if lanes else None

    at_free = [{'request': i + 1, 'nonzero_bytes': nonzero(s), 'seed_lanes': hits(s)}
               for i, s in enumerate(base['snapshots'])]
    freed_heap = [{'chunk': i + 1, 'nonzero_bytes': nonzero(s), 'seed_lanes': hits(s)}
                  for i, s in enumerate(base['freed_heap'])]
    nowipe = runs['slot_nowipe']
    nowipe_final = {'borrows': nowipe['borrows'], 'misses': nowipe['misses'],
                    'nonzero_bytes': nonzero(nowipe['slot_final']),
                    'seed_lanes': hits(nowipe['slot_final'])}
    wipe_final = {'borrows': wipe['borrows'], 'misses': wipe['misses'],
                  'nonzero_bytes': nonzero(wipe['slot_final']),
                  'seed_lanes': hits(wipe['slot_final'])}

    def differs(other, i):
        o = runs[other]['snapshots']
        return i >= len(o) or o[i] != base['snapshots'][i]

    dependence = [{'request': i + 1,
                   'changes_with_rng_seed': differs('heap_new_rng', i),
                   'changes_with_message': differs('heap_new_msg', i),
                   'changes_with_secret_key': differs('heap_new_key', i)}
                  for i in range(len(base['snapshots']))]

    max_free = max((a['seed_lanes'] or 0) for a in at_free)
    max_heap = max([(a['seed_lanes'] or 0) for a in freed_heap] or [0])
    blockers = []
    if seed is None:
        verdict = 'INCONCLUSIVE: signing drew %r bytes; no single 48-byte seed draw to test' % draws
    elif max_free == 0 and all(a['nonzero_bytes'] == 0 for a in at_free):
        verdict = ('CLEANSED: liboqs zeroed every 224-byte context before free(); '
                   'the Turn 554 slot wipe is defense in depth')
    elif max_free == 0:
        verdict = ('NONZERO_UNMATCHED: contexts reached free() nonzero but held no '
                   'SHAKE256(seed) rate lane')
        blockers.append('fn-dsa-512: identify the nonzero 224-byte context contents before '
                        'a Falcon wallet profile is adopted')
    else:
        verdict = ('LEAK: the sampler context reached free() holding %d/17 SHAKE256(seed) rate '
                   'lanes; the freed glibc chunk held %d/17 after signing returned; Turn 554 '
                   'without its wipe held %d/17' % (max_free, max_heap,
                                                   nowipe_final['seed_lanes'] or 0))
        blockers.append('fn-dsa-512 wallet profile: cleanse the 224-byte sampler SHAKE context '
                        'on every free path, including slot misses and host-heap fallback')

    report = {
        'schema': 'sitoshi/redteam/falcon-sampler-seed-residue/1',
        'target': 'Turn 554 falcon_reusable_signing_slot.c (wipe on return) and its '
                  'one-byte-short glibc fallback',
        'liboqs': version,
        'signing_rng_draws_bytes': draws,
        'detector_controls': controls,
        'requests_per_signature': base['requests'],
        'at_free_entry': at_free,
        'freed_glibc_chunks_after_return': freed_heap,
        'slot_with_wipe_after_return': wipe_final,
        'slot_without_wipe_after_return': nowipe_final,
        'snapshot_dependence': dependence,
        'verdict': verdict,
        'open_blockers': blockers,
        'v0_4': 'unaffected: no SIT-BIP-0102 or 0103 signing path uses Falcon',
        'scope': 'Host x86-64 glibc interposition of aligned_alloc/free during OQS_SIG_sign; '
                 'deterministic OQS randomness; disposable keys; sampler stack state and '
                 'physical wallets not measured.',
        'verify_cmd': 'python3 implementation/redteam/falcon_sampler_seed_residue.py',
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS Falcon sampler-seed residue audit: harness deterministic, 7/7 signatures '
          'verified, detector controls 3/3, wiping slot clean; ' + verdict)


if __name__ == '__main__':
    main()
