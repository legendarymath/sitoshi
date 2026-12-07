"""Compare two complete, authenticated Falcon-padded-512 restores on fresh test keys.

Run from any directory. Pass --update-draft to archive the first passing receipt.
Both native paths decode the enrolled public key on every restore. Only transform
constants are shared across keys. All keys and signatures in this test are synthetic.
"""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
N, Q = 512, 12289
SCHEME = 'Falcon-padded-512'
DOMAIN = b'Sitoshi/Falcon512/restore-comparison/v1'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
MARK = '// release-falcon-seedless-transform-restore-v1'

C = r'''
#include <stdint.h>
#include <string.h>
#include <openssl/crypto.h>
#include <openssl/sha.h>
#define N 512
#define Q 12289
static int twist[N], untwist[N], forward[N], backward[N], inv_n;
static const unsigned char domain[] = "Sitoshi/Falcon512/restore-comparison/v1";
static int modq(int x) { int r = x % Q; return r < 0 ? r + Q : r; }
static int power(int a, int e) {
    int r = 1;
    while (e) {
        if (e & 1) r = r*a % Q;
        a = a*a % Q;
        e >>= 1;
    }
    return r;
}
static void powers(int *table, int base) {
    table[0] = 1;
    for (int i = 1; i < N; ++i) table[i] = table[i-1]*base % Q;
}
int initialize(void) {
    int psi = 2;
    while (psi < Q && power(psi, N) != Q-1) ++psi;
    if (psi == Q) return 0;
    int w = psi*psi % Q;
    powers(twist, psi); powers(untwist, power(psi, Q-2));
    powers(forward, w); powers(backward, power(w, Q-2));
    inv_n = power(N, Q-2);
    return psi;
}
static void transform(int *a, const int *roots) {
    for (int i = 1, j = 0; i < N; ++i) {
        int bit = N/2;
        while (j & bit) { j ^= bit; bit >>= 1; }
        j ^= bit;
        if (i < j) { int tmp = a[i]; a[i] = a[j]; a[j] = tmp; }
    }
    for (int span = 2; span <= N; span *= 2) {
        int half = span/2, stride = N/span;
        for (int start = 0; start < N; start += span) {
            for (int j = 0; j < half; ++j) {
                int u = a[start+j], v = a[start+j+half]*roots[j*stride] % Q;
                a[start+j] = u+v >= Q ? u+v-Q : u+v;
                a[start+j+half] = u-v < 0 ? u-v+Q : u-v;
            }
        }
    }
}
/* Expose the implemented forward map for the exhaustive monomial-basis test. */
void evaluate(int *a) {
    for (int i = 0; i < N; ++i) a[i] = modq(a[i]*twist[i]);
    transform(a, forward);
}
void interpolate(int *a) {
    transform(a, backward);
    for (int i = 0; i < N; ++i) a[i] = (a[i]*inv_n % Q)*untwist[i] % Q;
}
static int field(const unsigned char *p, int i, int width) {
    int v = 0;
    for (int k = i*width; k < (i+1)*width; ++k)
        v = 2*v + ((p[k/8] >> (7-k%8)) & 1);
    return v;
}
/* Python checks argument lengths before passing pointers to this fixed-size ABI. */
int restore(int fast, const unsigned char *backup, const unsigned char *pk,
            const unsigned char *anchor, unsigned char *out) {
    int f[N], h[N], g[N] = {0};
    unsigned char sk[1281], digest[32];
    if (backup[0] != 0x59 || pk[0] != 0x09) return 0;
    for (int i = 0; i < N; ++i) {
        int s = field(backup+1, i, 6);
        f[i] = s >= 32 ? s-64 : s;
        h[i] = field(pk+1, i, 14);
        if (f[i] == -32 || h[i] >= Q || backup[385+i] == 128) return 0;
    }
    if (fast) {
        evaluate(f); evaluate(h);
        for (int i = 0; i < N; ++i) g[i] = f[i]*h[i] % Q;
        interpolate(g);
    } else {
        for (int i = 0; i < N; ++i) {
            for (int j = 0; j < N; ++j) {
                int k = i+j, term = f[i]*h[j];
                g[k % N] += k < N ? term : -term;
            }
        }
    }
    memcpy(sk, backup, 385);
    memcpy(sk+769, backup+385, 512);
    uint32_t bits = 0;
    int used = 0, pos = 385;
    for (int i = 0; i < N; ++i) {
        int v = modq(g[i]);
        if (v > Q/2) v -= Q;
        if (v < -31 || v > 31) return 0;
        bits = (bits << 6) | ((uint32_t)v & 63u);
        used += 6;
        if (used >= 8) { used -= 8; sk[pos++] = (unsigned char)(bits >> used); }
    }
    if (pos != 769 || used != 0) return 0;
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, domain, sizeof(domain)-1);
    SHA256_Update(&ctx, pk, 897);
    SHA256_Update(&ctx, sk, sizeof(sk));
    SHA256_Final(digest, &ctx);
    if (CRYPTO_memcmp(digest, anchor, 32)) return 0;
    memcpy(out, sk, sizeof(sk));
    return 1;
}
'''


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def excluded(name, *conditions):
    solver = z3.Solver()
    solver.add(*conditions)
    check(solver.check() == z3.unsat, name)
    return name


def algebra(lib, psi):
    check(1 < psi < Q and pow(psi, N, Q) == Q-1, 'root order')
    nodes = [pow(psi, 2*j+1, Q) for j in range(N)]
    check(len(set(nodes)) == N and all(pow(x, N, Q) == Q-1 for x in nodes), 'evaluation nodes')
    arr = ctypes.c_int * N
    truth = [1]*N
    for degree in range(N):
        v = arr()
        v[degree] = 1
        lib.evaluate(v)
        check(list(v) == truth, f'forward basis {degree}')
        lib.interpolate(v)
        check(all(x == int(i == degree) for i, x in enumerate(v)), f'inverse basis {degree}')
        truth = [a*b % Q for a, b in zip(truth, nodes)]
    # Each output of the dense product receives exactly N signed terms. The
    # accumulator lemma advances the bound one term even at the final iteration.
    t, acc, term, u, v = z3.Ints('t acc term u v')
    bound = 31*(Q-1)
    lemmas = [excluded('dense signed accumulator', t >= 0, t < N,
                       abs_z(acc) <= t*bound, abs_z(term) <= bound,
                       z3.Or(abs_z(acc+term) > (t+1)*bound, abs_z(acc+term) >= 2**31)),
              excluded('canonical butterfly residues', u >= 0, u < Q, v >= 0, v < Q,
                       z3.Or(z3.If(u+v >= Q, u+v-Q, u+v) != (u+v) % Q,
                             z3.If(u-v < 0, u-v+Q, u-v) != (u-v) % Q)),
              excluded('field product fits signed int32', u >= 0, u < Q, v >= 0, v < Q,
                       u*v >= 2**31),
              excluded('six-bit centered lift unique', u >= -31, u <= 31,
                       v >= -31, v <= 31, (u-v) % Q == 0, u != v)]
    return {'psi': psi, 'forward_matrix_entries_checked': N*N,
            'basis_round_trips': N, 'z3_unsat': lemmas}


def abs_z(x):
    return z3.If(x >= 0, x, -x)


def enrollments():
    rows = []
    for i in range(8):
        with oqs.Signature(SCHEME) as signer:
            pk = signer.generate_keypair()
            sk = signer.export_secret_key()
        check((len(pk), len(sk), sk[0], pk[0]) == (897, 1281, 0x59, 9), 'stock encoding')
        rows.append((sk[:385]+sk[769:], pk, hashlib.sha256(DOMAIN+pk+sk).digest(), sk))
    check(len({pk for _, pk, _, _ in rows}) == len(rows), 'distinct enrollments')
    return rows


def run_panel(lib, rows):
    out = ctypes.create_string_buffer(1281)
    def call(mode, backup, pk, anchor):
        check((len(backup), len(pk), len(anchor)) == (897, 897, 32), 'native argument lengths')
        return lib.restore(mode, backup, pk, anchor, out)
    for i, (backup, pk, anchor, sk) in enumerate(rows):
        msg = hashlib.sha256(b'Falcon release restore payment'+bytes([i])).digest()
        for mode in (0, 1):
            check(call(mode, backup, pk, anchor) == 1 and out.raw == sk, 'exact restore')
            with oqs.Signature(SCHEME, secret_key=out.raw) as signer:
                sig = signer.sign(msg)
            with oqs.Signature(SCHEME) as verifier:
                check(verifier.verify(msg, sig, pk), 'intended payment')
                check(not verifier.verify(msg+b'!', sig, pk), 'altered payment')
            # This change to F preserves valid signed-byte encoding and leaves h*f intact.
            last = 1 if backup[-1] == 0 else 0
            check(call(mode, backup[:-1]+bytes([last]), pk, anchor) == 0, 'edited F accepted')
            check(call(mode, backup, rows[(i+1)%len(rows)][1], anchor) == 0, 'other enrollment accepted')
            check(call(mode, backup, pk, bytes([anchor[0]^1])+anchor[1:]) == 0, 'edited anchor accepted')
    visits = []
    repeats = 4
    for rnd in range(12):
        order = (0, 1) if rnd % 2 == 0 else (1, 0)
        fixtures = rows[rnd % len(rows):]+rows[:rnd % len(rows)]
        ns = [0, 0]
        for mode in order:
            start = time.perf_counter_ns()
            for _ in range(repeats):
                for backup, pk, anchor, _sk in fixtures:
                    check(call(mode, backup, pk, anchor) == 1, 'timed restore')
            ns[mode] = time.perf_counter_ns()-start
        visits.append({'order': order, 'ns': ns})
    count = repeats*len(rows)
    us = [statistics.median(row['ns'][i] for row in visits)/(1000*count) for i in (0, 1)]
    ratio = statistics.median(row['ns'][1]/row['ns'][0] for row in visits)
    return {'enrollments': len(rows), 'exact_restores': 2*len(rows),
            'verified_payments': 2*len(rows), 'altered_payments_rejected': 2*len(rows),
            'restore_negative_controls': 6*len(rows), 'restores_per_mode_per_round': count,
            'raw_paired_rounds': visits, 'median_us_dense_transform': us,
            'median_paired_transform_over_dense': ratio,
            'transform_faster_rounds': sum(r['ns'][1] < r['ns'][0] for r in visits)}


def archive(result, tempdir):
    import fcntl
    draft = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    dense, fast = result['panel']['median_us_dense_transform']
    ratio = result['panel']['median_paired_transform_over_dense']
    wins = result['panel']['transform_faster_rounds']
    section = f'''\n\n{MARK}
== Recovering an enrolled Falcon key without the original key-generation seed

Turn 2525 recovered eight stock Falcon-padded-512 signing keys. Keeping the two remaining secret polynomials takes 897 bytes. The enrollment digest brings the backup to 929 bytes when the wallet already retains the 897-byte enrolled public key. A separate public-key copy raises the total to 1,826 bytes. Keeping the intact signing key and the same size digest takes 1,313 bytes. Recovery assumes an independently trusted enrollment digest.

An independent comparison recovered eight fresh keys with both dense negacyclic multiplication and a 512-point number-theoretic transform. Each path decoded the public key, reconstructed the omitted polynomial, serialized the signing key and checked a SHA-256 enrollment digest. All 16 restored keys matched their originals byte for byte. Their signatures verified on the intended payments and failed on the altered payments.

On one pinned {platform.machine().replace('_','-')} logical CPU, median warm restore time was {dense:.3f} µs for the dense path and {fast:.3f} µs for the transform path. The median paired transform-to-dense time ratio was {ratio:.5f} over 12 rounds. The transform was faster in {wins} rounds. Both paths included the Python-to-native call and reused key-independent constants. Signing was timed separately from neither path and was performed only during correctness checks.

The native forward transform matched evaluation at every root for all 512 monomials. The inverse recovered every basis vector. Z3 checked the signed accumulator bound, butterfly residue arithmetic, field-product width and uniqueness of the six-bit lift. This host experiment measures wallet recovery. The direct FE-1 block-verification panel and physical cross-architecture reports remain open under R6.5.
'''
    section = section.replace('Signing was timed separately from neither path and was performed only during correctness checks.', 'The correctness checks exercised signing before timing began.')
    fd = os.open(draft.parent, os.O_RDONLY)
    try:
        fcntl.flock(fd, fcntl.LOCK_EX)
        old = draft.read_bytes()
        if MARK.encode() in old:
            return 'previous passing receipt already archived'
        with tempfile.NamedTemporaryFile(dir=draft.parent, prefix='.falcon-restore-', suffix='.typ', delete=False) as src:
            candidate = Path(src.name)
        try:
            candidate.write_bytes(old+section.encode('utf-8'))
            candidate.chmod(draft.stat().st_mode & 0o777)
            subprocess.run(['typst','compile','--root',str(ROOT),str(candidate),str(tempdir/'draft-check.pdf')], check=True)
            check(draft.read_bytes() == old, 'draft changed during compile')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
        return 'updated after private compile'
    finally:
        os.close(fd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    pdf = ROOT/'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
    check(hashlib.sha256(pdf.read_bytes()).hexdigest() == V13, 'public v1.3 digest')
    c2 = ROOT/'specs/drafts/sit_bip_0002_r6_5_c2_falcon_seal_k1_anchor.py'
    replay = subprocess.run([sys.executable, str(c2)], cwd=ROOT, capture_output=True, text=True, check=True)
    receipt = next((line for line in replay.stdout.splitlines() if line.startswith('PASS:') and 'C2_FALCON_ROWS_SEALED_K1_ANCHOR_NORMALIZED' in line), '')
    check('FA=1613 FE=1800' in receipt and '23/23' in receipt, 'SIT-BIP-0002 C2 receipt')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as work:
        td = Path(work)
        src, obj = td/'restore.c', td/'restore.so'
        src.write_text(C, encoding='utf-8')
        subprocess.run(['cc','-std=c11','-O3','-fPIC','-shared','-Wno-deprecated-declarations',str(src),'-lcrypto','-o',str(obj)], check=True)
        lib = ctypes.CDLL(str(obj))
        for fn in (lib.evaluate, lib.interpolate):
            fn.argtypes = [ctypes.POINTER(ctypes.c_int)]
            fn.restype = None
        lib.initialize.argtypes = []
        lib.initialize.restype = ctypes.c_int
        lib.restore.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_char_p, ctypes.c_char_p, ctypes.POINTER(ctypes.c_char)]
        lib.restore.restype = ctypes.c_int
        result = {'formal': algebra(lib, lib.initialize()), 'cpu': cpu,
                  'architecture': platform.machine(), 'public_v13_sha256': V13,
                  'sitoshi_c2_replay': receipt, 'panel': run_panel(lib, enrollments()),
                  'scope': 'Fresh stock test keys, trusted enrollment digest, warm single-host restore. New dense control and transform share framing. Timing excludes signing and key generation.'}
        result['draft'] = archive(result, td) if args.update_draft else 'verification only'
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
