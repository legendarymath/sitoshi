"""Check the terminal BIP-341 x-only comparison used by SR-1H public claims.

Run from any directory with python3 FILE. Pass --archive to record the first
verified measurement in the working Typst draft after a private compilation.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
FIELD = 2**256 - 2**32 - 977
MARK = '// release-editor: bip86-projective-output-match-v1'
NATIVE = r'''
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <openssl/sha.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define COUNT 255
#define TRIALS 12
#define REQUIRE(v) do { if (!(v)) { fprintf(stderr, "check failed at line %d\n", __LINE__); exit(2); } } while (0)

typedef struct { EC_POINT *internal, *offset; BIGNUM *expected, *changed; } Claim;
static Claim claims[COUNT];
static EC_GROUP *group;
static EC_POINT *sum;
static BN_CTX *ctx;
static BIGNUM *prime, *x, *z, *product;

/* Inputs are already parsed. Reject infinity and noncanonical output keys in both paths. */
static int matches(const EC_POINT *point, const BIGNUM *key, int projective) {
    if (BN_is_negative(key) || BN_cmp(key, prime) >= 0 || EC_POINT_is_at_infinity(group, point)) return 0;
    if (!projective) {
        REQUIRE(EC_POINT_get_affine_coordinates_GFp(group, point, x, NULL, ctx));
        return BN_cmp(key, x) == 0;
    }
    REQUIRE(EC_POINT_get_Jprojective_coordinates_GFp(group, point, x, NULL, z, ctx));
    REQUIRE(!BN_is_zero(z));
    if (BN_is_one(z)) return BN_cmp(key, x) == 0;
    REQUIRE(BN_mod_sqr(product, z, prime, ctx));
    REQUIRE(BN_mod_mul(product, product, key, prime, ctx));
    return BN_cmp(product, x) == 0;
}

static void fixtures(void) {
    BIGNUM *order = BN_new(), *scalar = BN_new(), *ix = BN_new(), *iy = BN_new();
    unsigned char tag[32], preimage[96], digest[32], compressed[33];
    REQUIRE(order && scalar && ix && iy);
    REQUIRE(EC_GROUP_get_order(group, order, ctx));
    REQUIRE(SHA256((const unsigned char *)"TapTweak", 8, tag));
    memcpy(preimage, tag, 32); memcpy(preimage + 32, tag, 32);
    for (int i = 0; i < COUNT; ++i) {
        Claim *c = &claims[i];
        char seed[80];
        int len = snprintf(seed, sizeof(seed), "sitoshi/release/projective-output/v1/%d", i);
        REQUIRE(len > 0 && (size_t)len < sizeof(seed));
        REQUIRE(SHA256((const unsigned char *)seed, (size_t)len, digest));
        REQUIRE(BN_bin2bn(digest, 32, scalar));
        REQUIRE(!BN_is_zero(scalar) && BN_cmp(scalar, order) < 0);
        c->internal = EC_POINT_new(group); c->offset = EC_POINT_new(group);
        REQUIRE(c->internal && c->offset);
        REQUIRE(EC_POINT_mul(group, c->internal, scalar, NULL, NULL, ctx));
        REQUIRE(EC_POINT_get_affine_coordinates_GFp(group, c->internal, ix, iy, ctx));
        if (BN_is_odd(iy)) REQUIRE(EC_POINT_invert(group, c->internal, ctx));
        REQUIRE(BN_bn2binpad(ix, preimage + 64, 32) == 32);
        REQUIRE(SHA256(preimage, sizeof(preimage), digest));
        REQUIRE(BN_bin2bn(digest, 32, scalar) && BN_cmp(scalar, order) < 0);
        REQUIRE(EC_POINT_mul(group, c->offset, scalar, NULL, NULL, ctx));
        REQUIRE(EC_POINT_add(group, sum, c->internal, c->offset, ctx));
        REQUIRE(EC_POINT_point2oct(group, sum, POINT_CONVERSION_COMPRESSED, compressed, 33, ctx) == 33);
        REQUIRE(compressed[0] == 2 || compressed[0] == 3);
        c->expected = BN_bin2bn(compressed + 1, 32, NULL); c->changed = BN_new();
        REQUIRE(c->expected && c->changed);
        REQUIRE(BN_mod_add(c->changed, c->expected, BN_value_one(), prime, ctx));
        for (int j = 0; j < i; ++j) REQUIRE(BN_cmp(c->expected, claims[j].expected) != 0);
        for (int mode = 0; mode < 2; ++mode) {
            REQUIRE(matches(sum, c->expected, mode)); REQUIRE(!matches(sum, c->changed, mode));
        }
    }
    BN_free(order); BN_free(scalar); BN_free(ix); BN_free(iy);
}

static void controls(void) {
    EC_POINT *point = EC_POINT_new(group);
    BIGNUM *ax = BN_new(), *ay = BN_new(), *scale = BN_new(), *s2 = BN_new(), *s3 = BN_new();
    REQUIRE(point && ax && ay && scale && s2 && s3);
    REQUIRE(EC_POINT_add(group, point, claims[0].internal, claims[0].offset, ctx));
    REQUIRE(EC_POINT_get_affine_coordinates_GFp(group, point, ax, ay, ctx));
    REQUIRE(BN_set_word(scale, 7)); REQUIRE(BN_mod_sqr(s2, scale, prime, ctx));
    REQUIRE(BN_mod_mul(s3, s2, scale, prime, ctx));
    REQUIRE(BN_mod_mul(ax, ax, s2, prime, ctx)); REQUIRE(BN_mod_mul(ay, ay, s3, prime, ctx));
    REQUIRE(EC_POINT_set_Jprojective_coordinates_GFp(group, point, ax, ay, scale, ctx));
    REQUIRE(EC_POINT_is_on_curve(group, point, ctx) == 1);
    for (int mode = 0; mode < 2; ++mode) {
        REQUIRE(matches(point, claims[0].expected, mode));
        REQUIRE(!matches(point, claims[0].changed, mode)); REQUIRE(!matches(point, prime, mode));
    }
    REQUIRE(EC_POINT_invert(group, point, ctx));
    REQUIRE(matches(point, claims[0].expected, 0) && matches(point, claims[0].expected, 1));
    REQUIRE(EC_POINT_set_to_infinity(group, point));
    REQUIRE(!matches(point, claims[0].expected, 0) && !matches(point, claims[0].expected, 1));
    EC_POINT_free(point); BN_free(ax); BN_free(ay); BN_free(scale); BN_free(s2); BN_free(s3);
}

static uint64_t cpu_ns(void) {
    struct timespec ts; REQUIRE(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

static uint64_t panel(int mode) {
    int accepted = 0;
    uint64_t start = cpu_ns();
    for (int i = 0; i < COUNT; ++i) {
        Claim *c = &claims[i];
        REQUIRE(EC_POINT_add(group, sum, c->internal, c->offset, ctx));
        accepted += matches(sum, c->expected, mode);
    }
    uint64_t elapsed = cpu_ns() - start;
    REQUIRE(accepted == COUNT && elapsed > 0);
    return elapsed;
}

int main(void) {
    group = EC_GROUP_new_by_curve_name(NID_secp256k1); ctx = BN_CTX_new();
    REQUIRE(group && ctx);
    sum = EC_POINT_new(group); prime = BN_new(); x = BN_new(); z = BN_new(); product = BN_new();
    REQUIRE(sum && prime && x && z && product);
    REQUIRE(EC_GROUP_get_curve_GFp(group, prime, NULL, NULL, ctx));
    fixtures(); controls();
    int nonunit = 0;
    for (int i = 0; i < COUNT; ++i) {
        REQUIRE(EC_POINT_add(group, sum, claims[i].internal, claims[i].offset, ctx));
        REQUIRE(EC_POINT_get_Jprojective_coordinates_GFp(group, sum, NULL, NULL, z, ctx));
        nonunit += !BN_is_one(z);
    }
    printf("%d\n", nonunit);
    panel(0); panel(1);
    for (int trial = 0; trial < TRIALS; ++trial) {
        uint64_t times[2]; int first = trial % 2;
        times[first] = panel(first); times[1-first] = panel(1-first);
        printf("%llu %llu\n", (unsigned long long)times[0], (unsigned long long)times[1]);
    }
    for (int i = 0; i < COUNT; ++i) {
        EC_POINT_free(claims[i].internal); EC_POINT_free(claims[i].offset);
        BN_free(claims[i].expected); BN_free(claims[i].changed);
    }
    EC_POINT_free(sum); BN_free(prime); BN_free(x); BN_free(z); BN_free(product);
    EC_GROUP_free(group); BN_CTX_free(ctx);
    return 0;
}
'''


def algebra():
    # w = Z². For a finite point, w has inverse i modulo the secp256k1 prime.
    # Each identity expresses one equality residual in terms of the other and wi-1.
    X, q, w, i, a, Z = z3.Ints('X q w i a Z')
    residual = X - q*w
    affine = X*i - q
    obligations = {
        'projective_to_affine': affine - (i*residual + q*(w*i-1)),
        'affine_to_projective': residual - (w*affine - X*(w*i-1)),
        'jacobian_rescaling': (a*a*X - q*(a*Z)*(a*Z)) - a*a*(X-q*Z*Z),
    }
    answers = {}
    for name, expr in obligations.items():
        solver = z3.Solver()
        solver.add(z3.simplify(expr, som=True) != 0)
        answers[name] = str(solver.check())
    m, n, k = z3.Ints('m n k')
    solver = z3.Solver()
    solver.add(m >= 0, m < FIELD, n >= 0, n < FIELD, m-n == k*FIELD, m != n)
    answers['canonical_encoding_unique'] = str(solver.check())
    if set(answers.values()) != {'unsat'}:
        raise RuntimeError(answers)
    return answers


def replays():
    files = ('release_mldsa44_hint_reference_crossover_z3.py', 'release_sr1h_scalar_range_prefix_deficits_z3.py')
    results = []
    for name in files:
        path = ROOT / 'implementation/formal' / name
        data = path.read_bytes()
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=100)
        if run.returncode:
            raise RuntimeError(f'{name} failed: {(run.stdout + run.stderr)[-3000:]}')
        results.append({'file': name, 'sha256': hashlib.sha256(data).hexdigest(), 'exit': run.returncode})
    return results


def benchmark(tmp):
    core = min(os.sched_getaffinity(0))
    source, exe = tmp / 'match.c', tmp / 'match'
    source.write_text(NATIVE, encoding='utf-8')
    subprocess.run(['cc', '-O3', '-std=gnu11', '-Wno-deprecated-declarations', str(source), '-lcrypto', '-o', str(exe)], check=True)
    old = os.sched_getaffinity(0)
    try:
        os.sched_setaffinity(0, {core})
        raw = subprocess.check_output([str(exe)], text=True, timeout=90).splitlines()
    finally:
        os.sched_setaffinity(0, old)
    nonunit = int(raw[0])
    rows = [list(map(int, line.split())) for line in raw[1:]]
    if not 0 <= nonunit <= 255 or len(rows) != 12 or any(len(row) != 2 or min(row) <= 0 for row in rows):
        raise ValueError('Incomplete native panel')
    return {'claims': 255, 'nonunit_Z_after_add': nonunit, 'core': core, 'paired_thread_cpu_ns_affine_projective': rows,
            'affine_batch_ms': statistics.median(a for a, b in rows)/1e6,
            'projective_batch_ms': statistics.median(b for a, b in rows)/1e6,
            'median_paired_projective_over_affine': statistics.median(b/a for a, b in rows),
            'projective_faster_pairs': sum(b < a for a, b in rows),
            'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0],
            'openssl_cli': subprocess.check_output(['openssl', 'version'], text=True).strip()}


def archive(result, tmp):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    if MARK.encode() in original:
        return 'first verified measurement already present'
    section = f'''\n\n{MARK}
== Checking the final Taproot output in BIP-86 recovery

Turn 1749 measured 173.636 ms for 255 mixed receive and change claims with branch reuse on OpenSSL. The Schnorr allowance took 154.062 ms. All 12 paired trials exceeded the allowance.

A finite secp256k1 point in Jacobian coordinates has affine x-coordinate $X / Z^2$. Given the canonical output key $q$, a verifier can check $X = q Z^2$ in the base field and reject infinity separately. The output script supplies all 32 key bytes. Either point parity has the same x-coordinate. Z3 checked both directions of the residual identity, invariance under projective rescaling, and uniqueness of the canonical encoding.

The native replay used 255 distinct synthetic internal keys and their BIP-341 tweaks. Each timed path added the same two points and checked the resulting output key. Across 12 paired trials on one core, the median batch times were {result['affine_batch_ms']:.3f} ms with affine conversion and {result['projective_batch_ms']:.3f} ms with direct comparison. The median paired ratio was {result['median_paired_projective_over_affine']:.4f}. Direct comparison took less CPU time in {result['projective_faster_pairs']} pairs. The group addition returned a nonunit projective denominator for {result['nonunit_Z_after_add']} of the 255 outputs.

These timings cover the final addition and output comparison. Branch derivation, tweak hashing, scalar multiplication, transaction processing and payment-proof verification require separate accounting. F36 remains open.
'''
    candidate = None
    try:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
            handle.write(original + section.encode('utf-8'))
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(tmp/'private.pdf')], cwd=ROOT, check=True, timeout=120)
        if draft.read_bytes() != original:
            raise RuntimeError('Draft changed during compilation; rerun against the current text')
        candidate.chmod(draft.stat().st_mode & 0o777)
        os.replace(candidate, draft)
        return 'added after private Typst compile'
    finally:
        if candidate is not None:
            candidate.unlink(missing_ok=True)


def release_hashes():
    folder = ROOT/'specs/releases'
    manifest = (folder/'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    checked = {}
    for pdf in sorted(folder.glob('Sitoshi-PQ-BTC-v*.pdf')):
        lines = [line for line in manifest.splitlines() if re.search(r'(?<![\w.-])' + re.escape(pdf.name) + r'(?![\w.-])', line)]
        if len(lines) != 1:
            raise ValueError(f'Missing or ambiguous manifest entry for {pdf.name}')
        digests = re.findall(r'(?i)\b[0-9a-f]{64}\b', lines[0])
        digest = hashlib.sha256(pdf.read_bytes()).hexdigest()
        if len(digests) != 1 or digests[0].lower() != digest:
            raise ValueError(f'Manifest mismatch for {pdf.name}')
        checked[pdf.name] = digest
    expected = {f'Sitoshi-PQ-BTC-v0.{v}.pdf' for v in range(1, 10)}
    if not expected.issubset(checked):
        raise ValueError('Missing historical release PDF')
    return checked


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    result = {'z3_disagreements': algebra(), 'solver_version': z3.get_version_string(), 'repository_replays': replays()}
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        result['terminal_check'] = benchmark(tmp)
        print(json.dumps({'terminal_measurement': result['terminal_check']}), flush=True)
        result['release_sha256'] = release_hashes()
        result['archive'] = archive(result['terminal_check'], tmp) if args.archive else 'measurement only'
    result.update(status='PASS', full_payment_verifier_ms=None, serialized_payment_proof_bytes=None, public_release_requested=False)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
