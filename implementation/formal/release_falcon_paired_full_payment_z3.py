"""Replay T2509 with an instrumented, statically linked PQClean verifier and C99."""
import argparse
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
SOURCE = Path('/workspace/sitoshi/tools/liboqs-r625-src')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
R73 = ROOT / 'specs/drafts/sit_bip_0002_r7_3_hint_codec_freeze.py'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
LABELS = ['reference_stock', 'reference_single', 'reference_paired', 'liboqs_dispatch']
MARK = '// release-falcon-complete-payment-c99'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def capture(cmd, **kwargs):
    return subprocess.check_output(cmd, text=True, **kwargs)


def prove_bound():
    # Each coefficient takes 9+q bits, and its magnitude is at least 128*q.
    a, b = z3.Ints('falcon_high_a falcon_high_b')
    squares = lambda v: z3.Sum([z3.If(v == i, (128*i)**2, 0) for i in range(16)])
    solver = z3.Solver()
    solver.add(a >= 0, a <= 15, b >= 0, b <= 15, 18+a+b > 32)
    energy = squares(a) + squares(b)
    minimum = (128*7)**2 + (128*8)**2
    solver.push()
    solver.add(energy < minimum)
    require(solver.check() == z3.unsat, 'pair energy lower bound')
    solver.pop()
    solver.add(energy == minimum)
    require(solver.check() == z3.sat, 'pair energy equality witness')
    count = z3.Int('disjoint_refill_pairs')
    limit = 34034726
    solver = z3.Solver()
    solver.add(count >= 19, minimum*count <= limit)
    require(solver.check() == z3.unsat, 'signature refill ceiling')
    return {'minimum_refill_pair_squared_norm': minimum, 'norm_limit': limit,
            'maximum_refills_in_norm_accepted_body': limit // minimum}


NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { N = 64, PK = 897, SIG = 666, ROUNDS = 12 };
static uint8_t pk[N][PK], sig[N][SIG], msg[N][32];
static OQS_SIG *scheme;
static unsigned mode;
static uint64_t calls, refills;
extern int CLEAN(const uint8_t *, size_t, const uint8_t *, size_t, const uint8_t *);
extern size_t REAL(int16_t *, unsigned, const void *, size_t);

static void check(int ok, const char *reason) {
    if (!ok) { fprintf(stderr, "failed: %s\n", reason); exit(2); }
}

/* The first available bit is the MSB. Missing tail bits read as zero. */
static uint32_t window32(const uint8_t *buf, size_t len, size_t pos) {
    size_t i = pos >> 3;
    unsigned shift = (unsigned)(pos & 7);
    uint32_t word = 0;
    if (len-i >= 4) {
        word = ((uint32_t)buf[i] << 24) | ((uint32_t)buf[i+1] << 16)
             | ((uint32_t)buf[i+2] << 8) | buf[i+3];
    } else {
        for (size_t j = 0; j < len-i; ++j)
            word |= (uint32_t)buf[i+j] << (24-8*j);
    }
    if (shift) {
        word <<= shift;
        if (len-i > 4) word |= (uint32_t)buf[i+4] >> (8-shift);
    }
    return word;
}

static unsigned take(uint32_t word, size_t available, int16_t *out) {
    uint32_t unary = word << 8;
    if (!unary) return 0;
    unsigned high = (unsigned)__builtin_clz(unary);
    unsigned bits = 9+high;
    if (high > 15 || bits > available) return 0;
    int magnitude = (int)(high*128 + ((word >> 24) & 127));
    if (!magnitude && (word >> 31)) return 0;
    *out = (word >> 31) ? -magnitude : magnitude;
    return bits;
}

static size_t decode(int16_t *out, unsigned logn, const uint8_t *buf, size_t len, int paired) {
    size_t pos = 0, bits = len*8, n = (size_t)1 << logn;
    for (size_t i = 0; i < n;) {
        size_t left = bits-pos;
        uint32_t word = window32(buf, len, pos);
        unsigned first = take(word, left, &out[i]);
        if (!first) return 0;
        pos += first;
        ++i;
        if (paired && i < n) {
            size_t in_window = (left < 32 ? left : 32)-first;
            unsigned second = take(word << first, in_window, &out[i]);
            if (!second) {
                ++refills;
                second = take(window32(buf, len, pos), bits-pos, &out[i]);
            }
            if (!second) return 0;
            pos += second;
            ++i;
        }
    }
    if ((pos & 7) && (buf[pos >> 3] & ((1u << (8-(pos & 7)))-1))) return 0;
    return (pos+7)/8;
}

size_t WRAPPED(int16_t *out, unsigned logn, const void *data, size_t len) {
    ++calls;
    if (mode == 1 || mode == 2) return decode(out, logn, data, len, mode == 2);
    return REAL(out, logn, data, len);
}

static void put(uint8_t *out, unsigned *pos, unsigned bit) {
    if (bit) out[*pos >> 3] |= (uint8_t)(1u << (7-(*pos & 7)));
    ++*pos;
}

static void boundaries(void) {
    for (unsigned offset = 0; offset < 8; ++offset)
    for (unsigned a = 0; a < 16; ++a)
    for (unsigned b = 0; b < 16; ++b) {
        int16_t expected[4] = {1, (int16_t)(128*((offset+6)%8)+1),
                               (int16_t)(-((int)(128*a)+3)), (int16_t)(128*b+7)};
        uint8_t buf[16] = {0};
        unsigned pos = 0;
        for (int i = 0; i < 4; ++i) {
            if (i == 2) check((pos & 7)==offset, "target bit offset");
            unsigned mag = (unsigned)abs(expected[i]);
            put(buf, &pos, expected[i]<0);
            for (int k = 6; k >= 0; --k) put(buf, &pos, (mag >> k) & 1);
            for (unsigned j = 0; j < (mag >> 7); ++j) put(buf, &pos, 0);
            put(buf, &pos, 1);
        }
        size_t len = (pos+7)/8;
        for (mode = 0; mode < 3; ++mode) {
            int16_t got[4];
            uint64_t before = refills;
            check(WRAPPED(got, 2, buf, len)==len && !memcmp(got,expected,sizeof got), "boundary decode");
            if (mode == 2) check(refills-before == (unsigned)(a+b>14), "boundary refill");
            check(!WRAPPED(got, 2, buf, len-1), "truncated code");
            if (pos & 7) {
                buf[len-1] ^= 1;
                check(!WRAPPED(got, 2, buf, len), "nonzero tail bits");
                buf[len-1] ^= 1;
            }
        }
    }
    for (mode = 0; mode < 3; ++mode) {
        uint8_t bad[2] = {0x80,0x80}; int16_t got;
        check(!WRAPPED(&got, 0, bad, sizeof bad), "negative zero");
    }
}

static int verify(unsigned i) {
    if (mode == 3) return OQS_SIG_verify(scheme,msg[i],32,sig[i],SIG,pk[i]) == OQS_SUCCESS;
    return CLEAN(sig[i],SIG,msg[i],32,pk[i]) == 0;
}

static uint64_t now(void) {
    struct timespec ts;
    check(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts)==0, "thread clock");
    return (uint64_t)ts.tv_sec*1000000000ULL + ts.tv_nsec;
}

int main(int argc, char **argv) {
    check(argc==3, "digest and fixture paths");
    boundaries();
    OQS_init();
    scheme = OQS_SIG_new("Falcon-padded-512");
    check(scheme && scheme->length_public_key==PK && scheme->length_signature==SIG, "padded scheme");
    uint8_t *secret = malloc(scheme->length_secret_key);
    check(secret!=NULL, "key storage");
    FILE *input = fopen(argv[1], "rb"), *pub = fopen(argv[2], "wb");
    check(input && pub, "open fixtures");
    for (unsigned i = 0; i < N; ++i) {
        size_t len = 0;
        check(fread(msg[i],1,32,input)==32, "read digest");
        check(OQS_SIG_keypair(scheme,pk[i],secret)==OQS_SUCCESS, "key generation");
        check(OQS_SIG_sign(scheme,sig[i],&len,msg[i],32,secret)==OQS_SUCCESS && len==SIG, "sign");
        for (unsigned j = 0; j < i; ++j)
            check(memcmp(pk[i],pk[j],PK) && memcmp(sig[i],sig[j],SIG) && memcmp(msg[i],msg[j],32), "distinct fixtures");
        for (mode = 0; mode < 4; ++mode) {
            uint64_t before = calls;
            check(verify(i), "accepted payment");
            if (mode < 3) check(calls-before==1, "reference decoder interception");
            msg[i][0] ^= 1;
            check(!verify(i), "changed payment");
            msg[i][0] ^= 1;
        }
        int16_t stock[512], other[512];
        size_t used = REAL(stock,9,sig[i]+41,SIG-41);
        check(used>0, "stock signature body");
        for (unsigned paired = 0; paired < 2; ++paired) {
            uint64_t before = refills;
            check(decode(other,9,sig[i]+41,SIG-41,paired)==used && !memcmp(stock,other,sizeof stock), "stock coefficients");
            if (paired) check(refills-before<=18, "stock refill bound");
        }
        check(fwrite(pk[i],1,PK,pub)==PK && fwrite(msg[i],1,32,pub)==32 && fwrite(sig[i],1,SIG,pub)==SIG, "fixture record");
    }
    check(fclose(pub)==0 && fclose(input)==0, "finish fixture files");
    OQS_MEM_secure_free(secret,scheme->length_secret_key);
    const unsigned square[4] = {0,1,3,2};
    for (unsigned r = 0; r < ROUNDS; ++r) for (unsigned slot = 0; slot < 4; ++slot) {
        mode = (square[slot]+r)%4;
        unsigned ok = 0;
        uint64_t before = calls, start = now();
        for (unsigned j = 0; j < N; ++j) ok += verify((j+7*r)%N);
        uint64_t elapsed = now()-start;
        check(ok==N && elapsed>0, "timed batch");
        if (mode<3) check(calls-before==N, "one decoder call per timed verify");
        printf("%u %u %u %llu\n", r, slot, mode, (unsigned long long)elapsed);
    }
    OQS_SIG_free(scheme);
    OQS_destroy();
    return 0;
}
'''


def native(tmp):
    build = tmp / 'build'
    subprocess.run(['cmake', '-S', str(SOURCE), '-B', str(build), '-DCMAKE_BUILD_TYPE=Release',
                    '-DBUILD_SHARED_LIBS=OFF', '-DOQS_BUILD_ONLY_LIB=ON', '-DOQS_USE_OPENSSL=OFF',
                    '-DOQS_MINIMAL_BUILD=SIG_falcon_padded_512', '-DCMAKE_INTERPROCEDURAL_OPTIMIZATION=OFF'], check=True)
    subprocess.run(['cmake', '--build', str(build), '--target', 'oqs', '--parallel', '8'], check=True)
    archives = list(build.rglob('liboqs.a'))
    require(len(archives) == 1, 'expected one built archive')
    archive = archives[0]
    symbols = {line.split()[-1] for line in capture(['nm', '-g', '--defined-only', str(archive)]).splitlines() if line.strip()}
    suffix = 'crypto_sign_verify'
    clean = [s for s in symbols if 'padded512' in s.lower() and s.lower().endswith('_clean_'+suffix)]
    require(len(clean) == 1, f'padded clean verifier symbols: {clean}')
    decoder = clean[0][:-len(suffix)]+'comp_decode'
    require(decoder in symbols, 'stock coefficient decoder missing')
    driver, exe = tmp/'receipt.c', tmp/'receipt'
    driver.write_text(NATIVE, encoding='ascii')
    cc = shutil.which('cc') or 'gcc'
    subprocess.run([cc, '-std=c99', '-O3', '-I'+str(build/'include'), '-DCLEAN='+clean[0],
                    '-DREAL=__real_'+decoder, '-DWRAPPED=__wrap_'+decoder, str(driver), str(archive),
                    '-Wl,--wrap='+decoder, '-Wl,--no-as-needed', '-lpthread', '-lm', '-ldl', '-o', str(exe)], check=True)
    digests, fixtures = tmp/'digests', tmp/'fixtures'
    digests.write_bytes(b''.join(hashlib.sha256(b'Sitoshi Falcon complete verify fixture\x00'+i.to_bytes(4,'big')).digest() for i in range(64)))
    cpu = min(os.sched_getaffinity(0))
    raw = capture(['taskset', '-c', str(cpu), str(exe), str(digests), str(fixtures)])
    public_bytes = fixtures.read_bytes()
    require(len(public_bytes) == 64*(897+32+666), 'fixture record length')
    rows = [tuple(map(int, line.split())) for line in raw.splitlines()]
    require(len(rows)==48, 'missing timing visits')
    visits = {}
    for (r, slot), (rr, ss, mode, ns) in zip(itertools.product(range(12), range(4)), rows):
        require((rr,ss)==(r,slot) and mode==([0,1,3,2][slot]+r)%4 and ns>0, 'visit order or clock')
        visits[r, mode] = ns
    med = {label: statistics.median(visits[r,m]/64 for r in range(12)) for m,label in enumerate(LABELS)}
    ratios = [visits[r,2]/visits[r,1] for r in range(12)]
    return {'cpu': cpu, 'compiler': capture([cc,'--version']).splitlines()[0], 'archive_sha256': sha(archive.read_bytes()),
            'fixture_sha256': sha(public_bytes), 'digests_sha256': sha(digests.read_bytes()), 'clean_entry': clean[0],
            'visit_fields': ['round','slot','mode_index','thread_cpu_ns_for_64'], 'mode_order': LABELS, 'visits': rows,
            'median_ns_per_check': med, 'paired_over_single_by_round': ratios,
            'median_paired_over_single': statistics.median(ratios), 'paired_faster_rounds': sum(x<1 for x in ratios)}


def update_draft(timing):
    old = DRAFT.read_bytes()
    text = old.decode('utf-8')
    end = MARK+' end'
    require(text.count(MARK+' begin') == text.count(end) <= 1, 'ambiguous draft receipt')
    med = timing['median_ns_per_check']
    block = '\n'.join([MARK+' begin', '=== Complete Falcon signature verification on distinct payment digests', '',
        'One pinned RunPod core verified 64 distinct keys, 32-byte synthetic payment digests and padded signatures in each of 12 rounds. Each reference path called its coefficient decoder once per signature. All four paths rejected each changed digest.', '',
        'Median thread CPU time per signature was '+', '.join(f'{med[k]/1000:.3f} µs ({name})' for k,name in zip(LABELS,['stock reference','single-coefficient reference','paired reference','stock liboqs dispatch']))+'.',
        f'The median within-round paired/single ratio was {timing["median_paired_over_single"]:.4f}. The paired path finished sooner in {timing["paired_faster_rounds"]} of 12 rounds. The measurement starts with the digest already computed and includes the complete signature check.', '',
        'Z3 bounded disjoint coefficient pairs needing a refill at 18 per norm-accepted signature. The harness checked all 2,048 combinations of starting offset and quotient pair against the stock decoder.', '',
        'The D4 receipt passed 14 of 14 checks at 1,608 WU for Falcon and a provisional 1,794 WU for FE-1. Pricing remains under R6.5 review pending independent calibration, physical processor panels and Red-Team acceptance.', end])
    if end in text:
        start_index = text.index(MARK+' begin')
        finish = text.index(end, start_index)+len(end)
        updated = text[:start_index]+block+text[finish:]
    else:
        updated = text.rstrip()+'\n\n'+block+'\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as file:
        candidate = Path(file.name)
    try:
        candidate.write_bytes(updated.encode('utf-8'))
        with tempfile.TemporaryDirectory() as td:
            subprocess.run(['typst','compile','--root',str(ROOT),str(candidate),str(Path(td)/'draft.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes()==old, 'archival draft changed during validation')
        shutil.copymode(DRAFT,candidate)
        os.replace(candidate,DRAFT)
    finally:
        candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(sha(PDF.read_bytes())==PUBLIC_HASH, 'public v1.3 checksum')
    proof = prove_bound()
    replay = capture([sys.executable,str(R73)], cwd=ROOT)
    passed = [line for line in replay.splitlines() if line.startswith('PASS:') and 'R73_HINT_CODEC_FROZEN_AT_R72' in line]
    require(len(passed)==1 and all(s in passed[0] for s in ['floor=2387 B','frozen=2393 B','charged_delta=0 WU','13/13']), 'SIT-BIP-0002 R7.3 benchmark replay')
    with tempfile.TemporaryDirectory() as td:
        timing = native(Path(td))
    if args.update_draft:
        update_draft(timing)
    print(json.dumps({'status':'PASS','v13_sha256':PUBLIC_HASH,'original_replay':passed[0],'proof':proof,
                      'boundary_cases':2048,'distinct_signed_digests':64,'timing':timing,'draft_updated':args.update_draft,
                      'scope':'Single-host synthetic digest verification. The reference comparisons include decoder-call instrumentation. The dispatch path uses the backend chosen by this liboqs build. No new pricing result.'}, ensure_ascii=False))


if __name__ == '__main__':
    main()
