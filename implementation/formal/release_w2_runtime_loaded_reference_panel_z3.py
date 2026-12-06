"""Replay W2's PQ-only timing comparison. Pass --archive to update the Typst draft."""
import argparse
import concurrent.futures
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
SIZES = (1024, 2306, 496)
CHARGES = (3256, 1446, 6721)
NAMES = (('ML-DSA-44',), ('Falcon-padded-512',), ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'))
LENGTHS = ((1312, 2420), (897, 666), (32, 7856))
BATCHES = {'ML-DSA': (64, 0, 0), 'Falcon': (0, 64, 0), 'SLH-DSA': (0, 0, 16), 'Mixed': (32, 32, 16)}
BLOCK = 4_000_000

# The shim uses the installed OQS declarations. Its OQS symbols resolve at load time
# against the same library that generates and verifies the fixtures.
NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct {
    OQS_SIG *s;
    unsigned n, domain;
    uint8_t *keys, *messages, *signatures;
} Corpus;

typedef struct { Corpus *c; unsigned start, count; } Slice;

void drop(Corpus *c) {
    if (c) {
        if (c->s) OQS_SIG_free(c->s);
        free(c->keys); free(c->messages); free(c->signatures); free(c);
    }
}

Corpus *make(const char *name, unsigned n, unsigned domain, unsigned pk, unsigned sig) {
    Corpus *c = calloc(1, sizeof(*c));
    if (!c) return NULL;
    c->s = OQS_SIG_new(name);
    if (!c->s || c->s->length_public_key != pk || c->s->length_signature != sig) {
        drop(c); return NULL;
    }
    c->n = n; c->domain = domain;
    c->keys = calloc(n, pk); c->messages = calloc(n, 32); c->signatures = calloc(n, sig);
    if (!c->keys || !c->messages || !c->signatures) { drop(c); return NULL; }
    return c;
}

int fill(Corpus *c, unsigned first, unsigned limit) {
    if (first >= limit || limit > c->n) return 1;
    OQS_SIG *s = OQS_SIG_new(c->s->method_name);
    if (!s) return 2;
    uint8_t *secret = malloc(s->length_secret_key);
    if (!secret) { OQS_SIG_free(s); return 3; }
    int result = 0;
    for (unsigned i = first; i < limit; ++i) {
        uint8_t *m = c->messages + 32*i;
        uint8_t *pk = c->keys + s->length_public_key*i;
        uint8_t *sig = c->signatures + s->length_signature*i;
        memcpy(m, "Sitoshi W2 CPU fixture", 22);
        m[24] = (uint8_t)c->domain;
        for (unsigned j = 0; j < 4; ++j) m[28+j] = (uint8_t)(i >> (8*j));
        size_t written = 0;
        if (OQS_SIG_keypair(s, pk, secret) != OQS_SUCCESS ||
            OQS_SIG_sign(s, sig, &written, m, 32, secret) != OQS_SUCCESS ||
            written != s->length_signature) { result = 4; break; }
    }
    OQS_MEM_cleanse(secret, s->length_secret_key);
    free(secret); OQS_SIG_free(s); return result;
}

int rejects_wrong_message(Corpus *c) {
    uint8_t other[32]; memcpy(other, c->messages, 32); other[0] ^= 1;
    return OQS_SIG_verify(c->s, other, 32, c->signatures, c->s->length_signature, c->keys) != OQS_SUCCESS;
}

int measure(const Slice *parts, unsigned length, int64_t *elapsed) {
    struct timespec before, after;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &before)) return 1;
    for (unsigned j = 0; j < length; ++j) {
        Corpus *c = parts[j].c;
        if (parts[j].start > c->n || parts[j].count > c->n - parts[j].start) return 2;
        unsigned stop = parts[j].start + parts[j].count;
        for (unsigned i = parts[j].start; i < stop; ++i) {
            size_t k = c->s->length_public_key, b = c->s->length_signature;
            if (OQS_SIG_verify(c->s, c->messages + 32*i, 32,
                               c->signatures + b*i, b, c->keys + k*i) != OQS_SUCCESS) return 3;
        }
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &after)) return 4;
    *elapsed = 1000000000LL*(after.tv_sec-before.tv_sec) + after.tv_nsec-before.tv_nsec;
    return *elapsed > 0 ? 0 : 5;
}
'''


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_sources():
    require(digest(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public v0.9 PDF digest mismatch')
    verified = {}
    for name, (source_hash, output_hash) in REPLAYS.items():
        path = FORMAL / name
        require(digest(path.read_bytes()) == source_hash, f'{name} source digest mismatch')
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=35)
        require(digest(run.stdout) == output_hash, f'{name} replay output mismatch')
        verified[name] = {'source_sha256': source_hash, 'stdout_sha256': output_hash}
    return verified


def prove_rounding():
    proofs = {}
    for name, counts in BATCHES.items():
        weight = sum(c*w for c, w in zip(counts, CHARGES))
        t, h = z3.Ints('batch_ns reference_ns')
        denominator = 6*weight
        required = (5*BLOCK*t + denominator - 1) / denominator
        solver = z3.Solver()
        solver.add(t > 0, h > 0, (h >= required) != (5*BLOCK*t <= denominator*h))
        require(solver.check() == z3.unsat, f'{name} reference rounding proof failed')
        proofs[name] = {'charged_wu': weight, 'integer_threshold_disagreement': 'unsat'}
    return proofs


class Slice(ct.Structure):
    _fields_ = [('corpus', ct.c_void_p), ('start', ct.c_uint), ('count', ct.c_uint)]


def load_native(tmp):
    source, binary = tmp / 'panel.c', tmp / 'panel.so'
    source.write_text(NATIVE, encoding='utf-8')
    compiler = ['cc', '-O2', '-std=c11', '-fPIC', '-shared', '-I/usr/local/include', str(source), '-o', str(binary)]
    subprocess.run(compiler, check=True, timeout=15)
    ct.CDLL(ctypes_pthread(), mode=ct.RTLD_GLOBAL)
    oqs = ct.CDLL(ct.util.find_library('oqs') or '/usr/local/lib/liboqs.so', mode=ct.RTLD_GLOBAL)
    oqs.OQS_init.argtypes = []
    oqs.OQS_init.restype = None
    oqs.OQS_init()
    oqs.OQS_version.restype = ct.c_char_p
    lib = ct.CDLL(str(binary))
    lib.make.argtypes = [ct.c_char_p] + [ct.c_uint]*4
    lib.make.restype = ct.c_void_p
    lib.fill.argtypes = [ct.c_void_p, ct.c_uint, ct.c_uint]
    lib.rejects_wrong_message.argtypes = [ct.c_void_p]
    lib.measure.argtypes = [ct.POINTER(Slice), ct.c_uint, ct.POINTER(ct.c_int64)]
    lib.drop.argtypes = [ct.c_void_p]
    lib.drop.restype = None
    return lib, oqs.OQS_version().decode()


def ctypes_pthread():
    return ct.util.find_library('pthread') or 'libpthread.so.0'


def timed(lib, parts):
    slices = (Slice*len(parts))(*parts)
    ns = ct.c_int64()
    rc = lib.measure(slices, len(parts), ct.byref(ns))
    require(rc == 0, f'native verification or clock failed, return code {rc}')
    return ns.value


def benchmark(tmp, proofs):
    lib, version = load_native(tmp)
    cpus = os.sched_getaffinity(0)
    core = min(cpus)
    workers = min(4, len(cpus))
    corpora, schemes = [], []
    try:
        for j, aliases in enumerate(NAMES):
            for name in aliases:
                corpus = lib.make(name.encode(), SIZES[j], j, *LENGTHS[j])
                if corpus:
                    corpora.append(corpus)
                    schemes.append(name)
                    break
            else:
                raise RuntimeError(f'missing scheme or unexpected key/signature length for {aliases}')
        with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
            tasks = [pool.submit(lib.fill, corpus, start, min(start+32, n)) for corpus, n in zip(corpora, SIZES) for start in range(0, n, 32)]
            for task in tasks:
                require(task.result() == 0, 'fixture signing failed')
        os.sched_setaffinity(0, {core})
        require(os.sched_getaffinity(0) == {core}, 'timing thread affinity mismatch')
        for c, n in zip(corpora, SIZES):
            timed(lib, [Slice(c, 0, n)])
            require(lib.rejects_wrong_message(c) == 1, 'wrong-message control accepted')
        def references(order):
            values = [0]*3
            for j in order:
                values[j] = timed(lib, [Slice(corpora[j], 0, SIZES[j])])
            return values
        rows = []
        labels = list(BATCHES)
        for trial in range(8):
            order = [(trial+j) % 3 for j in range(3)]
            pre = references(order)
            samples = {}
            for slot in range(4):
                label = labels[(trial+slot) % 4]
                counts = BATCHES[label]
                parts = [Slice(corpora[j], trial*count, count) for j, count in enumerate(counts) if count]
                ns = timed(lib, parts)
                denom = 6*proofs[label]['charged_wu']
                floor_ns = (5*BLOCK*ns + denom-1)//denom
                require(denom*(floor_ns-1) < 5*BLOCK*ns <= denom*floor_ns, 'threshold boundary mismatch')
                samples[label] = {'batch_ns': ns, 'minimum_reference_ns': floor_ns}
            post = references(reversed(order))
            for item in samples.values():
                item['within_both_observed_reference_maxima'] = item['minimum_reference_ns'] <= min(max(pre), max(post))
            rows.append({'trial': trial, 'pre_ns': pre, 'post_ns': post, 'batches': samples})
        cpu = next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine())
        return {'liboqs': version, 'schemes_in_reference_order': schemes, 'reference_counts': SIZES, 'cpu': cpu, 'timing_core': core, 'fixture_workers': workers, 'rows': rows}
    finally:
        os.sched_setaffinity(0, cpus)
        for c in corpora:
            lib.drop(c)


def archive(panel, proofs, tmp):
    marker = '// W2 runtime-loaded three-reference payment panel'
    original = DRAFT.read_bytes()
    if marker.encode() in original:
        return 'prior measured panel retained'
    rows = panel['rows']
    section = [marker, '== Verification time for four batches of post-quantum checks', '',
               'One pinned RunPod core verified 1,024 ML-DSA-44, 2,306 padded Falcon-512 and 496 SLH-DSA-SHA2-128s signatures before and after each timing round. Every reference entry had its own key and signed 32-byte fixture message. All fixtures were verified once before timing. Each payment batch used entries from those same reference sets.', '',
               'The table gives the minimum full-block reference time needed for the measured batch to fit its modeled share of the W2 allowance. Each trial compares that threshold with the slowest of the three reference blocks at each end of the round.', '',
               '#table(columns: (auto, auto, auto, auto), [Batch], [Charged WU], [Median minimum reference], [Within both observations])']
    cells = []
    for label in BATCHES:
        items = [r['batches'][label] for r in rows]
        ms = statistics.median(x['minimum_reference_ns'] for x in items)/1e6
        count = sum(x['within_both_observed_reference_maxima'] for x in items)
        cells.append(f'[{label}], [{proofs[label]["charged_wu"]:,}], [{ms:.3f} ms], [{count}/8]')
    section[-1] = section[-1][:-1] + ',\n' + ',\n'.join(cells) + ')'
    section.extend(['', 'The single-algorithm batches held 64 ML-DSA, 64 Falcon or 16 SLH-DSA checks. The mixed batch held 32, 32 and 16 respectively. Timings cover native signature verification on this host. Bitcoin transaction parsing, signature hashing, stock script checks and consumer-host qualification remain outside this measurement. W2-F1 remains open at the time of this entry.', ''])
    candidate = original + ('\n\n'+'\n'.join(section)).encode()
    # Keep the candidate beside the draft so its relative includes resolve normally.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='w2-panel-', suffix='.typ', delete=False) as f:
        path = Path(f.name)
    try:
        path.write_bytes(candidate)
        os.chmod(path, DRAFT.stat().st_mode & 0o777)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(tmp/'preview.pdf')], cwd=ROOT, check=True, timeout=45)
        require((tmp/'preview.pdf').read_bytes().startswith(b'%PDF-'), 'missing Typst preview')
        require(digest(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public PDF changed during verification')
        require(DRAFT.read_bytes() == original, 'archival draft changed during verification')
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return 'measured panel added to archival draft'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    replays = check_sources()
    proofs = prove_rounding()
    with tempfile.TemporaryDirectory(prefix='sitoshi-w2-panel-') as tmp_name:
        tmp = Path(tmp_name)
        panel = benchmark(tmp, proofs)
        state = archive(panel, proofs, tmp) if args.archive else 'read-only replay'
    print(json.dumps({'status': 'PASS', 'gate': 'measurement integrity', 'vote': 'WORKING', 'public_v09_sha256': PUBLIC_HASH, 'replays': replays, 'z3_version': z3.get_version_string(), 'proofs': proofs, 'panel': panel, 'draft': state, 'scope': 'Direct native PQ verification of warm reference fixtures on one core. Timing comparisons are observations. W2-F1 and consumer qualification remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
