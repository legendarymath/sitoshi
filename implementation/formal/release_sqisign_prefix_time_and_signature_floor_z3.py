"""Reproduce T2317's composition boundary and measure the SQIsign part separately."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shlex
import shutil
import statistics
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
E4 = ('MAYO-1', 'MAYO-2', 'MAYO-3', 'OV-Ip', 'OV-Ip-pkc', 'OV-Ip-pkc-skc', 'OV-Is', 'OV-Is-pkc', 'OV-Is-pkc-skc', 'QRUOV-1q127L3-aes')
SQ = 'SQIsign-p324-3'
FALCON = 'Falcon-padded-512'
COUNT = 256
WEIGHT_LIMIT = 3987924
BYTE_LIMIT = 50000
START = '// BEGIN release-sqisign-prefix-time'
END = '// END release-sqisign-prefix-time'

NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <oqs/oqs.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

static void require(int ok, const char *why) {
    if (!ok) { fprintf(stderr, "%s\n", why); exit(2); }
}
static uint64_t now_ns(void) {
    struct timespec ts;
    require(clock_gettime(CLOCK_THREAD_CPUTIME_ID, &ts) == 0, "CPU clock");
    return (uint64_t)ts.tv_sec * 1000000000ULL + ts.tv_nsec;
}
typedef struct {
    OQS_SIG *scheme;
    size_t count;
    uint8_t *pk, *sig, *msg;
    size_t *order;
} panel;
static panel make_panel(const char *name, size_t n) {
    panel p = {0};
    p.scheme = OQS_SIG_new(name);
    require(p.scheme != NULL, name);
    p.count = n;
    const size_t k = p.scheme->length_public_key, s = p.scheme->length_signature;
    p.pk = calloc(n, k); p.sig = calloc(n, s); p.msg = calloc(n, 32);
    p.order = calloc(n, sizeof(*p.order));
    uint8_t *sk = malloc(p.scheme->length_secret_key);
    require(p.pk && p.sig && p.msg && p.order && sk, "allocating fixtures");
    for (size_t i = 0; i < n; ++i) {
        uint8_t *msg = p.msg + 32*i;
        memcpy(msg, "Sitoshi prefix timing", 21);
        msg[27] = (uint8_t)(n == 90);
        msg[30] = (uint8_t)(i >> 8); msg[31] = (uint8_t)i;
        size_t used = 0;
        require(OQS_SIG_keypair(p.scheme, p.pk + i*k, sk) == OQS_SUCCESS, "keygen");
        require(OQS_SIG_sign(p.scheme, p.sig + i*s, &used, msg, 32, sk) == OQS_SUCCESS && used == s, "fixed-width signing");
        for (size_t j = 0; j < i; ++j)
            require(memcmp(p.pk + j*k, p.pk + i*k, k) != 0, "repeated public key");
        p.order[i] = i;
    }
    OQS_MEM_secure_free(sk, p.scheme->length_secret_key);
    return p;
}
static void shuffle(panel *p, uint32_t seed) {
    for (size_t i = p->count - 1; i > 0; --i) {
        seed = 1664525U * seed + 1013904223U;
        size_t j = seed % (i + 1), t = p->order[j];
        p->order[j] = p->order[i]; p->order[i] = t;
    }
}
static uint64_t measure(panel *p, uint64_t *prefix) {
    const size_t k = p->scheme->length_public_key, s = p->scheme->length_signature;
    uint64_t begin = now_ns();
    for (size_t i = 0; i < p->count; ++i) {
        size_t j = p->order[i];
        require(OQS_SIG_verify(p->scheme, p->msg + 32*j, 32, p->sig + s*j, s, p->pk + k*j) == OQS_SUCCESS, "verify");
        if (prefix) prefix[i] = now_ns() - begin;
    }
    return now_ns() - begin;
}
static void drop(panel *p) {
    free(p->pk); free(p->sig); free(p->msg); free(p->order); OQS_SIG_free(p->scheme);
}
int main(int argc, char **argv) {
    printf("version %s\n", OQS_version());
    for (int i = 1; i < argc; ++i) {
        OQS_SIG *s = OQS_SIG_new(argv[i]); require(s != NULL, argv[i]);
        printf("profile %s %zu %zu\n", argv[i], s->length_public_key, s->length_signature);
        OQS_SIG_free(s);
    }
    panel sq = make_panel("SQIsign-p324-3", 90), fal = make_panel("Falcon-padded-512", 2719);
    measure(&sq, NULL); measure(&fal, NULL);
    for (unsigned r = 0; r < 7; ++r) {
        uint64_t prefix[90], f, clean;
        shuffle(&sq, 8101U+r); shuffle(&fal, 31337U+r);
        if (r % 2 == 0) f = measure(&fal, NULL);
        /* The separate whole-panel measurement has no per-signature clock reads. */
        if (r % 2 == 0) clean = measure(&sq, NULL);
        measure(&sq, prefix);
        if (r % 2 != 0) { clean = measure(&sq, NULL); f = measure(&fal, NULL); }
        printf("round %u %llu %llu", r, (unsigned long long)f, (unsigned long long)clean);
        for (size_t j = 0; j < 90; ++j) printf(" %llu", (unsigned long long)prefix[j]);
        putchar('\n');
    }
    drop(&sq); drop(&fal); return 0;
}
'''


def native_run(tmp):
    source, binary = tmp / 'prefix.c', tmp / 'prefix'
    source.write_text(NATIVE, encoding='utf-8')
    flags = ['-loqs']
    if shutil.which('pkg-config'):
        pkg = subprocess.run(['pkg-config', '--cflags', '--libs', 'liboqs'], capture_output=True, text=True)
        if pkg.returncode == 0:
            flags = shlex.split(pkg.stdout)
    subprocess.run(['cc', '-O2', '-std=c11', str(source), '-o', str(binary), *flags, '-pthread'], check=True)
    cpu = min(os.sched_getaffinity(0))
    def pin():
        os.sched_setaffinity(0, {cpu})
    cmd = [str(binary), *E4, SQ, FALCON]
    output = subprocess.run(cmd, preexec_fn=pin, check=True, stdout=subprocess.PIPE, text=True).stdout
    sizes, rounds, version = {}, [], None
    for line in output.splitlines():
        kind, *fields = line.split()
        if kind == 'profile':
            name, pk, sig = fields
            sizes[name] = (int(pk), int(sig))
        elif kind == 'version':
            version = ' '.join(fields)
        elif kind == 'round':
            index, falcon, clean, *prefix = map(int, fields)
            assert index == len(rounds) and len(prefix) == 90 and falcon > 0 and clean > 0
            assert prefix[0] > 0 and all(a < b for a, b in zip(prefix, prefix[1:]))
            fits = sum(5*t <= 6*falcon for t in prefix)
            rounds.append(dict(falcon_ns=falcon, sq90_uninstrumented_ns=clean, sq_prefix_ns=prefix, prefix_fit=fits))
    assert len(rounds) == 7 and set(sizes) == set(cmd[1:]) and version
    return cpu, version, sizes, rounds


def compact(n):
    if n < 253:
        return 1
    if n <= 65535:
        return 3
    if n <= 4294967295:
        return 5
    return 9


def prove(sizes, observed_limit):
    names = (*E4, SQ)
    counts = {name: z3.Int('count_' + str(i)) for i, name in enumerate(names)}
    unit_w, unit_b = {}, {}
    for name in names:
        pk, sig = sizes[name]
        unit_b[name] = sig + compact(sig)
        unit_w[name] = 335 + pk + compact(pk) + unit_b[name]
    assert [unit_w[name] for name in ('MAYO-2', 'QRUOV-1q127L3-aes', SQ)] == [3506, 24795, 620]
    weight = z3.Sum([counts[n]*unit_w[n] for n in names])
    framed = compact(COUNT) + z3.Sum([counts[n]*unit_b[n] for n in names])
    solver = z3.SolverFor('QF_LIA')
    solver.add(*[v >= 0 for v in counts.values()], z3.Sum(list(counts.values())) == COUNT, weight <= WEIGHT_LIMIT)

    def query(*extra):
        solver.push()
        try:
            solver.add(*extra)
            decision = solver.check()
            if decision == z3.unsat:
                return None
            if decision != z3.sat:
                raise RuntimeError(solver.reason_unknown())
            model = solver.model()
            mix = {n: model.eval(v).as_long() for n, v in counts.items()}
            assert min(mix.values()) >= 0 and sum(mix.values()) == COUNT
            w = sum(mix[n]*unit_w[n] for n in names)
            b = compact(COUNT) + sum(mix[n]*unit_b[n] for n in names)
            assert w <= WEIGHT_LIMIT and w == model.eval(weight).as_long() and b == model.eval(framed).as_long()
            return dict(mix={n: k for n, k in mix.items() if k}, framed_B=b, modeled_WU=w)
        finally:
            solver.pop()

    at90 = query(framed <= BYTE_LIMIT, counts[SQ] == 90)
    assert at90 is not None and query(framed <= BYTE_LIMIT, counts[SQ] <= 89) is None
    result = dict(minimum_sqisign_at_50000=90, sat_witness=at90, at_most_89='unsat')
    if observed_limit is None:
        return result
    cap = counts[SQ] <= observed_limit
    witness = query(cap)
    assert witness is not None
    lo, hi = compact(COUNT) + COUNT*min(unit_b.values()), witness['framed_B']
    while lo < hi:
        mid = (lo + hi)//2
        feasible = query(cap, framed <= mid)
        if feasible is None:
            lo = mid + 1
        else:
            hi = feasible['framed_B']
    best = query(cap, framed == lo)
    assert best is not None and query(cap, framed < lo) is None and lo > BYTE_LIMIT
    result.update(prefix_count_limit=observed_limit, byte_optimum=best, strictly_smaller='unsat')
    return result


def update_draft(body, tmp):
    original = DRAFT.read_bytes()
    old = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in old else '\n'
    section = (START + '\n' + body.strip() + '\n' + END).replace('\n', newline)
    if START in old or END in old:
        assert old.count(START) == old.count(END) == 1 and old.index(START) < old.index(END)
        candidate = old[:old.index(START)] + section + old[old.index(END)+len(END):]
    else:
        candidate = old + newline*2 + section + newline
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        staged = Path(f.name)
        f.write(candidate.encode('utf-8'))
    try:
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(tmp/'preview.pdf')], check=True, cwd=ROOT)
        assert (tmp/'preview.pdf').read_bytes().startswith(b'%PDF-')
        assert DRAFT.read_bytes() == original, 'draft changed during preview'
        if candidate != old:
            os.chmod(staged, DRAFT.stat().st_mode)
            os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    assert hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_HASH
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        cpu, version, sizes, rounds = native_run(tmp)
        ratios = [r['sq90_uninstrumented_ns']/r['falcon_ns'] for r in rounds]
        fits = [r['prefix_fit'] for r in rounds]
        clean_crossings = sum(5*r['sq90_uninstrumented_ns'] > 6*r['falcon_ns'] for r in rounds)
        limit = max(fits) if max(fits) < 90 and clean_crossings == 7 else None
        proof = prove(sizes, limit)
        paragraph = 'The two timing controls did not establish a common count ceiling across all seven rounds.'
        if limit is not None:
            best = proof['byte_optimum']
            paragraph = (f'The largest measured prefix within 1.2 times its paired Falcon time contained {limit} SQIsign checks. '
                         f'With at most {limit} SQIsign payments, the exact minimum was {best["framed_B"]:,} framed signature bytes. '
                         f'Z3 returned a composition at that size and excluded every smaller vector. This calculation gives the other signatures zero verification time.')
        body = f'''== Verification time in a 256-payment signature vector

Turn 2317 signed 256 independently keyed payments using the ten E4 candidate profiles and SQIsign as its search space. Its selected mix occupied 49,990 framed signature bytes and 3,968,228 modeled payment WU. Signature verification took 3.477 times the paired Falcon baseline on the tested host.

An independent integer model used the live public-key and signature widths, a CompactSize prefix for each signature, a vector count, and the Turn 2317 first-disclosure template. At the 50,000-byte and 3,987,924-WU limits, Z3 found a composition with 90 SQIsign payments and excluded all compositions with at most 89.

Seven one-core rounds measured 90 independently keyed SQIsign verifications and 2,719 independently keyed Falcon verifications. With a single timer around each panel, the median paired ratio was {statistics.median(ratios):.3f}. The SQIsign panel exceeded 1.2 times Falcon time in {clean_crossings} of seven rounds. A separate pass timed each successive prefix, including its clock reads. {paragraph}

The byte minimum uses the named profiles and the stated payment template. The timing applies to these keys, messages, orders and host. Full-block parsing, key hashing, and relay traffic require separate measurements.

Turn 2315 passed all 24 E6 checks. Turn 2316 closed the E4 pricing finding for ten candidates at a deterministic first-disclosure price equal to the greater of the framed key-plus-signature size and the frozen reference charge. Its one-host test recorded zero cap breaks. QRUOV pricing covers q127-AES only. Candidate activation and public release require separate council decisions.'''
        if args.update_draft:
            update_draft(body, tmp)
        print(json.dumps(dict(status='PASS', public_v13_sha256=PUBLIC_HASH, cpu=cpu, liboqs=version, z3=z3.get_version_string(), sizes=sizes, rounds=rounds, clean_crossings=clean_crossings, median_clean_ratio=statistics.median(ratios), proof=proof, draft_preview_and_update=args.update_draft, scope='Exact integer result conditional on profile list, serialization template and count cap. Prefix cutoff is empirical. Synthetic signed messages on one host.'), sort_keys=True))


if __name__ == '__main__':
    main()
