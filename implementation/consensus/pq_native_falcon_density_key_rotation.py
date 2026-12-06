"""Measure native verification density for shared and independently funded keys."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import shlex
import shutil
import statistics
import subprocess
import tempfile
from fractions import Fraction

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'pq_native_falcon_density_key_rotation.json'
SUITES = ('Falcon-padded-512', 'MAYO-1', 'MAYO-2', 'ML-DSA-44')
REFERENCE_WU = 1471
N = 256
ROUNDS = 12

NATIVE = r'''
#define _GNU_SOURCE
#include <oqs/oqs.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

enum { N = 256, NS = 4, ROUNDS = 12 };
static const char *names[NS] = {"Falcon-padded-512", "MAYO-1", "MAYO-2", "ML-DSA-44"};
static unsigned char messages[N][32];

typedef struct {
    OQS_SIG *sig;
    unsigned char *keys, *signatures;
    size_t nkeys;
} Corpus;

typedef struct { uint64_t wall, cpu; } Sample;

static void require(int ok, const char *why) {
    if (!ok) { fprintf(stderr, "%s\n", why); exit(1); }
}

static unsigned char *key_at(const Corpus *c, size_t i) {
    return c->keys + (c->nkeys == 1 ? 0 : i) * c->sig->length_public_key;
}

static unsigned char *signature_at(const Corpus *c, size_t i) {
    return c->signatures + i * c->sig->length_signature;
}

static int verifies(const Corpus *c, size_t message, size_t signature, size_t key) {
    return OQS_SIG_verify(c->sig, messages[message], sizeof messages[0],
                          signature_at(c, signature), c->sig->length_signature,
                          key_at(c, key)) == OQS_SUCCESS;
}

static void prepare(Corpus *c, int suite, int independent) {
    c->sig = OQS_SIG_new(names[suite]);
    require(c->sig != NULL, names[suite]);
    c->nkeys = independent ? N : 1;
    c->keys = calloc(c->nkeys, c->sig->length_public_key);
    c->signatures = calloc(N, c->sig->length_signature);
    unsigned char *sk = malloc(c->sig->length_secret_key);
    require(c->keys && c->signatures && sk, "fixture allocation failed");
    for (size_t i = 0; i < N; ++i) {
        if (i == 0 || independent) {
            require(OQS_SIG_keypair(c->sig, key_at(c, i), sk) == OQS_SUCCESS,
                    "key generation failed");
            for (size_t j = 0; j < i; ++j)
                require(memcmp(key_at(c, i), key_at(c, j), c->sig->length_public_key) != 0,
                        "duplicate independent public key");
        }
        size_t used = 0;
        require(OQS_SIG_sign(c->sig, signature_at(c, i), &used, messages[i],
                             sizeof messages[i], sk) == OQS_SUCCESS, "signing failed");
        require(used == c->sig->length_signature, "suite signature width changed");
    }
    OQS_MEM_secure_free(sk, c->sig->length_secret_key);
    for (size_t i = 0; i < N; ++i) {
        require(verifies(c, i, i, i), "honest signature rejected");
        require(!verifies(c, (i + 1) % N, i, i), "different message accepted");
        if (independent)
            require(!verifies(c, i, i, (i + 1) % N), "different key accepted");
    }
    printf("corpus\t%d\t%d\t%zu\t%zu\t%zu\n", suite, independent, c->nkeys,
           c->sig->length_public_key, c->sig->length_signature);
}

static uint64_t tick(clockid_t id) {
    struct timespec t;
    require(clock_gettime(id, &t) == 0, "clock_gettime failed");
    return (uint64_t)t.tv_sec * UINT64_C(1000000000) + (uint64_t)t.tv_nsec;
}

static Sample sweep(const Corpus *c, int round) {
    int good = 0;
    uint64_t w = tick(CLOCK_MONOTONIC_RAW);
    uint64_t t = tick(CLOCK_THREAD_CPUTIME_ID);
    /* The odd stride visits each of the 256 records exactly once. */
    for (unsigned j = 0; j < N; ++j) {
        unsigned i = (17u * (unsigned)round + 73u * j) % N;
        good += verifies(c, i, i, i);
    }
    uint64_t cpu = tick(CLOCK_THREAD_CPUTIME_ID) - t;
    uint64_t wall = tick(CLOCK_MONOTONIC_RAW) - w;
    require(good == N, "timed sweep rejected a signature");
    return (Sample){wall, cpu};
}

int main(void) {
    cpu_set_t affinity;
    require(sched_getaffinity(0, sizeof affinity, &affinity) == 0 && CPU_COUNT(&affinity) == 1,
            "native process requires single-core affinity");
    OQS_init();
    printf("host\t%s\t%d\n", OQS_version(), sched_getcpu());
    for (unsigned i = 0; i < N; ++i) {
        memcpy(messages[i], "Sitoshi native verify cohort", 27);
        messages[i][31] = (unsigned char)i;
    }
    Corpus corpora[NS][2] = {0};
    for (int s = 0; s < NS; ++s)
        for (int k = 0; k < 2; ++k) prepare(&corpora[s][k], s, k);
    for (int r = 0; r < ROUNDS; ++r) {
        for (int offset = 0; offset < NS - 1; ++offset) {
            int s = 1 + (offset + r) % (NS - 1);
            for (int j = 0; j < 2; ++j) {
                int k = j ^ ((r / 2) & 1);
                int candidate_first = (r + s + k) & 1;
                Sample a, f;
                if (candidate_first) {
                    a = sweep(&corpora[s][k], r);
                    f = sweep(&corpora[0][k], r);
                } else {
                    f = sweep(&corpora[0][k], r);
                    a = sweep(&corpora[s][k], r);
                }
                printf("pair\t%d\t%d\t%d\t%d\t%llu\t%llu\t%llu\t%llu\n", r, s, k,
                       candidate_first, (unsigned long long)a.cpu, (unsigned long long)f.cpu,
                       (unsigned long long)a.wall, (unsigned long long)f.wall);
            }
        }
    }
    for (int s = 0; s < NS; ++s) for (int k = 0; k < 2; ++k) {
        free(corpora[s][k].keys);
        free(corpora[s][k].signatures);
        OQS_SIG_free(corpora[s][k].sig);
    }
    OQS_destroy();
    return 0;
}
'''


def check(condition, reason):
    if not condition:
        raise ValueError(reason)


def build(source, binary):
    flags = []
    if shutil.which('pkg-config'):
        for package in ('liboqs', 'oqs'):
            result = subprocess.run(['pkg-config', '--cflags', '--libs', package],
                                    capture_output=True, text=True)
            if result.returncode == 0:
                flags = shlex.split(result.stdout)
                break
    if not flags:
        prefixes = [os.environ.get('OQS_INSTALL_PATH'), '/usr/local',
                    str(Path.home() / '_oqs'), '/workspace/sitoshi/liboqs']
        for prefix in filter(None, prefixes):
            root = Path(prefix)
            if (root / 'include/oqs/oqs.h').is_file():
                flags.append('-I' + str(root / 'include'))
                for path in (root / 'lib', root / 'lib64'):
                    if path.is_dir():
                        flags.extend(['-L' + str(path), '-Wl,-rpath,' + str(path)])
                break
        flags.append('-loqs')
    # Some liboqs installations omit the pthread dependency from their link flags.
    flags.append('-pthread')
    compiler = shlex.split(os.environ.get('CC', 'cc'))
    options = ['-std=c11', '-O2', '-Wall', '-Wextra']
    subprocess.run(compiler + options + [str(source), '-o', str(binary)] + flags, check=True)
    version = subprocess.check_output(compiler + ['--version'], text=True).splitlines()[0]
    return {'compiler': version, 'flags': options + flags}


def parse(output):
    corpora, pairs = [], []
    version, cpu = None, None
    for line in output.splitlines():
        kind, *fields = line.split('\t')
        if kind == 'host':
            check(version is None and len(fields) == 2, 'invalid host record')
            version, cpu = fields[0], int(fields[1])
        elif kind == 'corpus':
            s, k, keys, pk, sig = map(int, fields)
            check(0 <= s < len(SUITES) and k in (0, 1), 'invalid corpus index')
            corpora.append(dict(suite=SUITES[s], keys=keys, independent=k, pk_B=pk, sig_B=sig))
        elif kind == 'pair':
            r, s, k, first, ac, fc, aw, fw = map(int, fields)
            check(0 < s < len(SUITES) and k in (0, 1), 'invalid pair index')
            pairs.append(dict(round=r, suite=SUITES[s], keys=N if k else 1,
                              candidate_first=first, candidate_cpu_ns=ac, falcon_cpu_ns=fc,
                              candidate_wall_ns=aw, falcon_wall_ns=fw))
        else:
            raise ValueError('unknown native record: ' + line)
    check(bool(version) and cpu is not None, 'missing native version or CPU')
    return dict(liboqs=version, cpu=cpu, corpora=corpora, pairs=pairs)


def summarize(data):
    corpora, pairs = data['corpora'], data['pairs']
    check(len(corpora) == 2 * len(SUITES), 'missing or extra corpus')
    for suite in SUITES:
        rows = sorted((c for c in corpora if c['suite'] == suite), key=lambda c: c['keys'])
        check([(c['independent'], c['keys']) for c in rows] == [(0, 1), (1, N)], 'key counts')
        check(rows[0]['pk_B'] == rows[1]['pk_B'] > 0, 'public key width')
        check(rows[0]['sig_B'] == rows[1]['sig_B'] > 0, 'signature width')
    check(len(pairs) == 2 * (len(SUITES) - 1) * ROUNDS, 'unexpected pair count')
    result = {}
    for s, suite in enumerate(SUITES[1:], start=1):
        panels, cpu_ratios = {}, {}
        for count in (1, N):
            rows = sorted((p for p in pairs if p['suite'] == suite and p['keys'] == count),
                          key=lambda p: p['round'])
            check([p['round'] for p in rows] == list(range(ROUNDS)), 'incomplete paired rounds')
            check(all(p['candidate_first'] == ((p['round'] + s + int(count == N)) & 1)
                      for p in rows), 'pair order mismatch')
            panel = {}
            for clock in ('cpu', 'wall'):
                a = [p[f'candidate_{clock}_ns'] for p in rows]
                f = [p[f'falcon_{clock}_ns'] for p in rows]
                check(all(type(x) is int and x > 0 for x in a + f), 'invalid duration')
                ratios = [Fraction(x, y) for x, y in zip(a, f)]
                high = max(ratios)
                floor = -(-(REFERENCE_WU * high.numerator) // high.denominator)
                check((floor - 1) < REFERENCE_WU * high <= floor, 'charge rounding')
                panel[clock] = dict(candidate_median_ns_each=statistics.median(a) / N,
                                    falcon_median_ns_each=statistics.median(f) / N,
                                    median_ratio=float(statistics.median(ratios)),
                                    max_ratio=float(high), max_ratio_round=ratios.index(high),
                                    measured_cpu_floor_WU=floor)
                if clock == 'cpu':
                    cpu_ratios[count] = ratios
            panels[str(count)] = panel
        shifts = [b / a for a, b in zip(cpu_ratios[1], cpu_ratios[N])]
        result[suite] = dict(by_key_count=panels,
                             independent_over_shared_median_paired_cpu_ratio=float(statistics.median(shifts)),
                             independent_density_higher_rounds=sum(x > 1 for x in shifts),
                             independent_minus_shared_cpu_floor_WU=(
                                 panels[str(N)]['cpu']['measured_cpu_floor_WU']
                                 - panels['1']['cpu']['measured_cpu_floor_WU']))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    source_hash = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    if args.replay:
        data = json.loads(DATA.read_text())
        check(data['schema'] == 1 and data['source_sha256'] == source_hash, 'receipt source mismatch')
        check(data['summary'] == summarize(data), 'receipt arithmetic mismatch')
    else:
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        with tempfile.TemporaryDirectory() as tmp:
            source, binary = Path(tmp) / 'panel.c', Path(tmp) / 'panel'
            source.write_text(NATIVE)
            build_info = build(source, binary)
            data = parse(subprocess.check_output([str(binary)], text=True))
        check(data['cpu'] == cpu, 'unexpected native CPU')
        cpu_model = next((line.partition(':')[2].strip() for line in Path('/proc/cpuinfo').read_text().splitlines()
                          if line.startswith('model name')), platform.machine())
        data.update(schema=1, source_sha256=source_hash, build=build_info, host=platform.platform(),
                    cpu_model=cpu_model, messages_per_sweep=N, rounds=ROUNDS,
                    falcon_reference_WU=REFERENCE_WU,
                    scope='One host, resident ordinary liboqs key encodings, fresh signatures per message. Key generation, signing, commitment hashing and transaction parsing are outside the timers. Computed floors describe the sampled rounds. They do not establish consensus charges or a cross-device work bound.')
        data['summary'] = summarize(data)
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as file:
            temp_path = Path(file.name)
            json.dump(data, file, sort_keys=True, indent=2, allow_nan=False)
            file.write('\n')
        try:
            reread = json.loads(temp_path.read_text())
            check(reread == data and summarize(reread) == data['summary'], 'serialized receipt mismatch')
            os.replace(temp_path, DATA)
        finally:
            temp_path.unlink(missing_ok=True)
    compact = {suite: {'shared_WU': row['by_key_count']['1']['cpu']['measured_cpu_floor_WU'],
                       'independent_WU': row['by_key_count'][str(N)]['cpu']['measured_cpu_floor_WU'],
                       'paired_rotation_factor': row['independent_over_shared_median_paired_cpu_ratio'],
                       'higher_rounds': row['independent_density_higher_rounds']}
               for suite, row in data['summary'].items()}
    print(json.dumps(dict(status='PASS', mode='arithmetic_replay' if args.replay else 'live_native',
                          dataset=str(DATA.relative_to(ROOT)), pairs=len(data['pairs']),
                          summary=compact), sort_keys=True, allow_nan=False))


if __name__ == '__main__':
    main()
