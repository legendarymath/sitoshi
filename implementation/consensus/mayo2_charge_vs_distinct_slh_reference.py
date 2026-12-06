"""Compare two empirical MAYO-2 charges against a distinct-signature SLH workload.

Run from the repository root. The default action measures and publishes the JSON
receipt. --replay verifies the saved public fixtures and recomputes the receipt.
The MAYO panels fill a check-charge budget. Neither is a serialized Bitcoin block.
"""

import argparse
import base64
import ctypes as ct
import hashlib
import itertools
import json
import multiprocessing
import os
import platform
import random
import shlex
import statistics
import subprocess
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from contextlib import ExitStack, contextmanager
from pathlib import Path


DATA = Path(__file__).resolve().parents[2] / 'benchmarks/mayo2_charge_vs_distinct_slh_reference.json'
BUDGET = 4_000_000
KEYS = 32
REF = 'slh_496'
CHARGES = {'mayo_falcon_anchor': 765, 'mayo_mldsa_anchor': 3981}
COUNTS = {REF: 496, **{name: BUDGET // charge for name, charge in CHARGES.items()}}
TOTALS = {'slh': COUNTS[REF], 'mayo': max(COUNTS[name] for name in CHARGES)}
DOMAIN = b'Sitoshi/MAYO2-SLH/check-budget/v1\x00'
ORDER_SEED = 1931

# The two declarations use the liboqs C verification ABI. Link the shim to the
# actual shared object loaded by the Python binding that generated the fixtures.
NATIVE = r'''
#include <stddef.h>
#include <stdint.h>
typedef struct OQS_SIG OQS_SIG;
extern int OQS_SIG_verify(const OQS_SIG *, const uint8_t *, size_t,
                          const uint8_t *, size_t, const uint8_t *);
size_t check_batch(const OQS_SIG *scheme, const uint8_t *keys, size_t pk_bytes,
                   size_t key_count, const uint8_t *messages,
                   const uint8_t *sigs, size_t sig_bytes, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        const uint8_t *pk = keys + (i % key_count) * pk_bytes;
        if (OQS_SIG_verify(scheme, messages + 32*i, 32,
                           sigs + sig_bytes*i, sig_bytes, pk) != 0) return i;
    }
    return count;
}
'''


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def digest(i):
    return hashlib.sha256(DOMAIN + i.to_bytes(4, 'little')).digest()


def names():
    import oqs
    accepted = {'mayo': {'MAYO2'}, 'slh': {'SLHDSASHA2128S', 'SLHDSAPURESHA2128S', 'SLHDSASHA2128SPURE'}}
    result = {}
    for label, aliases in accepted.items():
        matches = [s for s in oqs.get_enabled_sig_mechanisms()
                   if ''.join(c for c in s.upper() if c.isalnum()) in aliases]
        require(len(matches) == 1, f'Expected one enabled {label} implementation, found {matches}')
        result[label] = matches[0]
    return result


def sign_column(task):
    import oqs
    label, scheme, column = task
    with oqs.Signature(scheme) as signer:
        pk = bytes(signer.generate_keypair())
        width = int(signer.details['length_signature'])
        out = bytearray()
        for i in range(column, TOTALS[label], KEYS):
            sig = signer.sign(digest(i))
            require(len(sig) == width, f'Variable signature length in {scheme}')
            out.extend(sig)
    return label, column, pk, bytes(out), width


def fixture_hash(keys, messages, signatures):
    h = hashlib.sha256()
    for field in (keys, messages, signatures):
        h.update(len(field).to_bytes(8, 'little'))
        h.update(field)
    return h.hexdigest()


def generate(schemes, cpus):
    tasks = [(label, scheme, k) for label, scheme in schemes.items() for k in range(KEYS)]
    columns = {label: {} for label in schemes}
    with ProcessPoolExecutor(max_workers=min(8, len(cpus)), mp_context=multiprocessing.get_context('spawn')) as pool:
        for label, k, pk, signatures, width in pool.map(sign_column, tasks):
            columns[label][k] = (pk, signatures, width)
    fixtures = {}
    for label, cols in columns.items():
        n = TOTALS[label]
        width = cols[0][2]
        keys = b''.join(cols[k][0] for k in range(KEYS))
        signatures = []
        for i in range(n):
            _, column, w = cols[i % KEYS]
            require(w == width, 'Inconsistent signature width')
            pos = (i // KEYS) * width
            signatures.append(column[pos:pos + width])
        packed = b''.join(signatures)
        messages = b''.join(map(digest, range(n)))
        fixtures[label] = {'scheme': schemes[label], 'count': n, 'pk_bytes': len(cols[0][0]),
                           'sig_bytes': width, 'keys_b64': base64.b64encode(keys).decode('ascii'),
                           'signatures_b64': base64.b64encode(packed).decode('ascii'),
                           'sha256': fixture_hash(keys, messages, packed)}
    return fixtures


def library_path():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6:
            p = Path(fields[5])
            if p.name == 'liboqs.so' or p.name.startswith('liboqs.so.'):
                paths.add(p.resolve(strict=True))
    require(len(paths) == 1, f'Expected one loaded liboqs, found {paths}')
    return paths.pop()


@contextmanager
def verifier(fixtures, schemes, library):
    import oqs
    so = ct.CDLL(str(library))
    so.OQS_SIG_new.argtypes = [ct.c_char_p]
    so.OQS_SIG_new.restype = ct.c_void_p
    so.OQS_SIG_free.argtypes = [ct.c_void_p]
    so.OQS_SIG_free.restype = None
    with tempfile.TemporaryDirectory() as d, ExitStack() as owned:
        src, binary = Path(d) / 'batch.c', Path(d) / 'batch.so'
        src.write_text(NATIVE, encoding='ascii')
        subprocess.run([*shlex.split(os.environ.get('CC') or 'cc'), '-std=c99', '-O2', '-fPIC', '-shared',
                        str(src), str(library), '-o', str(binary)], check=True)
        batch = ct.CDLL(str(binary)).check_batch
        batch.argtypes = [ct.c_void_p, ct.c_char_p, ct.c_size_t, ct.c_size_t, ct.c_char_p,
                          ct.c_char_p, ct.c_size_t, ct.c_size_t]
        batch.restype = ct.c_size_t
        args = {}
        for label, n in TOTALS.items():
            f = fixtures[label]
            require(f['scheme'] == schemes[label] and f['count'] == n, 'Unexpected corpus')
            with oqs.Signature(f['scheme']) as oracle:
                p, w = int(oracle.details['length_public_key']), int(oracle.details['length_signature'])
                require((p, w) == (f['pk_bytes'], f['sig_bytes']), 'Wrong stock dimensions')
                if label == 'slh':
                    require((p, w) == (32, 7856), 'Wrong SLH parameter set')
                keys = base64.b64decode(f['keys_b64'], validate=True)
                sigs = base64.b64decode(f['signatures_b64'], validate=True)
                messages = b''.join(map(digest, range(n)))
                require(len(keys) == KEYS*p and len(sigs) == n*w, 'Truncated or extended corpus')
                require(len({keys[i:i+p] for i in range(0, len(keys), p)}) == KEYS, 'Repeated public key')
                require(len({sigs[i:i+w] for i in range(0, len(sigs), w)}) == n, 'Repeated signature')
                require(fixture_hash(keys, messages, sigs) == f['sha256'], 'Fixture hash mismatch')
                require(oracle.verify(digest(n-1), sigs[-w:], keys[((n-1)%KEYS)*p:((n-1)%KEYS+1)*p]), 'Binding oracle rejected last fixture')
            handle = so.OQS_SIG_new(f['scheme'].encode('ascii'))
            require(handle, 'OQS_SIG_new failed')
            owned.callback(so.OQS_SIG_free, handle)
            args[label] = (handle, keys, p, KEYS, messages, sigs, w)
            require(batch(*args[label], n) == n, f'{label} corpus verification failed')
            require(batch(handle, keys, p, KEYS, digest(1), sigs, w, 1) == 0, 'Wrong digest accepted')
            require(batch(handle, keys[p:], p, 1, digest(0), sigs, w, 1) == 0, 'Wrong funding key accepted')
        yield batch, args


def schedule():
    perms = list(itertools.permutations(COUNTS))
    rng = random.Random(ORDER_SEED)
    result = []
    for _ in range(2):
        rng.shuffle(perms)
        result.extend([list(p) for p in perms])
    return result


def measure(batch, args):
    calls = {name: (*args['slh' if name == REF else 'mayo'], count) for name, count in COUNTS.items()}
    rounds = []
    for order in schedule():
        row = {}
        for name in order:
            call = calls[name]
            start = time.thread_time_ns()
            checked = batch(*call)
            elapsed = time.thread_time_ns() - start
            require(checked == COUNTS[name], f'{name} stopped at input {checked}')
            row[name] = elapsed
        rounds.append({'order': order, 'thread_cpu_ns': row})
    return rounds


def summarize(rounds):
    require([r['order'] for r in rounds] == schedule(), 'Timing order mismatch')
    times = [r['thread_cpu_ns'] for r in rounds]
    for t in times:
        require(set(t) == set(COUNTS) and all(type(v) is int and v > 0 for v in t.values()), 'Invalid timings')
    report = {}
    for name, charge in CHARGES.items():
        n = COUNTS[name]
        require(charge*n <= BUDGET < charge*(n+1), 'Budget boundary failed')
        ratios = [t[name]/t[REF] for t in times]
        report[name] = {'charge_wu': charge, 'checks': n, 'remaining_wu': BUDGET-charge*n,
                        'median_batch_cpu_ns': statistics.median(t[name] for t in times),
                        'median_paired_ratio_to_slh': statistics.median(ratios),
                        'observed_ratio_range': [min(ratios), max(ratios)],
                        'rounds_at_or_below_1p2_reference': sum(5*t[name] <= 6*t[REF] for t in times)}
    return {'slh_checks': COUNTS[REF], 'median_slh_cpu_ns': statistics.median(t[REF] for t in times), 'candidates': report}


def publish(receipt):
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
        tmp = Path(out.name)
    try:
        with tmp.open('w', encoding='utf-8') as out:
            json.dump(receipt, out, separators=(',', ':'), allow_nan=False)
            out.write('\n')
        saved = json.loads(tmp.read_text(encoding='utf-8'))
        require(saved == receipt and summarize(saved['rounds']) == saved['summary'], 'Serialization failed')
        os.replace(tmp, DATA)
    finally:
        tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    replay = parser.parse_args().replay
    schemes = names()
    library = library_path()
    cpus = sorted(os.sched_getaffinity(0))
    if replay:
        doc = json.loads(DATA.read_text(encoding='utf-8'))
        require(doc['schema'] == 1 and doc['budget_wu'] == BUDGET and doc['charges_wu'] == CHARGES
                and doc['funding_keys_per_scheme'] == KEYS, 'Receipt parameters changed')
        fixtures = doc['fixtures']
    else:
        fixtures = generate(schemes, cpus)
    core = cpus[os.getpid() % len(cpus)]
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'Pinning failed')
    with verifier(fixtures, schemes, library) as (batch, args):
        if replay:
            result = summarize(doc['rounds'])
            require(result == doc['summary'], 'Saved summary differs from raw rounds')
        else:
            rounds = measure(batch, args)
            result = summarize(rounds)
            model = next((s.split(':', 1)[1].strip() for s in Path('/proc/cpuinfo').read_text().splitlines()
                          if s.startswith('model name') and ':' in s), platform.machine())
            publish({'schema': 1, 'budget_wu': BUDGET, 'charges_wu': CHARGES, 'funding_keys_per_scheme': KEYS,
                     'host': {'cpu_model': model, 'core': core, 'machine': platform.machine(),
                              'kernel': platform.release(), 'library': str(library),
                              'liboqs_sha256': hashlib.sha256(library.read_bytes()).hexdigest()},
                     'clock': 'thread_time_ns around one native batch call; fixture generation and handle creation excluded',
                     'scope': 'Valid stock signatures on synthetic payment digests. MAYO panels omit wire and disclosure costs. The 496-check SLH corpus is a same-host reference workload. A W3 admission verdict requires its full reference panel.',
                     'fixtures': fixtures, 'rounds': rounds, 'summary': result})
    print(json.dumps({'status': 'PASS', 'action': 'replay' if replay else 'measure', 'dataset': DATA.name,
                      'dataset_sha256': hashlib.sha256(DATA.read_bytes()).hexdigest(), 'summary': result}, sort_keys=True))


if __name__ == '__main__':
    main()
