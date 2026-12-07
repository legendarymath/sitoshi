"""Native signature-verification benchmark for SIT-BIP-0103 sweep alternatives."""
import argparse
import ctypes as ct
import ctypes.util
from contextlib import ExitStack
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import statistics
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'shared_pq_sweep_libsecp_receipt.json'
SIZES = tuple(2 ** i for i in range(11))
MODES = ('shared_sqisign', 'per_input_falcon', 'shared_falcon', 'shared_mldsa')
V, I, Z = ct.c_void_p, ct.c_int, ct.c_size_t
NATIVE = r'''
#define _POSIX_C_SOURCE 200809L
#include <stddef.h>
#include <stdint.h>
#include <time.h>

typedef struct secp256k1_context_struct Secp;
typedef struct { unsigned char data[64]; } XOnly;
typedef struct OQS_SIG OqsSig;
typedef unsigned char Byte;
typedef int (*Parse)(const Secp *, XOnly *, const Byte *);
typedef int (*Schnorr)(const Secp *, const Byte *, const Byte *, size_t, const XOnly *);
typedef int (*PqVerify)(const OqsSig *, const Byte *, size_t, const Byte *, size_t, const Byte *);

/* All pointer spans and fixed-width strides are checked by the Python caller. */
int measure(Parse parse, Schnorr schnorr, PqVerify pq, const Secp *ctx,
            const OqsSig *alg, size_t n, int individual, const Byte *keys,
            const Byte *sigs, const Byte *messages, const Byte *common,
            const Byte *pqkeys, size_t keylen, const Byte *pqsigs, size_t siglen,
            uint64_t *elapsed) {
    struct timespec start, end;
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &start)) return -1;
    for (size_t i = 0; i < n; ++i) {
        XOnly pk;
        if (parse(ctx, &pk, keys + 32*i) != 1) return 1;
        if (schnorr(ctx, sigs + 64*i, messages + 32*i, 32, &pk) != 1) return 2;
    }
    size_t checks = individual ? n : 1;
    for (size_t i = 0; i < checks; ++i) {
        const Byte *msg = individual ? messages + 32*i : common;
        if (pq(alg, msg, 32, pqsigs + siglen*i, siglen, pqkeys + keylen*i) != 0) return 3;
    }
    if (clock_gettime(CLOCK_THREAD_CPUTIME_ID, &end)) return -1;
    *elapsed = (uint64_t)((int64_t)(end.tv_sec - start.tv_sec)*1000000000LL + end.tv_nsec - start.tv_nsec);
    return 0;
}
'''


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def bind(lib, name, result, *arguments):
    fn = getattr(lib, name)
    fn.restype = result
    fn.argtypes = list(arguments)
    return fn


def mapped_libraries():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and fields[5].startswith('/'):
            paths.add(Path(fields[5]))
    return sorted(paths)


def resolve_loaded(lib, symbol):
    address = ct.cast(getattr(lib, symbol), V).value
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        low, high = (int(x, 16) for x in fields[0].split('-'))
        if low <= address < high and len(fields) == 6:
            return Path(fields[5]).resolve(strict=True)
    raise RuntimeError('Cannot identify the mapped library for ' + symbol)


def find_secp(tmp, cc):
    symbols = ('secp256k1_context_create', 'secp256k1_keypair_create', 'secp256k1_keypair_xonly_pub', 'secp256k1_xonly_pubkey_serialize', 'secp256k1_xonly_pubkey_parse', 'secp256k1_schnorrsig_verify')

    def open_library(path):
        lib = ct.CDLL(str(path))
        for symbol in symbols:
            getattr(lib, symbol)
        sign = next((name for name in ('secp256k1_schnorrsig_sign32', 'secp256k1_schnorrsig_sign') if hasattr(lib, name)), None)
        require(sign, 'Missing BIP340 signing module')
        return lib, sign

    candidates = [os.environ.get('SITOSHI_LIBSECP256K1'), ctypes.util.find_library('secp256k1'), 'libsecp256k1.so']
    for directory in (Path('/usr/local/lib'), Path('/usr/lib') / platform.machine().__add__('-linux-gnu'), ROOT / 'build' / 'lib'):
        candidates.extend(sorted(directory.glob('libsecp256k1.so*')))
    for name in dict.fromkeys(str(p) for p in candidates if p):
        try:
            lib, sign = open_library(name)
            return lib, sign, 'installed library'
        except (OSError, AttributeError, RuntimeError):
            continue

    # Use a private build. No package installation or edits to the Bitcoin checkout.
    roots = [Path(os.environ['SITOSHI_SECP_SOURCE'])] if os.environ.get('SITOSHI_SECP_SOURCE') else []
    for base in (ROOT.parent, ROOT.parent / 'tools', ROOT, Path('/workspace'), Path('/opt')):
        roots.extend(sorted(base.glob('bitcoin*/src/secp256k1')))
        roots.extend(sorted(base.glob('secp256k1*')))
    source = next((p for p in roots if all((p / 'src' / f).is_file() for f in ('secp256k1.c', 'precomputed_ecmult.c', 'precomputed_ecmult_gen.c'))), None)
    if source is None:
        source = tmp / 'secp-source'
        subprocess.run(['git', 'clone', '--quiet', '--depth', '1', '--branch', 'v0.6.0', 'https://github.com/bitcoin-core/secp256k1.git', str(source)], check=True, timeout=70, env={**os.environ, 'GIT_TERMINAL_PROMPT': '0'})
    output = tmp / 'libbenchsecp.so'
    sources = [str(source / 'src' / name) for name in ('secp256k1.c', 'precomputed_ecmult.c', 'precomputed_ecmult_gen.c')]
    subprocess.run([cc, '-std=c99', '-O2', '-fPIC', '-shared', '-DENABLE_MODULE_EXTRAKEYS=1', '-DENABLE_MODULE_SCHNORRSIG=1', '-I' + str(source / 'include'), '-I' + str(source / 'src'), *sources, '-o', str(output)], check=True)
    lib, sign = open_library(output)
    return lib, sign, 'private source build, entry translation unit SHA256 ' + sha(Path(sources[0]).read_bytes()).hex()


class BitcoinKeys:
    def __init__(self, stack, lib, sign_name):
        self.ctx = bind(lib, 'secp256k1_context_create', V, ct.c_uint)(769)
        require(self.ctx, 'secp context creation failed')
        stack.callback(bind(lib, 'secp256k1_context_destroy', None, V), self.ctx)
        self.create = bind(lib, 'secp256k1_keypair_create', I, V, V, V)
        self.xonly = bind(lib, 'secp256k1_keypair_xonly_pub', I, V, V, V, V)
        self.serialize = bind(lib, 'secp256k1_xonly_pubkey_serialize', I, V, V, V)
        self.sign32 = bind(lib, sign_name, I, V, V, V, V, V)
        self.parse = bind(lib, 'secp256k1_xonly_pubkey_parse', I, V, V, V)
        self.verify = bind(lib, 'secp256k1_schnorrsig_verify', I, V, V, V, Z, V)

    def deposit(self, number):
        pair, xonly, pub = (ct.create_string_buffer(size) for size in (96, 64, 32))
        # Public test scalars only. Scalar 3 anchors serialization to BIP340 vector 0.
        require(self.create(self.ctx, pair, (number + 3).to_bytes(32, 'big')) == 1, 'keypair')
        require(self.xonly(self.ctx, xonly, None, pair) == 1, 'xonly')
        require(self.serialize(self.ctx, pub, xonly) == 1, 'serialize')
        return pair, pub.raw

    def sign(self, pair, msg):
        out = ct.create_string_buffer(64)
        require(self.sign32(self.ctx, out, msg, pair, bytes(32)) == 1, 'BIP340 sign failed')
        return out.raw


def pq_key(stack, oqs, name):
    signer = stack.enter_context(oqs.Signature(name))
    return signer, signer.generate_keypair()


def execution_order(r):
    # Every consecutive pair reverses the full order, including every pairwise comparison.
    offset = (r // 2) % len(MODES)
    order = MODES[offset:] + MODES[:offset]
    return order[::-1] if r % 2 else order


def summarize(rows):
    require([row['deposits'] for row in rows] == list(SIZES), 'incomplete grid')
    crossings = {mode: None for mode in MODES[1:]}
    summaries = []
    for row in rows:
        n, trials = row['deposits'], row['rounds']
        require(len(trials) == 10, 'incomplete paired rounds')
        for r, trial in enumerate(trials):
            require(trial['order'] == list(execution_order(r)), 'order mismatch')
            times = trial['thread_ns']
            require(set(times) == set(MODES) and all(type(t) is int and t > 0 for t in times.values()), 'bad clock sample')
        medians = {mode: statistics.median(t['thread_ns'][mode] for t in trials) for mode in MODES}
        comparisons = {}
        for mode in MODES[1:]:
            savings = [t['thread_ns'][mode] - t['thread_ns'][MODES[0]] for t in trials]
            wins = sum(delta > 0 for delta in savings)
            comparisons[mode] = {'sqisign_strict_wins': wins, 'median_paired_ns_saved_by_sqisign': statistics.median(savings)}
            if wins >= 9 and crossings[mode] is None:
                crossings[mode] = n
        summaries.append({'deposits': n, 'median_thread_ns_per_sweep': medians, 'comparisons': comparisons})
    return {'per_size': summaries, 'first_tested_size_with_9_strict_wins': crossings}


def experiment(tmp, stack):
    import oqs
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    cc = shutil.which('cc') or shutil.which('gcc')
    require(cc, 'C compiler missing')
    secp, sign_name, secp_origin = find_secp(tmp, cc)
    btc = BitcoinKeys(stack, secp, sign_name)
    loaded = [p for p in mapped_libraries() if p.name.startswith('liboqs.so')]
    require(len(loaded) == 1, 'Expected one mapped liboqs from the stock oqs binding')
    oqslib = ct.CDLL(str(loaded[0]))
    make_alg = bind(oqslib, 'OQS_SIG_new', V, ct.c_char_p)
    free_alg = bind(oqslib, 'OQS_SIG_free', None, V)
    verify_pq = bind(oqslib, 'OQS_SIG_verify', I, V, V, Z, V, Z, V)
    names = {s.casefold(): s for s in oqs.get_enabled_sig_mechanisms()}
    algs = [names[s.casefold()] for s in ('SQIsign-p324-3', 'Falcon-padded-512', 'ML-DSA-44')]
    handles = {}
    for name in algs:
        handle = make_alg(name.encode())
        require(handle, 'Missing verifier for ' + name)
        handles[name] = handle
        stack.callback(free_alg, handle)
    src, obj = tmp / 'measure.c', tmp / 'measure.so'
    src.write_text(NATIVE)
    subprocess.run([cc, '-O3', '-std=c11', '-fPIC', '-shared', str(src), '-o', str(obj)], check=True)
    kernel = bind(ct.CDLL(str(obj)), 'measure', I, V, V, V, V, V, Z, I, V, V, V, V, V, Z, V, Z, ct.POINTER(ct.c_uint64))
    deposits = [btc.deposit(i) for i in range(max(SIZES))]
    require(deposits[0][1].hex() == 'f9308a019258c31049344f85f89d5229b531c845836f99b08601f113bce036f9', 'BIP340 vector public key mismatch')
    distinct = [pq_key(stack, oqs, algs[1]) for _ in deposits]
    shared = {name: pq_key(stack, oqs, name) for name in algs}
    require(len({pk for _, pk in distinct} | {shared[algs[1]][1]}) == len(deposits) + 1, 'Falcon key reuse in independent-key control')
    mode_alg = dict(zip(MODES, (algs[0], algs[1], algs[1], algs[2])))
    rows = []
    corpus = hashlib.sha256()
    for n in SIZES:
        keys = b''.join(pk for _, pk in deposits[:n])
        common = sha(b'Sitoshi/0103/synthetic-sweep/v1' + n.to_bytes(4, 'big') + keys)
        messages = [sha(b'Sitoshi/0103/deposit/v1' + common + i.to_bytes(4, 'big')) for i in range(n)]
        msgs = b''.join(messages)
        schnorr = b''.join(btc.sign(pair, msg) for (pair, _), msg in zip(deposits, messages))
        fixtures = {}
        for mode in MODES:
            alg = mode_alg[mode]
            if mode == 'per_input_falcon':
                pubs = [pk for _, pk in distinct[:n]]
                sigs = [signer.sign(msg) for (signer, _), msg in zip(distinct, messages)]
            else:
                signer, pk = shared[alg]
                pubs, sigs = [pk], [signer.sign(common)]
            require(all(len(p) == len(pubs[0]) > 0 for p in pubs) and all(len(s) == len(sigs[0]) > 0 for s in sigs), 'inconsistent record stride')
            fixtures[mode] = (b''.join(pubs), len(pubs[0]), b''.join(sigs), len(sigs[0]))
        for field in (common, keys, msgs, schnorr, *(data for mode in MODES for data in fixtures[mode][::2])):
            corpus.update(len(field).to_bytes(8, 'big') + field)

        def run(mode, bad_schnorr=False, bad_pq=False):
            pubs, plen, signatures, slen = fixtures[mode]
            last_bit = lambda data: data[:-1] + bytes([data[-1] ^ 1])
            if bad_pq:
                signatures = last_bit(signatures)
            elapsed = ct.c_uint64()
            rc = kernel(btc.parse, btc.verify, verify_pq, btc.ctx, handles[mode_alg[mode]], n, int(mode == 'per_input_falcon'), keys, last_bit(schnorr) if bad_schnorr else schnorr, msgs, common, pubs, plen, signatures, slen, ct.byref(elapsed))
            return rc, elapsed.value

        require(run(MODES[0], bad_schnorr=True)[0] == 2, 'changed final Schnorr signature accepted')
        for mode in MODES:
            require(run(mode)[0] == 0, 'valid warm-up failed for ' + mode)
            # Substitute a different valid signature for a different message. This also
            # exercises padded encodings where changing the final byte can hit padding.
            pubs, plen, signatures, slen = fixtures[mode]
            signer = distinct[n - 1][0] if mode == 'per_input_falcon' else shared[mode_alg[mode]][0]
            wrong = signer.sign(sha(b'wrong message' + common))
            require(len(wrong) == slen, 'control signature stride differs')
            fixtures[mode] = (pubs, plen, signatures[:-slen] + wrong, slen)
            require(run(mode)[0] == 3, 'different-message PQ signature accepted for ' + mode)
            fixtures[mode] = (pubs, plen, signatures, slen)
        trials = []
        for r in range(10):
            order = execution_order(r)
            times = {}
            for mode in order:
                rc, elapsed = run(mode)
                require(rc == 0 and elapsed > 0, 'timed verification failed for ' + mode)
                times[mode] = elapsed
            trials.append({'order': list(order), 'thread_ns': times})
        rows.append({'deposits': n, 'rounds': trials})
    secp_path = resolve_loaded(secp, 'secp256k1_schnorrsig_verify')
    require(os.sched_getaffinity(0) == {cpu}, 'lost CPU affinity')
    return {'schema': 1, 'proposal': 'sit-bip-0103-distinct-schnorr-shared-mldsa', 'scope': 'Warm sequential native verification of synthetic sweep digests. Includes x-only key parsing and every signature check. Excludes transaction parsing, Bitcoin sighash generation, signing, relay and block accounting. A null crossover means no qualifying size on this grid.', 'cpu': cpu, 'machine': platform.machine(), 'cpu_model': next((line.split(':', 1)[1].strip() for line in Path('/proc/cpuinfo').read_text().splitlines() if line.startswith('model name')), platform.machine()), 'secp_origin': secp_origin, 'secp_sha256': sha(secp_path.read_bytes()).hex(), 'liboqs_version': bind(oqslib, 'OQS_version', ct.c_char_p)().decode(), 'liboqs_sha256': sha(loaded[0].read_bytes()).hex(), 'compiler': subprocess.check_output([cc, '--version'], text=True).splitlines()[0], 'kernel_sha256': sha(NATIVE.encode()).hex(), 'algorithm_by_mode': mode_alg, 'corpus_sha256': corpus.hexdigest(), 'rows': rows, 'summary': summarize(rows)}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check-dataset', action='store_true')
    args = parser.parse_args()
    if args.check_dataset:
        receipt = json.loads(DATASET.read_text())
        require(receipt['schema'] == 1 and receipt['kernel_sha256'] == sha(NATIVE.encode()).hex(), 'dataset version mismatch')
        require(summarize(receipt['rows']) == receipt['summary'], 'raw samples disagree with summary')
        print(json.dumps({'status': 'PASS', 'checked': 'saved sample grid, order, medians and crossover arithmetic'}))
        return
    with tempfile.TemporaryDirectory() as directory, ExitStack() as stack:
        receipt = experiment(Path(directory), stack)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        path = Path(out.name)
        try:
            json.dump(receipt, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            path.unlink(missing_ok=True)
            raise
    try:
        os.replace(path, DATASET)
    finally:
        path.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'corpus_sha256': receipt['corpus_sha256'], **receipt['summary']}))


if __name__ == '__main__':
    main()
