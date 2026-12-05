"""Research fixture for newly enrolled SQIsign recovery keys. All seeds are public.

Profile v1 fixes the entropy stream supplied to liboqs key generation. The
mapping from that stream to a key also depends on the SQIsign implementation.
The wallet must retain the profile, index and authenticated enrollment along
with access to a compatible implementation. Only the master seed is secret.
"""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import time


MECH = 'SQIsign-p324-3'
PROFILE = b'Sitoshi/SQIsign-p324-3/recovery-keygen/v1\x00'
BLOCK = 1024


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def fixture_seed(wallet):
    return hashlib.sha256(b'PUBLIC SQIsign recovery fixture\x00' + wallet.to_bytes(4, 'big')).digest()


class EntropyStream:
    def __init__(self, seed, index):
        require(len(seed) == 32, 'master seed length')
        self.prefix = PROFILE + seed + index.to_bytes(4, 'big')
        self.counter = 0
        self.tail = b''
        self.total = 0

    def read(self, size):
        chunks = []
        remaining = size
        while remaining:
            if not self.tail:
                self.tail = hashlib.shake_256(self.prefix + self.counter.to_bytes(8, 'big')).digest(BLOCK)
                self.counter += 1
            take = min(remaining, len(self.tail))
            chunks.append(self.tail[:take])
            self.tail = self.tail[take:]
            remaining -= take
        self.total += size
        return b''.join(chunks)


def stream_self_test():
    seed = bytes(range(32))
    index = 0x01020304
    prefix = PROFILE + seed + bytes.fromhex('01020304')
    expected = b''.join(hashlib.shake_256(prefix + i.to_bytes(8, 'big')).digest(BLOCK) for i in range(4))
    stream = EntropyStream(seed, index)
    got = b''.join(stream.read(n) for n in (0, 1, 1022, 2, 0, 2048, 1023))
    require(got == expected and stream.total == len(expected), 'entropy stream depends on request boundaries')


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            paths.add(Path(fields[5]).resolve(strict=True))
    require(len(paths) == 1, 'expected one mapped Linux liboqs shared object')
    return paths.pop()


def enrollment(pk):
    return digest(b'Sitoshi/SQIsign/enrollment/v1\x00' + pk)


def message(index, branch):
    # A fixed research spend statement. Only the funding txid changes on reissue.
    txid = hashlib.sha256(b'public funding fixture/' + branch.encode('ascii')).digest()
    payee = hashlib.sha256(b'public recovery destination').digest()
    return hashlib.sha256(b'Sitoshi/recovery-fixture/v1\x00' + index.to_bytes(4, 'big') + txid + bytes(4) + (100000).to_bytes(8, 'little') + payee).digest()


def worker(job):
    import oqs

    index = job['index']
    stream = EntropyStream(fixture_seed(job['wallet']), index)
    with oqs.Signature(MECH) as signer:
        lib = ctypes.CDLL(str(loaded_library()))
        callback_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)
        lib.OQS_randombytes_custom_algorithm.argtypes = [callback_type]
        lib.OQS_randombytes_custom_algorithm.restype = None
        lib.OQS_randombytes_switch_algorithm.argtypes = [ctypes.c_char_p]
        lib.OQS_randombytes_switch_algorithm.restype = ctypes.c_int

        @callback_type
        def fill(address, count):
            # ctypes otherwise swallows callback exceptions and returns to C.
            try:
                if count:
                    ctypes.memmove(address, stream.read(count), count)
            except BaseException:
                os._exit(70)

        lib.OQS_randombytes_custom_algorithm(fill)
        try:
            start = time.process_time_ns()
            pk = signer.generate_keypair()
            elapsed = time.process_time_ns() - start
        finally:
            require(lib.OQS_randombytes_switch_algorithm(b'system') == 0, 'restoring system RNG failed')
        receipt = {'pk': pk.hex(), 'enrollment': enrollment(pk), 'entropy_bytes': stream.total,
                   'keygen_cpu_ns': elapsed, 'exported_secret_bytes': len(signer.export_secret_key())}
        expected = job.get('expected')
        if expected is None:
            receipt['result'] = 'enrolled'
        elif receipt['enrollment'] != expected:
            receipt['result'] = 'stopped_before_signing'
        else:
            msg = message(index, job['branch'])
            sig = signer.sign(msg)
            require(signer.verify(msg, sig, pk), 'restored signer self-check failed')
            receipt.update(result='signed', signature=sig.hex())
        return receipt


def fresh(wallet, index, expected=None, branch='old'):
    job = {'wallet': wallet, 'index': index, 'expected': expected, 'branch': branch}
    run = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--worker'],
                         input=json.dumps(job), capture_output=True, text=True, timeout=120)
    require(run.returncode == 0, 'keygen worker failed: ' + run.stderr[-1200:])
    return json.loads(run.stdout)


def main(expected_kat, output=None):
    import oqs

    stream_self_test()
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    pairs = [(w, i) for w in range(2) for i in range(2)]
    enrolled = {pair: fresh(*pair) for pair in pairs}
    require(len({r['pk'] for r in enrolled.values()}) == len(pairs), 'duplicate enrollment across fixture keys')
    kat = digest(b''.join(bytes.fromhex(enrolled[p]['pk']) for p in pairs))
    if expected_kat is not None:
        require(kat == expected_kat, 'cross-build public enrollment digest mismatch')
    with loaded_library().open('rb') as obj:
        binary_hash = hashlib.file_digest(obj, 'sha256').hexdigest()
    rows = []
    mismatches = []
    wrong_seed_stops = wrong_index_stops = 0
    with oqs.Signature(MECH) as verifier:
        for wallet, index in pairs:
            original = enrolled[(wallet, index)]
            pk = bytes.fromhex(original['pk'])
            commit = original['enrollment']
            for branch, other in [('old', 'reissued'), ('reissued', 'old')]:
                r = fresh(wallet, index, commit, branch)
                if r['result'] == 'stopped_before_signing':
                    mismatches.append([wallet, index, branch])
                    continue
                require(r['result'] == 'signed' and r['pk'] == original['pk'], 'enrollment gate')
                sig = bytes.fromhex(r['signature'])
                require(verifier.verify(message(index, branch), sig, pk), 'independent public verification')
                require(not verifier.verify(message(index, other), sig, pk), 'signature accepted on other funding')
                require(not verifier.verify(message(index, branch), sig, bytes.fromhex(enrolled[(wallet ^ 1, index)]['pk'])), 'signature accepted under other key')
                require(len(sig) < 253 and len(pk) < 253, 'fixture exceeds single-byte CompactSize')
                rows.append({'wallet': wallet, 'index': index, 'branch': branch,
                             'restore_cpu_ns': r['keygen_cpu_ns'], 'keygen_entropy_bytes': r['entropy_bytes'],
                             'signature_bytes': len(sig), 'framed_key_and_signature_bytes': len(pk) + len(sig) + 2})
            for wrong_wallet, wrong_index in [(wallet ^ 1, index), (wallet, index ^ 1)]:
                rejected = fresh(wrong_wallet, wrong_index, commit, 'reissued')
                require(rejected['result'] == 'stopped_before_signing' and 'signature' not in rejected, 'wrong recovery descriptor signed')
                if wrong_wallet != wallet:
                    wrong_seed_stops += 1
                else:
                    wrong_index_stops += 1
    intercepted = all(r['entropy_bytes'] > 0 for r in enrolled.values()) and all(r['keygen_entropy_bytes'] > 0 for r in rows)
    passed = intercepted and not mismatches and len(rows) == 2 * len(pairs)
    report = {'status': 'PASS' if passed else 'CANDIDATE_FAILED', 'mechanism': MECH,
              'profile': PROFILE[:-1].decode(), 'machine': platform.machine(), 'liboqs': oqs.oqs_version(),
              'liboqs_binary_sha256': binary_hash, 'source_sha256': digest(Path(__file__).read_bytes()),
              'ordered_public_keys_sha256': kat, 'seed_bytes_per_wallet': len(fixture_seed(0)),
              'key_index_bytes': 4, 'enrollment_digest_bytes': 32,
              'exported_secret_bytes_per_key': sorted({r['exported_secret_bytes'] for r in enrolled.values()}),
              'wrong_seed_stops': wrong_seed_stops, 'wrong_index_stops': wrong_index_stops,
              'observed_entropy_hook': intercepted, 'same_descriptor_restore_mismatches': mismatches,
              'verified_restores': rows,
              'scope': 'Public fixtures on one Linux host. The custom entropy stream is a research keygen profile. Timing includes its Python callback. Wallet discovery, authenticated descriptor backup, cross-version recovery, physical signer behavior and scheme security require separate evidence.'}
    print(json.dumps(report, sort_keys=True), file=output, flush=True)
    return 0 if passed else 1


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--worker', action='store_true')
    parser.add_argument('--expect-kat', help='require the ordered public-key digest from a previous build')
    args = parser.parse_args()

    # Reserve the caller's stdout for JSON before importing oqs. Keep fd 1
    # on stderr through shutdown so buffered native diagnostics go there too.
    sys.stdout.flush()
    with os.fdopen(os.dup(sys.stdout.fileno()), 'w', encoding='utf-8') as output:
        os.dup2(sys.stderr.fileno(), sys.stdout.fileno())
        if args.worker:
            print(json.dumps(worker(json.load(sys.stdin))), file=output, flush=True)
        else:
            sys.exit(main(args.expect_kat, output))
