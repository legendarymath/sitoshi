"""Measure same-build Falcon backup replay on ephemeral, newly generated keys.

Workers exchange sensitive test material only over anonymous pipes. The public
report contains sizes, timings and build provenance. The parent never installs
an RNG callback and verifies every restored signature against the original key.
"""
import ctypes as ct
import hashlib
import hmac
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time

import oqs


ALG = 'Falcon-padded-512'
CASES = 6
LIMIT = 1 << 20
MARK = 'FALCON_WORKER '
SHORT, TRAILING, WRONG_KEY, RNG_ERROR = 40, 41, 42, 43
RNG = ct.CFUNCTYPE(None, ct.c_void_p, ct.c_size_t)


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def loaded_oqs():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.is_absolute() and path.name.split('.so')[0] == 'liboqs':
                paths.add(path.resolve())
    require(len(paths) == 1, 'Expected one mapped liboqs shared object')
    return paths.pop()


def build_digest(path):
    with path.open('rb') as source:
        return hashlib.file_digest(source, 'sha256').hexdigest()


def worker(mode):
    req = json.load(sys.stdin)
    capture = mode == 'capture'
    require(capture or mode == 'replay', 'Unknown worker mode')
    tape = bytearray() if capture else bytearray.fromhex(req['tape'])
    offset = 0
    requests = []

    @RNG
    def supply(dest, length):
        nonlocal offset
        # A Python exception must never return through this C callback.
        try:
            end = offset + length
            if end > LIMIT:
                os._exit(RNG_ERROR)
            if capture:
                tape.extend(os.urandom(length))
            elif end > len(tape):
                os._exit(SHORT)
            if length:
                ct.memmove(dest, bytes(tape[offset:end]), length)
            requests.append(length)
            offset = end
        except BaseException:
            os._exit(RNG_ERROR)

    with oqs.Signature(ALG) as signer:
        path = loaded_oqs()
        build = build_digest(path)
        require(build == req['build'], 'liboqs build mismatch')
        lib = ct.CDLL(str(path))
        lib.OQS_randombytes_custom_algorithm.argtypes = [RNG]
        lib.OQS_randombytes_custom_algorithm.restype = None
        lib.OQS_randombytes_switch_algorithm.argtypes = [ct.c_char_p]
        lib.OQS_randombytes_switch_algorithm.restype = ct.c_int
        lib.OQS_randombytes_custom_algorithm(supply)
        try:
            start = time.thread_time_ns()
            pk = bytes(signer.generate_keypair())
            elapsed = time.thread_time_ns() - start
        finally:
            require(lib.OQS_randombytes_switch_algorithm(b'system') == 0,
                    'Could not restore the native system RNG')
        require(offset > 0, 'Key generation consumed no observable OQS randomness')
        if offset != len(tape):
            return TRAILING
        sk = bytes(signer.export_secret_key())
        reply = {'requests': requests, 'keygen_ns': elapsed}
        if capture:
            reply.update(tape=tape.hex(), pk=pk.hex(), sk=sk.hex())
        else:
            # Compare the complete original encodings. The reference copy exists
            # only for this experiment and is excluded from the payload size.
            same_pk = hmac.compare_digest(pk, bytes.fromhex(req['pk']))
            same_sk = hmac.compare_digest(sk, bytes.fromhex(req['sk']))
            if not (same_pk and same_sk):
                return WRONG_KEY
            reply['sig'] = bytes(signer.sign(bytes.fromhex(req['digest']))).hex()
    print(MARK + json.dumps(reply), flush=True)
    return 0


def run_worker(mode, request, expected=0):
    proc = subprocess.run([sys.executable, str(Path(__file__).resolve()), mode],
                          input=json.dumps(request), text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, timeout=90, check=False)
    if proc.returncode != expected:
        # Never include a worker's private JSON response in diagnostics.
        diagnostic = proc.stderr.strip().splitlines()[-1:] or ['no worker diagnostic']
        raise RuntimeError(f'{mode} exited {proc.returncode}, expected {expected}: {diagnostic[0]}')
    if expected:
        require(not any(line.startswith(MARK) for line in proc.stdout.splitlines()),
                'Rejected restore returned a success record')
        return None
    records = [line[len(MARK):] for line in proc.stdout.splitlines() if line.startswith(MARK)]
    require(len(records) == 1, 'Expected one private worker result')
    return json.loads(records[0])


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with oqs.Signature(ALG) as verifier:
        path = loaded_oqs()
        build = build_digest(path)
        originals = [run_worker('capture', {'build': build}) for _ in range(CASES)]
        require(len({entry['pk'] for entry in originals}) == CASES, 'Duplicate fixture key')
        rows = []
        for index, original in enumerate(originals):
            tape = bytes.fromhex(original['tape'])
            pk = bytes.fromhex(original['pk'])
            sk_size = len(bytes.fromhex(original['sk']))
            digest = hashlib.sha256(b'Sitoshi/Falcon/restore-test/v1' + os.urandom(32)).digest()
            req = dict(build=build, tape=tape.hex(), pk=original['pk'],
                       sk=original['sk'], digest=digest.hex())
            restored = run_worker('replay', req)
            require(restored['requests'] == original['requests'], 'RNG request sizes changed')
            require(sum(restored['requests']) == len(tape), 'Incomplete entropy accounting')
            sig = bytes.fromhex(restored['sig'])
            require(verifier.verify(digest, sig, pk), 'Original public key rejected restore signature')
            run_worker('replay', dict(req, tape=tape[:-1].hex()), SHORT)
            run_worker('replay', dict(req, tape=(tape + bytes(1)).hex()), TRAILING)
            # Substitute another complete backup. Its own key generation must
            # finish before the original key comparison rejects the restore.
            other = originals[(index + 1) % CASES]
            run_worker('replay', dict(req, tape=other['tape']), WRONG_KEY)
            rows.append({'fixture': index, 'entropy_requests_B': original['requests'],
                         'entropy_payload_B': len(tape), 'expanded_secret_B': sk_size,
                         'payload_saving_B': sk_size - len(tape), 'public_key_B': len(pk),
                         'signature_B': len(sig), 'capture_keygen_ns': original['keygen_ns'],
                         'replay_keygen_ns': restored['keygen_ns']})
    print(json.dumps({'status': 'PASS', 'algorithm': ALG, 'liboqs_sha256': build,
                      'build_identifier_B': len(bytes.fromhex(build)), 'cpu': cpu,
                      'exact_keypair_restores': len(rows), 'verified_fresh_signatures': len(rows),
                      'rejected_controls': 3 * len(rows), 'rows': rows,
                      'median_replay_keygen_ms': statistics.median(
                          row['replay_keygen_ns'] for row in rows) / 1e6,
                      'scope': 'Entropy must be captured at initial key generation. Sizes exclude encryption, authentication, archive framing and storage of the executable. Replay used the same binary, CPU and backend. Timing includes the Python RNG callback during key generation. Cross-build portability, physical signer RAM and sampler leakage remain open.'}))


if __name__ == '__main__':
    if len(sys.argv) == 2:
        sys.exit(worker(sys.argv[1]))
    main()
