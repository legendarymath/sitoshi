"""Replay a disconnected SLH-DSA payment transfer after a fresh signer start.

Run on the Linux Core pod. Only disposable benchmark keys enter worker IPC.
The receiver keeps the prefix. An independent signer-side input supplies the
already approved payment digest and enrolled key for this experiment. Signing
uses the FIPS 205 deterministic option. The liboqs entropy adapter is confined
to a fresh single-purpose process and its result is checked against PRF_msg.
"""
import ctypes
import hashlib
import hmac
import json
import multiprocessing as mp
import os
from pathlib import Path
import platform
import statistics
import struct
import time

import oqs

SIG_BYTES = 7856
OFFSETS = (1, 256, 3840, 7680, 7855, 7856)
FULL = b'F'
RESUME = b'R'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def algorithm():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(c.lower() for c in name if c.isalnum())
        if normalized in ('slhdsapuresha2128s', 'slhdsasha2128s'):
            return name
    raise RuntimeError('Pure SLH-DSA-SHA2-128s is unavailable')


def mapped_oqs():
    # Use precisely the shared object already loaded by the Python binding.
    libraries = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        parts = line.split(maxsplit=5)
        if len(parts) == 6 and parts[5].startswith('/'):
            path = Path(parts[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                libraries.add(str(path))
    require(len(libraries) == 1, 'Expected exactly one mapped liboqs shared object')
    return ctypes.CDLL(libraries.pop())


def sign_deterministically(name, sk, pk, digest):
    require(len(sk) == 64 and sk[32:] == pk, 'Wrong enrolled key layout')
    pk_seed = pk[:16]
    draws = []
    callback_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)

    @callback_type
    def fill(destination, size):
        draws.append(size)
        value = pk_seed if size == 16 else os.urandom(size)
        ctypes.memmove(destination, value, size)

    with oqs.Signature(name, secret_key=sk) as signer:
        lib = mapped_oqs()
        install = lib.OQS_randombytes_custom_algorithm
        install.argtypes = [callback_type]
        install.restype = None
        reset = lib.OQS_randombytes_switch_algorithm
        reset.argtypes = [ctypes.c_char_p]
        reset.restype = ctypes.c_int
        install(fill)
        try:
            start = time.thread_time_ns()
            signature = signer.sign(digest)
            elapsed = time.thread_time_ns() - start
        finally:
            require(reset(b'system') == 0, 'Could not restore the system RNG')
    # Pure signing, empty context. SK.prf is the second n-byte secret field.
    expected_r = hmac.digest(sk[16:32], pk_seed + bytes(2) + digest, 'sha256')[:16]
    require(draws in ([], [16]), 'Unexpected signer entropy interface')
    require(len(signature) == SIG_BYTES and signature[:16] == expected_r,
            'Signature randomizer differs from deterministic FIPS 205 PRF_msg')
    return bytes(signature), elapsed


def make_request(mode, pk, digest, prefix=b''):
    header = mode + pk + digest
    if mode == FULL:
        return header
    return header + struct.pack('>H', len(prefix)) + hashlib.sha256(prefix).digest()


def read_request(request, enrolled_pk, approved_digest):
    if (len(request), request[:1]) not in ((65, FULL), (99, RESUME)):
        raise ValueError('framing')
    if request[1:33] != enrolled_pk or request[33:65] != approved_digest:
        raise ValueError('authorization')
    if request[:1] == FULL:
        return 0, None
    offset = int.from_bytes(request[65:67], 'big')
    if offset > SIG_BYTES:
        raise ValueError('offset')
    return offset, request[67:]


def worker(channel, name, sk, pk, approved_digest, request):
    try:
        offset, prefix_hash = read_request(request, pk, approved_digest)
        signature, elapsed = sign_deterministically(name, sk, pk, approved_digest)
        if prefix_hash is not None:
            actual = hashlib.sha256(signature[:offset]).digest()
            if not hmac.compare_digest(actual, prefix_hash):
                raise ValueError('prefix')
        suffix = signature[offset:]
        response = struct.pack('>H', len(suffix)) + suffix
        channel.send(('ok', response, elapsed))
    except ValueError as exc:
        channel.send(('reject', str(exc), 0))
    except Exception as exc:
        channel.send(('error', repr(exc), 0))
    finally:
        channel.close()


def exchange(context, name, sk, pk, digest, request):
    reader, writer = context.Pipe(duplex=False)
    process = context.Process(target=worker, args=(writer, name, sk, pk, digest, request))
    process.start()
    writer.close()
    try:
        require(reader.poll(45), 'Signer timed out')
        result = reader.recv()
        process.join(5)
        require(process.exitcode == 0, 'Signer exited abnormally')
        require(result[0] != 'error', str(result[1]) if result[0] == 'error' else '')
        return result
    finally:
        reader.close()
        if process.is_alive():
            process.terminate()
            process.join()
        process.close()


def receive(reply, prefix):
    require(reply[0] == 'ok', 'Expected a successful transfer')
    response = reply[1]
    expected = SIG_BYTES - len(prefix)
    require(len(response) == expected + 2 and int.from_bytes(response[:2], 'big') == expected,
            'Incomplete or incorrectly framed signature suffix')
    return prefix + response[2:]


def main():
    context = mp.get_context('spawn')
    if hasattr(os, 'sched_getaffinity'):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    name = algorithm()
    rows = []
    full_times = []
    negative_controls = 0
    for wallet in range(2):
        with oqs.Signature(name) as enrollment:
            pk = bytes(enrollment.generate_keypair())
            sk = bytes(enrollment.export_secret_key())
        digest = hashlib.sha256(f'Sitoshi synthetic approved payment {wallet}'.encode()).digest()
        other = hashlib.sha256(digest).digest()
        full_request = make_request(FULL, pk, digest)
        initial = exchange(context, name, sk, pk, digest, full_request)
        original = receive(initial, b'')
        full_times.append(initial[2])
        full_bytes = len(full_request) + len(initial[1])
        with oqs.Signature(name) as verifier:
            require(verifier.verify(digest, original, pk), 'Stock verifier rejected original')
            require(not verifier.verify(other, original, pk), 'Payment binding failed')
            # Reverse the order on the second key so long offsets do not always run last.
            for offset in (OFFSETS if wallet == 0 else reversed(OFFSETS)):
                prefix = original[:offset]
                request = make_request(RESUME, pk, digest, prefix)
                retry = exchange(context, name, sk, pk, digest, request)
                rebuilt = receive(retry, prefix)
                require(rebuilt == original and verifier.verify(digest, rebuilt, pk),
                        'Receiver failed to reconstruct the original stock-valid signature')
                wire = len(request) + len(retry[1])
                require(full_bytes - wire == offset - 34, 'Retry accounting mismatch')
                rows.append(dict(wallet=wallet, prefix_B=offset, full_retry_B=full_bytes,
                                 resume_retry_B=wire, saved_B=full_bytes-wire, sign_ns=retry[2]))
        good = make_request(RESUME, pk, digest, original[:256])
        bad_pk = bytes([pk[0] ^ 1]) + pk[1:]
        cases = [(make_request(RESUME, pk, other, original[:256]), 'authorization'),
                 (make_request(RESUME, bad_pk, digest, original[:256]), 'authorization'),
                 (good[:-1], 'framing'), (good + bytes(1), 'framing'),
                 (good[:65] + struct.pack('>H', SIG_BYTES + 1) + good[67:], 'offset'),
                 (make_request(RESUME, pk, digest, bytes([original[0] ^ 1]) + original[1:256]), 'prefix')]
        for request, reason in cases:
            result = exchange(context, name, sk, pk, digest, request)
            require(result == ('reject', reason, 0), 'Incorrect rejection or suffix disclosure')
            negative_controls += 1
    print(json.dumps(dict(status='passed', algorithm=name, architecture=platform.machine(),
                          liboqs=oqs.oqs_version(), keys=2, negative_controls=negative_controls,
                          median_initial_sign_ms=statistics.median(full_times)/1e6,
                          median_resume_sign_ms=statistics.median(r['sign_ns'] for r in rows)/1e6,
                          rows=rows, scope='Application request and response bytes after interruption. Initial traffic is common. Every retry signs the entire digest again. Worker buffers the signature. Timing excludes interpreter startup, IPC, transport and user approval.')))


if __name__ == '__main__':
    main()
