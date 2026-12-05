#!/usr/bin/env python3
'''Capture and replay Falcon-padded-512 signing round trips.

Physical capture: capture --key enrolled.pk --nonce HEX --out receipt.json -- ADAPTER [ARGS]
Independent replay: replay --key enrolled.pk --nonce HEX --receipt receipt.json
Use a fresh 32-byte challenge chosen by the test coordinator before capture.
The public key is raw and must be enrolled independently of the adapter session.
The host sends one raw 32-byte message digest per request. The adapter returns a
4-byte unsigned big-endian length followed by the raw signature, then flushes.
EOF on adapter stdin ends the session. Adapter logs belong on stderr.
Elapsed time includes transport and adapter work. Offline replay authenticates
signed challenges. Device identity and reported durations need separate evidence.
'''
import argparse
import asyncio
import hashlib
import json
import os
from pathlib import Path
import secrets
import statistics
import sys
import tempfile
from time import perf_counter_ns

ALG = 'Falcon-padded-512'
SCHEMA = 'sitoshi/falcon-device-roundtrip/2'
DOMAIN = (SCHEMA + '\x00').encode('ascii')
PK_BYTES, SIG_BYTES = 897, 666
COUNT = 33
TIMEOUT = 60


def require(ok, message):
    if not ok:
        raise ValueError(message)


def challenge(text):
    nonce = bytes.fromhex(text)
    require(len(nonce) == 32, 'session challenge must be 32 bytes')
    return nonce


def message(nonce, index):
    return hashlib.sha256(DOMAIN + nonce + index.to_bytes(4, 'big')).digest()


def signature_size(header):
    size = int.from_bytes(header, 'big')
    require(len(header) == 4 and size == SIG_BYTES,
            f'expected 0000029a (666 B), received header {header.hex()} ({size} B)')
    return size


def key_id(key):
    require(len(key) == PK_BYTES, f'expected {PK_BYTES} raw public-key bytes, got {len(key)}')
    return hashlib.sha256(key).hexdigest()


def replay(receipt, key, nonce):
    import oqs
    require(receipt['schema'] == SCHEMA and receipt['algorithm'] == ALG, 'receipt profile mismatch')
    require(receipt['nonce'] == nonce.hex(), 'session challenge mismatch')
    require(receipt['key_sha256'] == key_id(key), 'enrolled key mismatch')
    rows = receipt['requests']
    require(isinstance(rows, list) and len(rows) == COUNT, 'incomplete session')
    durations = []
    with oqs.Signature(ALG) as verifier:
        for i, row in enumerate(rows):
            digest = message(nonce, i)
            require(row['digest'] == digest.hex(), f'request {i}: wrong challenge digest')
            sig = bytes.fromhex(row['signature'])
            require(len(sig) == SIG_BYTES, f'request {i}: wrong stored signature length')
            require(verifier.verify(digest, sig, key), f'request {i}: signature failed enrolled-key verification')
            ns = row['roundtrip_ns']
            require(type(ns) is int and ns > 0, f'request {i}: invalid duration')
            if i:
                durations.append(ns)
    return {'verified_signatures': len(rows), 'measured_requests': len(durations),
            'host_median_ns': statistics.median(durations), 'host_max_ns': max(durations)}


async def exchange(proc, digest):
    start = perf_counter_ns()
    proc.stdin.write(digest)
    await proc.stdin.drain()
    header = await proc.stdout.readexactly(4)
    sig = await proc.stdout.readexactly(signature_size(header))
    return sig, perf_counter_ns() - start


async def capture(command, key, nonce):
    receipt = {'schema': SCHEMA, 'algorithm': ALG, 'key_sha256': key_id(key),
               'nonce': nonce.hex(), 'requests': []}
    proc = await asyncio.create_subprocess_exec(*command, stdin=asyncio.subprocess.PIPE,
                                                stdout=asyncio.subprocess.PIPE)
    try:
        for i in range(COUNT):
            try:
                sig, ns = await asyncio.wait_for(exchange(proc, message(nonce, i)), TIMEOUT)
            except asyncio.IncompleteReadError as err:
                raise ValueError(f'request {i}: EOF after {len(err.partial)} of {err.expected} bytes') from err
            receipt['requests'].append({'digest': message(nonce, i).hex(), 'signature': sig.hex(),
                                        'roundtrip_ns': ns})
        proc.stdin.close()
        require(await asyncio.wait_for(proc.stdout.read(1), TIMEOUT) == b'', 'unexpected trailing adapter data')
        require(await asyncio.wait_for(proc.wait(), TIMEOUT) == 0, 'adapter exited unsuccessfully')
    finally:
        if proc.returncode is None:
            try:
                proc.kill()
            except ProcessLookupError:
                pass
            await proc.communicate()
    return receipt


def software_adapter(secret_path, output):
    import oqs
    with oqs.Signature(ALG, secret_key=secret_path.read_bytes()) as signer:
        while True:
            digest = sys.stdin.buffer.read(32)
            if not digest:
                return
            require(len(digest) == 32, 'partial signing request')
            sig = signer.sign(digest)
            require(len(sig) == SIG_BYTES, f'{ALG} provider emitted {len(sig)} bytes')
            output.write(len(sig).to_bytes(4, 'big') + sig)
            output.flush()


def expect_rejection(action, expected):
    try:
        action()
    except ValueError as err:
        require(expected in str(err), f'unexpected rejection: {err}')
        return
    raise AssertionError(f'missing rejection: {expected}')


def self_test():
    import oqs
    with tempfile.TemporaryDirectory() as work:
        secret_path = Path(work) / 'software-control.sk'
        with oqs.Signature(ALG) as signer:
            key = signer.generate_keypair()
            secret_path.write_bytes(signer.export_secret_key())
        nonce = secrets.token_bytes(32)
        command = [sys.executable, str(Path(__file__).resolve()), 'software-adapter', str(secret_path)]
        receipt = asyncio.run(capture(command, key, nonce))
    wire = json.dumps(receipt, separators=(',', ':')).encode('ascii')
    restored = json.loads(wire)
    result = replay(restored, key, nonce)
    expect_rejection(lambda: signature_size(b'log!'), 'received header 6c6f6721')
    expect_rejection(lambda: signature_size((SIG_BYTES - 1).to_bytes(4, 'big')), '665 B')
    other_nonce = bytes([nonce[0] ^ 1]) + nonce[1:]
    expect_rejection(lambda: replay(restored, key, other_nonce), 'session challenge mismatch')
    with oqs.Signature(ALG) as second:
        other_key = second.generate_keypair()
    relabeled = dict(restored, key_sha256=key_id(other_key))
    expect_rejection(lambda: replay(relabeled, other_key, nonce), 'signature failed enrolled-key verification')
    restored['requests'][1]['signature'] = restored['requests'][0]['signature']
    expect_rejection(lambda: replay(restored, key, nonce), 'request 1: signature failed')
    return dict(result, result='PASS', profile='RunPod software adapter', receipt_bytes=len(wire),
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


def main(output):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = parser.add_subparsers(dest='mode', required=True)
    sub.add_parser('self-test')
    sub.add_parser('software-adapter').add_argument('secret', type=Path)
    cap = sub.add_parser('capture')
    rep = sub.add_parser('replay')
    for p in (cap, rep):
        p.add_argument('--key', type=Path, required=True)
        p.add_argument('--nonce', type=challenge, required=True)
    cap.add_argument('--out', type=Path, required=True)
    cap.add_argument('adapter', nargs=argparse.REMAINDER)
    rep.add_argument('--receipt', type=Path, required=True)
    args = parser.parse_args()
    if args.mode == 'software-adapter':
        software_adapter(args.secret, output)
        return
    if args.mode == 'self-test':
        result = self_test()
    else:
        key = args.key.read_bytes()
        if args.mode == 'capture':
            command = args.adapter[1:] if args.adapter[:1] == ['--'] else args.adapter
            require(command, 'missing adapter command')
            receipt = asyncio.run(capture(command, key, args.nonce))
        else:
            receipt = json.loads(args.receipt.read_bytes())
        result = replay(receipt, key, args.nonce)
        if args.mode == 'capture':
            with args.out.open('x', encoding='ascii') as dest:
                json.dump(receipt, dest, separators=(',', ':'))
    output.write((json.dumps(result, sort_keys=True) + '\n').encode('ascii'))


if __name__ == '__main__':
    # Keep a private output descriptor. Python and native provider diagnostics
    # written to fd 1 during import, signing or shutdown now go to stderr.
    with os.fdopen(os.dup(1), 'wb') as protocol_output:
        os.dup2(2, 1)
        main(protocol_output)
