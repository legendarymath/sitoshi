"""Generate a wallet workload, measure a host reference, or check a device receipt.

A receipt carries public keys, signatures and reported measurements. Checking it
establishes interoperability. Timing, RNG configuration and RAM attribution need
independent inspection of the firmware and measurement trace.
"""
import argparse
import hashlib
import json
import os
import platform
import secrets
import statistics
import sys
import time
from pathlib import Path


SCHEMES = {
    'falcon': (('Falcon-padded-512',), 897, 666),
    'mldsa': (('ML-DSA-44',), 1312, 2420),
    'slh': (('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'), 32, 7856),
}
COUNT = 16
DOMAIN = b'Sitoshi/wallet-payment-selfcheck/v1\x00'
VERSION = 'wallet-payment-selfcheck-v1'
MAX_RECEIPT = 1024 * 1024


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def hex_bytes(value, size):
    require(isinstance(value, str) and len(value) == size * 2, 'incorrect hex field size')
    raw = bytes.fromhex(value)
    require(raw.hex() == value, 'expected canonical lowercase hex')
    return raw


def jobs(session):
    nonce = hex_bytes(session, 32)
    names = tuple(SCHEMES)
    for i in range(COUNT):
        digest = hashlib.sha256(DOMAIN + nonce + i.to_bytes(4, 'big')).hexdigest()
        for j in range(len(names)):
            yield {'scheme': names[(i + j) % len(names)], 'index': i, 'digest': digest}


def bindings(oqs):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    result = {}
    for name, (aliases, pk_size, sig_size) in SCHEMES.items():
        # The older SPHINCS+ API has different message framing from pure FIPS 205.
        eligible = [alias for alias in aliases if alias in enabled and not alias.startswith('SPHINCS+')]
        require(eligible, f'missing stock {name} verifier, enabled aliases checked: {aliases}')
        with oqs.Signature(eligible[0]) as signer:
            require(signer.details['length_public_key'] == pk_size, f'{name} public key size')
            require(signer.details['length_signature'] == sig_size, f'{name} signature size')
        result[name] = eligible[0]
    return result


def integer(value, label, minimum=0):
    require(type(value) is int and minimum <= value <= 2**63 - 1, label)
    return value


def device_metadata(meta):
    for field in ('board', 'mcu', 'rng_backend', 'timer', 'stack_method', 'heap_method', 'ram_scope'):
        require(isinstance(meta.get(field), str) and meta[field].strip(), field)
    for field in ('firmware_sha256', 'link_map_sha256', 'trace_sha256'):
        hex_bytes(meta.get(field), 32)
    for field in ('clock_hz', 'timer_hz', 'device_ram_bytes'):
        integer(meta.get(field), field, 1)
    for field in ('linked_ram_bytes', 'peak_stack_bytes', 'peak_heap_bytes'):
        require(integer(meta.get(field), field) <= meta['device_ram_bytes'], field + ' exceeds device RAM')


def check(oqs, aliases, receipt, session):
    require(receipt['version'] == VERSION and receipt['session'] == session, 'session or version mismatch')
    kind = receipt['kind']
    require(kind in ('host', 'device'), 'unknown receipt kind')
    if kind == 'device':
        device_metadata(receipt['measurement'])
        tick_rate = receipt['measurement']['timer_hz']
    else:
        require(receipt['measurement']['timer'] == 'perf_counter_ns', 'unknown host timer')
        tick_rate = 10**9
    require(set(receipt['public_keys']) == set(SCHEMES), 'public key set mismatch')
    expected = list(jobs(session))
    rows = receipt['rows']
    require(isinstance(rows, list) and len(rows) == len(expected), 'incomplete payment panel')
    times = {name: [] for name in SCHEMES}
    for name, (_, pk_size, sig_size) in SCHEMES.items():
        pk = hex_bytes(receipt['public_keys'][name], pk_size)
        with oqs.Signature(aliases[name]) as verifier:
            for row, job in zip(rows, expected):
                if job['scheme'] != name:
                    continue
                require(row['scheme'] == name and type(row['index']) is int and row['index'] == job['index'], 'job order mismatch')
                message = bytes.fromhex(job['digest'])
                signature = hex_bytes(row['signature'], sig_size)
                require(verifier.verify(message, signature, pk), f'{name} payment {job["index"]} failed')
                ticks = integer(row['ticks'], 'invalid elapsed ticks', 1)
                times[name].append(1000 * ticks / tick_rate)
    return {name: {'payments': len(samples), 'median_ms': statistics.median(samples), 'max_ms': max(samples)} for name, samples in times.items()}


def host(oqs, aliases, session):
    from contextlib import ExitStack
    affinity = os.sched_getaffinity(0)
    cpu = min(affinity)
    os.sched_setaffinity(0, {cpu})
    try:
        with ExitStack() as stack:
            signers = {name: stack.enter_context(oqs.Signature(alias)) for name, alias in aliases.items()}
            verifiers = {name: stack.enter_context(oqs.Signature(alias)) for name, alias in aliases.items()}
            keys = {name: signer.generate_keypair() for name, signer in signers.items()}
            rows = []
            for job in jobs(session):
                name = job['scheme']
                msg = bytes.fromhex(job['digest'])
                signer, verifier, pk = signers[name], verifiers[name], keys[name]
                start = time.perf_counter_ns()
                sig = signer.sign(msg)
                valid = verifier.verify(msg, sig, pk)
                elapsed = time.perf_counter_ns() - start
                require(valid, 'local signature self-check failed')
                rows.append({'scheme': name, 'index': job['index'], 'signature': sig.hex(), 'ticks': elapsed})
            return {'version': VERSION, 'kind': 'host', 'session': session, 'measurement': {'timer': 'perf_counter_ns', 'cpu': cpu, 'machine': platform.machine(), 'algorithms': aliases, 'liboqs': oqs.oqs_version(), 'scope': 'Stock Python binding and liboqs, resident expanded keys, normal library RNG, key generation and transport excluded.'}, 'public_keys': {name: key.hex() for name, key in keys.items()}, 'rows': rows}
    finally:
        os.sched_setaffinity(0, affinity)


def load_receipt(path):
    with Path(path).open('rb') as stream:
        data = stream.read(MAX_RECEIPT + 1)
    require(len(data) <= MAX_RECEIPT, 'receipt exceeds size limit')
    return json.loads(data)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('workload', 'host', 'check'))
    parser.add_argument('--session', help='32-byte lowercase hex challenge supplied by the coordinator')
    parser.add_argument('--receipt', help='device receipt to check, or optional new host receipt output path')
    args = parser.parse_args()
    if args.mode == 'check':
        require(args.session and args.receipt, 'check needs the expected --session and a --receipt')
    session = args.session or secrets.token_hex(32)
    workload = list(jobs(session))
    if args.mode == 'workload':
        print(json.dumps({'version': VERSION, 'session': session, 'jobs': workload}))
        return
    import oqs
    aliases = bindings(oqs)
    if args.mode == 'host':
        receipt = host(oqs, aliases, session)
    else:
        receipt = load_receipt(args.receipt)
        require(receipt['kind'] == 'device', 'external check expects a device receipt')
    stats = check(oqs, aliases, receipt, session)
    if args.mode == 'host':
        # A syntactically valid signature from another payment must fail the replay.
        first = receipt['rows'][0]
        other = next(row for row in receipt['rows'][1:] if row['scheme'] == first['scheme'])
        original = first['signature']
        first['signature'] = other['signature']
        try:
            try:
                check(oqs, aliases, receipt, session)
            except ValueError as exc:
                require('payment 0 failed' in str(exc), 'negative control failed for an unrelated reason')
            else:
                raise RuntimeError('accepted signature from a different payment')
        finally:
            first['signature'] = original
        if args.receipt:
            with Path(args.receipt).open('x', encoding='utf-8') as out:
                json.dump(receipt, out, separators=(',', ':'))
    print(json.dumps({'status': 'PASS', 'kind': receipt['kind'], 'session': session, 'measurement': receipt['measurement'], 'sign_and_selfverify': stats, 'receipt_sha256': hashlib.sha256(json.dumps(receipt, sort_keys=True, separators=(',', ':')).encode()).hexdigest(), 'device_measurements': 'submitter-reported' if args.mode == 'check' else 'pending'}))


if __name__ == '__main__':
    main()
