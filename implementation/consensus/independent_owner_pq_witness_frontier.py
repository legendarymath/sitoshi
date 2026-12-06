"""Measure independent PQ payments. Run from the repo root with verify_cmd."""
import argparse
import hashlib
import json
import multiprocessing as mp
import os
import platform
import statistics
import struct
import sys
import tempfile
import time
from pathlib import Path

import oqs


SCHEMES = ('SQIsign-p324-3', 'MAYO-2', 'Falcon-padded-512', 'ML-DSA-44')
PANELS = (16, 64, 256, 1024)
LIMIT = 50_000
VALUE = 100_000
PAYMENT = 99_000
VERSION = struct.pack('<I', 2)
SEQUENCE = bytes.fromhex('fdffffff')
LOCKTIME = bytes(4)


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if n < 0:
        raise ValueError('negative CompactSize')
    if n < 253:
        return bytes([n])
    for marker, fmt, maximum in ((253, '<H', 65535), (254, '<I', 2**32 - 1), (255, '<Q', 2**64 - 1)):
        if n <= maximum:
            return bytes([marker]) + struct.pack(fmt, n)
    raise ValueError('CompactSize overflow')


def item(data):
    return compact(len(data)) + data


def unpack_stack(data):
    pos = 0

    def take(n):
        nonlocal pos
        if n > len(data) - pos:
            raise ValueError('truncated stack')
        result = data[pos:pos + n]
        pos += n
        return result

    def size():
        marker = take(1)[0]
        if marker < 253:
            return marker
        raw = take({253: 2, 254: 4, 255: 8}[marker])
        n = int.from_bytes(raw, 'little')
        if compact(n) != bytes([marker]) + raw:
            raise ValueError('noncanonical size')
        return n

    count = size()
    require(count in (1, 2), 'unexpected item count')
    result = tuple(take(size()) for _ in range(count))
    require(pos == len(data), 'trailing stack bytes')
    return result


def payment(scheme, index, pk, amount=PAYMENT):
    # Disposable, one-input/one-output fixture. The v2 program identifies the
    # benchmark key. Its authorization semantics are local to this experiment.
    slot = struct.pack('<I', index)
    outpoint = sha(b'Sitoshi/PQ-panel/outpoint' + slot) + bytes(4)
    txin = outpoint + b'\x00' + SEQUENCE
    recipient = b'\x00\x14' + sha(b'Sitoshi/PQ-panel/payee' + slot)[:20]
    txout = struct.pack('<Q', amount) + item(recipient)
    body = b'\x01' + txin + b'\x01' + txout
    previous_script = b'\x52\x20' + sha(item(scheme.encode('ascii')) + item(pk))
    stripped = VERSION + body + LOCKTIME
    digest = sha(b'Sitoshi/independent-owner/payment/v1\x00' + stripped + struct.pack('<Q', VALUE) + item(previous_script))
    return digest, body, stripped


def generate(job):
    scheme, index = job
    with oqs.Signature(scheme) as signer:
        public_key = bytes(signer.generate_keypair())
        digest, _, _ = payment(scheme, index, public_key)
        signature = bytes(signer.sign(digest))
    return public_key, signature


def codec_gate():
    for n in (1, 252, 253, 65535, 65536):
        value = bytes(n)
        require(unpack_stack(b'\x01' + item(value)) == (value,), 'CompactSize boundary')
    for invalid in (b'\x01\xfd\x01\x00x', b'\x02\x00', b'\x01\x00x'):
        try:
            unpack_stack(invalid)
        except ValueError:
            continue
        raise ValueError('malformed control accepted')


def prepare(scheme, records, verifier):
    seen = set()
    checks = []
    totals = dict(signature_payload=0, key_payload=0, available_key_stacks=0, disclosure_stacks=0, disclosure_tx_wu=0)
    budget = {k: None for k in ('available_key_stacks', 'disclosure_stacks')}
    transcript = hashlib.sha256()
    panels = {}
    for index, (pk, sig) in enumerate(records):
        require(pk not in seen, 'duplicate owner key')
        seen.add(pk)
        digest, body, stripped = payment(scheme, index, pk)
        disclosure = b'\x02' + item(sig) + item(pk)
        available = b'\x01' + item(sig)
        decoded_sig, decoded_pk = unpack_stack(disclosure)
        require((decoded_sig, decoded_pk) == (sig, pk), 'disclosure round trip')
        require(unpack_stack(available) == (decoded_sig,), 'signature round trip')
        require(verifier.verify(digest, decoded_sig, decoded_pk), 'valid payment rejected')
        checks.append((digest, decoded_sig, decoded_pk))
        full = VERSION + b'\x00\x01' + body + disclosure + LOCKTIME
        weight = 3 * len(stripped) + len(full)
        require(weight == 4 * len(stripped) + 2 + len(disclosure), 'transaction weight mismatch')
        transcript.update(item(stripped) + item(digest) + item(disclosure))
        totals['signature_payload'] += len(sig)
        totals['key_payload'] += len(pk)
        totals['disclosure_tx_wu'] += weight
        for name, size in (('available_key_stacks', len(available)), ('disclosure_stacks', len(disclosure))):
            before = totals[name]
            totals[name] += size
            if before < LIMIT <= totals[name]:
                budget[name] = {'first_owner_count_at_or_above': index + 1, 'bytes_before': before, 'bytes_at_crossing': totals[name]}
        count = index + 1
        if count in PANELS:
            require(totals['disclosure_stacks'] > totals['available_key_stacks'], 'key accounting')
            panels[count] = {**totals, 'fixture_sha256': transcript.hexdigest(), 'verify_thread_ns': []}
    require(len(seen) == max(PANELS), 'incomplete owner panel')
    for count in PANELS:
        index = count - 1
        digest, sig, pk = checks[index]
        changed, _, _ = payment(scheme, index, pk, PAYMENT - 1)
        require(changed != digest and not verifier.verify(changed, sig, pk), 'changed amount accepted')
        require(not verifier.verify(digest, sig, checks[index - 1][2]), 'foreign owner accepted')
    return checks, {'panels': panels, 'budget_crossings': budget, 'distinct_public_keys': len(seen), 'changed_amounts_rejected': len(PANELS), 'foreign_keys_rejected': len(PANELS)}


def benchmark():
    from contextlib import ExitStack
    codec_gate()
    missing = set(SCHEMES).difference(oqs.get_enabled_sig_mechanisms())
    require(not missing, 'missing liboqs mechanisms: ' + ', '.join(sorted(missing)))
    cores = sorted(os.sched_getaffinity(0))
    workers = min(8, len(cores))
    jobs = [(s, i) for s in SCHEMES for i in range(max(PANELS))]
    with mp.get_context('spawn').Pool(workers) as pool:
        records = pool.map(generate, jobs, chunksize=8)
    core = cores[0]
    os.sched_setaffinity(0, {core})
    require(os.sched_getaffinity(0) == {core}, 'one-core affinity failed')
    rows, checks, verifiers = {}, {}, {}
    with ExitStack() as stack:
        for j, scheme in enumerate(SCHEMES):
            verifiers[scheme] = stack.enter_context(oqs.Signature(scheme))
            start = j * max(PANELS)
            checks[scheme], rows[scheme] = prepare(scheme, records[start:start + max(PANELS)], verifiers[scheme])
        del records
        for trial in range(4):
            order = SCHEMES[trial:] + SCHEMES[:trial]
            for count in PANELS[trial:] + PANELS[:trial]:
                for scheme in order:
                    verify = verifiers[scheme].verify
                    inputs = checks[scheme][:count]
                    start = time.thread_time_ns()
                    for digest, sig, pk in inputs:
                        if not verify(digest, sig, pk):
                            raise ValueError('timed verification failed')
                    elapsed = time.thread_time_ns() - start
                    require(elapsed > 0, 'thread CPU clock failed')
                    rows[scheme]['panels'][count]['verify_thread_ns'].append(elapsed)
    for row in rows.values():
        for panel in row['panels'].values():
            panel['median_verify_ms'] = statistics.median(panel['verify_thread_ns']) / 1e6
    with open('/proc/cpuinfo', encoding='utf-8') as src:
        cpu = next((line.partition(':')[2].strip() for line in src if line.startswith('model name')), platform.machine())
    return {'status': 'PASS', 'schema': 1, 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'platform': platform.platform(), 'cpu': cpu, 'core': core, 'keygen_workers': workers, 'python': sys.version.split()[0], 'liboqs': oqs.oqs_version(), 'owners_per_panel': PANELS, 'strict_witness_budget_bytes': LIMIT, 'rows': rows, 'scope': 'Fresh independent owners and one synthetic payment per owner. Panel prefixes share fixtures. Stack byte counts include CompactSize framing. The available-key case assumes authenticated keys and their association with inputs are already known. Disclosure transaction weights include marker and flag per transaction and exclude block overhead. Signatures use a benchmark digest bound to the spent key, previous amount, outpoint and serialized outputs. The fixture specifies no Bitcoin consensus spend rule. Timings cover warm stock liboqs verification including Python dispatch, with digests and parsed items in memory. No aggregate proof, activation, full-node CPU bound or block TPS is claimed.'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', required=True, type=Path)
    destination = parser.parse_args().output
    result = benchmark()
    payload = json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + '\n'
    recovered = json.loads(payload)
    for scheme in SCHEMES:
        for count in PANELS:
            require(len(recovered['rows'][scheme]['panels'][str(count)]['verify_thread_ns']) == 4, 'incomplete timing dataset')
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=destination.parent, delete=False) as out:
        pending = Path(out.name)
        try:
            out.write(payload)
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            out.close()
            pending.unlink(missing_ok=True)
            raise
    try:
        os.replace(pending, destination)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(destination), 'dataset_sha256': sha(destination.read_bytes()).hex(), 'schemes': {s: {'budget_crossings': row['budget_crossings'], 'owners_64': row['panels'][64]} for s, row in result['rows'].items()}}, allow_nan=False))


if __name__ == '__main__':
    main()
