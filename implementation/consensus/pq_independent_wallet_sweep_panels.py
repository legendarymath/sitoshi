"""Measure the PQ component of independent wallet sweeps on a pinned RunPod CPU."""
import argparse
import hashlib
import importlib.metadata
import json
import os
import platform
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from contextlib import ExitStack
from io import BytesIO
from pathlib import Path

import oqs


SCHEMES = ('ML-DSA-44', 'Falcon-padded-512', 'MAYO-2', 'SQIsign-p324-3')
WIDTHS = (1, 4, 16, 64)
DEPOSITS = 64
ROUNDS = 8
OUTPUT = Path(__file__).resolve().parents[2] / 'benchmarks/pq_independent_wallet_sweep_panels.json'
DOMAIN = b'Sitoshi/independent-wallet/PQ-component/v1\x00'


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(value):
    if value < 253:
        return bytes([value])
    for tag, fmt, maximum in ((253, '<H', 65535), (254, '<I', 4294967295), (255, '<Q', 2**64 - 1)):
        if value <= maximum:
            return bytes([tag]) + struct.pack(fmt, value)
    raise ValueError('CompactSize out of range')


def exact(stream, length):
    data = stream.read(length)
    require(len(data) == length, 'truncated frame')
    return data


def read_size(stream):
    tag = exact(stream, 1)[0]
    if tag < 253:
        return tag
    width = {253: 2, 254: 4, 255: 8}[tag]
    data = exact(stream, width)
    value = int.from_bytes(data, 'little')
    require(compact(value) == bytes([tag]) + data, 'noncanonical CompactSize')
    return value


def field(data):
    return compact(len(data)) + data


def wallet_messages(wallets):
    # All schemes receive exactly these messages. Outpoints are synthetic.
    # The fixture uses an unsigned transaction per wallet and explicit prevout amounts.
    # This domain is a benchmark statement, independent of any deployed sighash.
    per_wallet = DEPOSITS // wallets
    messages = []
    for wallet in range(wallets):
        inputs = bytearray()
        for deposit in range(wallet * per_wallet, (wallet + 1) * per_wallet):
            outpoint = sha(DOMAIN + b'deposit' + struct.pack('<I', deposit)) + struct.pack('<I', 0)
            inputs.extend(outpoint + b'\x00' + struct.pack('<I', 0xfffffffd))
        payout_script = b'\x00\x20' + sha(b'\x51')
        output = struct.pack('<Q', 100000 * per_wallet - 1000) + field(payout_script)
        tx = struct.pack('<I', 2) + compact(per_wallet) + inputs + b'\x01' + output + bytes(4)
        messages.append(sha(DOMAIN + field(tx) + struct.pack('<Q', 100000) * per_wallet))
    require(len(set(messages)) == wallets, 'wallet statements overlap')
    return messages


def receive(verifier, frame, messages):
    stream = BytesIO(frame)
    require(read_size(stream) == len(messages), 'wallet count mismatch')
    for message in messages:
        pk_size = read_size(stream)
        require(pk_size == verifier.details['length_public_key'], 'public key length mismatch')
        public = exact(stream, pk_size)
        sig_size = read_size(stream)
        require(0 < sig_size <= verifier.details['length_signature'], 'signature length out of bounds')
        signature = exact(stream, sig_size)
        require(verifier.verify(message, signature, public), 'payment signature failed')
    require(stream.read(1) == b'', 'trailing bytes')


def produce(name, verifier, panels):
    # A key identifies the same wallet across alternative panels. Within each panel
    # every wallet has its own key. No secret is serialized. Generation is untimed.
    frames = {w: bytearray(compact(w)) for w in WIDTHS}
    key_bytes = dict.fromkeys(WIDTHS, 0)
    sig_bytes = dict.fromkeys(WIDTHS, 0)
    seen = set()
    for wallet in range(max(WIDTHS)):
        with oqs.Signature(name) as signer:
            public = signer.generate_keypair()
            require(public not in seen, 'duplicate wallet key')
            seen.add(public)
            for width in WIDTHS:
                if wallet >= width:
                    continue
                message = panels[width][wallet]
                sig = signer.sign(message)
                frames[width].extend(field(public) + field(sig))
                key_bytes[width] += len(public)
                sig_bytes[width] += len(sig)
                if wallet == 0:
                    changed = bytes([message[0] ^ 1]) + message[1:]
                    require(not verifier.verify(changed, sig, public), 'changed payment accepted')
    return {w: {'frame': bytes(frames[w]), 'key_B': key_bytes[w], 'signature_B': sig_bytes[w]} for w in WIDTHS}


def orders():
    # Each algorithm occupies each measurement position twice.
    base = (0, 1, 3, 2)
    rows = [tuple(SCHEMES[(i + shift) % 4] for i in base) for shift in range(4)]
    return rows + [tuple(reversed(row)) for row in rows]


def compare(rows):
    base = rows[SCHEMES[0]]
    comparison = {}
    for name, row in rows.items():
        delta = [v - b for v, b in zip(row['receiver_thread_ns'], base['receiver_thread_ns'], strict=True)]
        comparison[name] = {
            'frame_B_minus_mldsa': row['frame_B'] - base['frame_B'],
            'median_paired_cpu_ns_minus_mldsa': statistics.median(delta),
            'pairs_faster_than_mldsa': sum(d < 0 for d in delta),
        }
    return comparison


def measure():
    allowed = sorted(os.sched_getaffinity(0))
    require(allowed, 'no CPU available')
    cpu = allowed[0]
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity failed')
    missing = set(SCHEMES) - set(oqs.get_enabled_sig_mechanisms())
    require(not missing, f'missing required liboqs mechanisms: {sorted(missing)}')
    panels = {w: wallet_messages(w) for w in WIDTHS}
    result = {
        'schema': 1, 'deposits_per_panel': DEPOSITS, 'wallet_counts': list(WIDTHS),
        'schemes': list(SCHEMES), 'cpu': cpu, 'kernel': platform.release(),
        'architecture': platform.machine(), 'python': platform.python_version(),
        'liboqs': oqs.oqs_version(), 'liboqs_python': importlib.metadata.version('liboqs-python'),
        'clock': 'time.thread_time_ns', 'measurement_order': orders(), 'panels': [],
        'scope': 'Sequential parse and stock verification of the PQ component. The scheme is known to both ends. Frame includes a wallet count and one length-prefixed public key and signature per wallet. Synthetic payments. Excludes Schnorr, transaction carriage, signing, consensus charges and block connection. Alternative algorithms are benchmark substitutions.'
    }
    with ExitStack() as stack:
        verifiers = {name: stack.enter_context(oqs.Signature(name)) for name in SCHEMES}
        fixtures = {name: produce(name, verifiers[name], panels) for name in SCHEMES}
        for w in WIDTHS:
            messages = panels[w]
            rows = {}
            for name in SCHEMES:
                fixture = fixtures[name][w]
                frame = fixture['frame']
                receive(verifiers[name], frame, messages)
                rows[name] = {'key_B': fixture['key_B'], 'signature_B': fixture['signature_B'],
                              'framing_B': len(frame) - fixture['key_B'] - fixture['signature_B'],
                              'frame_B': len(frame), 'frame_sha256': sha(frame).hex(),
                              'public_frame_hex': frame.hex(), 'receiver_thread_ns': []}
            for order in orders():
                for name in order:
                    frame = fixtures[name][w]['frame']
                    verifier = verifiers[name]
                    start = time.thread_time_ns()
                    receive(verifier, frame, messages)
                    elapsed = time.thread_time_ns() - start
                    require(elapsed > 0, 'nonpositive timing')
                    rows[name]['receiver_thread_ns'].append(elapsed)
            result['panels'].append({'wallets': w, 'inputs_per_wallet': DEPOSITS // w,
                                     'message_set_sha256': sha(b''.join(messages)).hex(),
                                     'rows': rows, 'paired_comparison': compare(rows)})
    return result


def replay(path):
    data = json.loads(path.read_text(encoding='utf-8'))
    require(data['schema'] == 1 and data['deposits_per_panel'] == DEPOSITS, 'schema mismatch')
    require([panel['wallets'] for panel in data['panels']] == list(WIDTHS), 'incomplete panels')
    require(data['measurement_order'] == [list(row) for row in orders()], 'order mismatch')
    with ExitStack() as stack:
        verifiers = {name: stack.enter_context(oqs.Signature(name)) for name in SCHEMES}
        for panel in data['panels']:
            w = panel['wallets']
            messages = wallet_messages(w)
            require(panel['inputs_per_wallet'] * w == DEPOSITS, 'incorrect deposit count')
            require(sha(b''.join(messages)).hex() == panel['message_set_sha256'], 'message set mismatch')
            require(set(panel['rows']) == set(SCHEMES), 'scheme coverage mismatch')
            for name, row in panel['rows'].items():
                frame = bytes.fromhex(row['public_frame_hex'])
                require(len(frame) == row['frame_B'] and sha(frame).hex() == row['frame_sha256'], 'frame mismatch')
                receive(verifiers[name], frame, messages)
                stream = BytesIO(frame)
                require(read_size(stream) == w, 'wrong replay width')
                keys, signatures = [], []
                for _ in range(w):
                    keys.append(exact(stream, read_size(stream)))
                    signatures.append(exact(stream, read_size(stream)))
                require(len(set(keys)) == w, 'reused key within independent wallet panel')
                require(sum(map(len, keys)) == row['key_B'], 'key accounting mismatch')
                require(sum(map(len, signatures)) == row['signature_B'], 'signature accounting mismatch')
                require(row['framing_B'] == len(frame) - row['key_B'] - row['signature_B'], 'framing mismatch')
                samples = row['receiver_thread_ns']
                require(len(samples) == ROUNDS and all(type(t) is int and t > 0 for t in samples), 'invalid samples')
            require(compare(panel['rows']) == panel['paired_comparison'], 'paired comparison mismatch')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', type=Path)
    args = parser.parse_args()
    if args.replay:
        replay(args.replay)
        return
    result = measure()
    OUTPUT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=OUTPUT.parent, encoding='utf-8', delete=False) as target:
        pending = Path(target.name)
    try:
        pending.write_text(json.dumps(result, separators=(',', ':'), allow_nan=False) + '\n', encoding='utf-8')
        subprocess.run([sys.executable, str(Path(__file__).resolve()), '--replay', str(pending)], check=True)
        digest = sha(pending.read_bytes()).hex()
        os.replace(pending, OUTPUT)
    finally:
        pending.unlink(missing_ok=True)
    summary = {p['wallets']: {name: {'frame_B': r['frame_B'], 'median_receiver_ns': statistics.median(r['receiver_thread_ns'])} for name, r in p['rows'].items()} for p in result['panels']}
    print(json.dumps({'dataset': 'benchmarks/' + OUTPUT.name, 'sha256': digest, 'public_replay': 'passed', 'panels': summary}))


if __name__ == '__main__':
    main()
