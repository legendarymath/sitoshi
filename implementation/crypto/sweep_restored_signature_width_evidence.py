"""Check restored co-signer width evidence against Bitcoin Core's transaction decoder.

The wallet model takes a current, independently trusted checkpoint for one prior
transaction. Its roster covers every issuer that could sign each input. Each
issuer record covers every width it could have released through that checkpoint.
A seed clone outside that roster, or inability to establish checkpoint freshness,
requires the no-checkpoint path. This experiment measures serialized widths. The
witness strings are fixtures and are never submitted for script validation.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from urllib.request import Request, urlopen


DEFAULT, ALL = 64, 65
ISSUERS = ('wallet', 'replica')


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def find_daemon():
    locations = [os.environ.get('BITCOIND'), shutil.which('bitcoind'),
                 '/usr/local/bin/bitcoind', '/usr/bin/bitcoind']
    for root in (Path('/opt'), Path('/workspace/sitoshi'), Path('/workspace')):
        for pattern in ('bitcoin*/bin/bitcoind', 'bitcoin*/src/bitcoind', 'bin/bitcoind'):
            locations.extend(sorted(root.glob(pattern)))
    for location in filter(None, locations):
        path = Path(location)
        if path.is_file() and os.access(path, os.X_OK):
            return str(path.resolve())
    raise RuntimeError('bitcoind unavailable on PATH or in the pod Bitcoin installation')


@contextmanager
def regtest_rpc():
    daemon = find_daemon()
    with tempfile.TemporaryDirectory(prefix='sitoshi-width-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [daemon, '-regtest', '-server=1', '-listen=0', '-connect=0',
                '-discover=0', '-printtoconsole=0', '-rpcbind=127.0.0.1',
                f'-rpcport={port}', f'-datadir={directory}']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(directory, 'regtest', '.cookie')

        def rpc(method, rows):
            payload = [dict(jsonrpc='1.0', id=i, method=method, params=params)
                       for i, params in enumerate(rows)]
            auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            request = Request(f'http://127.0.0.1:{port}/', json.dumps(payload).encode(),
                              {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            with urlopen(request, timeout=15) as response:
                replies = json.load(response)
            by_id = {row['id']: row for row in replies}
            require(len(replies) == len(rows) and set(by_id) == set(range(len(rows))), 'incomplete RPC batch')
            for row in replies:
                if row['error'] is not None:
                    raise RuntimeError(str(row['error']))
            return [by_id[i]['result'] for i in range(len(rows))]

        try:
            deadline = time.monotonic() + 45
            while True:
                if proc.poll() is not None:
                    raise RuntimeError(f'isolated bitcoind exited with status {proc.returncode}')
                try:
                    chain = rpc('getblockchaininfo', [[]])[0]['chain']
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            require(chain == 'regtest', 'unexpected chain')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop', [[]])
                except (OSError, RuntimeError):
                    proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def transaction(n, mask):
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    inputs = []
    witnesses = []
    for i in range(n):
        prev = hashlib.sha256(f'fixture deposit {i}'.encode()).digest()
        inputs.append(prev + bytes(4) + b'\x00' + b'\xfd\xff\xff\xff')
        signature = hashlib.sha512(prev).digest()
        if mask & (1 << i):
            signature += b'\x01'
        witnesses.append(bytes([1, len(signature)]) + signature)
    output = struct.pack('<Q', 12000) + b'\x22\x51\x20' + hashlib.sha256(b'recipient').digest()
    body = bytes([n]) + b''.join(inputs) + b'\x01' + output
    stripped = version + body + locktime
    full = version + b'\x00\x01' + body + b''.join(witnesses) + locktime
    return stripped, full


def core_table(rpc, n):
    stripped, _ = transaction(n, 0)
    txid = hashlib.sha256(hashlib.sha256(stripped).digest()).digest()[::-1].hex()
    weights, vsizes, witness_ids = [], [], set()
    for first in range(0, 1 << n, 32):
        masks = range(first, first + 32)
        frames = [transaction(n, mask)[1] for mask in masks]
        decoded = rpc('decoderawtransaction', [[frame.hex(), True] for frame in frames])
        for mask, frame, row in zip(masks, frames, decoded):
            weight = 3 * len(stripped) + len(frame)
            widths = [len(bytes.fromhex(v['txinwitness'][0])) for v in row['vin']]
            require(widths == [DEFAULT + ((mask >> i) & 1) for i in range(n)], 'decoded widths')
            require(row['txid'] == txid and row['weight'] == weight, 'txid or weight mismatch')
            require(row['vsize'] == (weight + 3) // 4, 'Core vsize mismatch')
            weights.append(row['weight'])
            vsizes.append(row['vsize'])
            witness_ids.add(row['hash'])
    require(len(witness_ids) == 1 << n, 'witness fixture collision')
    require({w % 4 for w in weights} == set(range(4)), 'rounding coverage')
    return txid, weights[0], vsizes


def fingerprint(record):
    encoded = json.dumps(record, separators=(',', ':')).encode('ascii')
    return hashlib.sha256(b'Sitoshi/width-fixture/v1\x00' + encoded).digest()


def restored_credits(txid, n, anchor, backup):
    if anchor is None or anchor[0] != txid:
        return 0
    commitments = anchor[1]
    credits = 0
    for i in range(n):
        for issuer in ISSUERS:
            key = (i, issuer)
            record = backup.get(key)
            if record != (txid, i, issuer, (ALL,)):
                break
            if commitments.get(key) != fingerprint(record):
                break
        else:
            credits |= 1 << i
    return credits


def check_layout(rpc, n):
    txid, base, vsizes = core_table(rpc, n)
    full = (1 << n) - 1
    checked = 0
    unsafe_one_issuer_cases = 0
    largest_loss = 0
    for guaranteed in range(n + 1):
        prefix = (1 << guaranteed) - 1
        truth = [size for mask, size in enumerate(vsizes) if mask & prefix == prefix]
        actual_min = min(truth)
        latest, old = {}, {}
        for i in range(n):
            for issuer in ISSUERS:
                key = (i, issuer)
                widths = (ALL,) if issuer == 'wallet' or i < guaranteed else (DEFAULT, ALL)
                latest[key] = (txid, i, issuer, widths)
                old[key] = (txid, i, issuer, (ALL,))
        pins = {key: fingerprint(record) for key, record in latest.items()}
        anchor = (txid, pins)
        old_pins = {key: fingerprint(record) for key, record in old.items()}
        # A backup cannot supply its own freshness anchor. An old record whose
        # coverage still equals the current commitment remains usable.
        partial = dict(latest)
        partial.pop((0, 'replica'))
        moved = dict(latest)
        moved[0, 'replica'] = latest[1, 'replica']
        wrong_issuer = dict(latest)
        wrong_issuer[0, 'replica'] = latest[0, 'wallet']
        local_only = {key: record for key, record in latest.items() if key[1] == 'wallet'}
        cases = [('complete', anchor, latest, prefix), ('stale records', anchor, old, prefix),
                 ('one missing', anchor, partial, prefix & ~1), ('wrong input', anchor, moved, prefix & ~1),
                 ('wrong issuer', anchor, wrong_issuer, prefix & ~1), ('one wallet', anchor, local_only, 0),
                 ('freshness unavailable', None, old, 0), ('other transaction', ('00' * 32, pins), latest, 0)]
        for label, authority, image, expected in cases:
            credits = restored_credits(txid, n, authority, image)
            require(credits == expected, f'{label}: incorrect credited input set')
            bound = (base + credits.bit_count() + 3) // 4
            require(bound <= actual_min, f'{label}: restored vsize exceeds an eligible copy')
            if label == 'complete':
                require(bound == actual_min, 'complete archive missed attainable minimum')
            largest_loss = max(largest_loss, actual_min - bound)
            checked += 1
        # Positive controls for the two shortcuts: believing one issuer, and
        # trusting the restore image to vouch for its own generation.
        naive = (base + n + 3) // 4
        stale_credits = restored_credits(txid, n, (txid, old_pins), old)
        require(stale_credits == full, 'self-anchored control did not credit all inputs')
        if naive > actual_min:
            unsafe_one_issuer_cases += 1
    require(unsafe_one_issuer_cases > 0, 'rounding hid both unsafe shortcuts')
    return dict(inputs=n, decoded_encodings=len(vsizes), base_weight_wu=base,
                default_vsize=vsizes[0], all_vsize=vsizes[-1], restore_cases=checked,
                max_conservative_loss_vb=largest_loss,
                prefix_histories_overstated_by_each_shortcut=unsafe_one_issuer_cases)


def main():
    with regtest_rpc() as rpc:
        version = rpc('getnetworkinfo', [[]])[0]['subversion']
        results = [check_layout(rpc, n) for n in (8, 9)]
    print(json.dumps(dict(result='PASS', core=version, layouts=results,
                          scope='Serialized key-path witness widths and modeled restore evidence only.')))


if __name__ == '__main__':
    main()
