"""Measure address discovery and exact subtree openings against confirmed regtest UTXOs."""
import hashlib
import hmac
import http.client
import json
import os
import random
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path


DEPTH = 8
WINDOW = 1 << DEPTH
GAP = 20
VALUE = 10000
FORMATS = ('p2wsh', 'v2_32_program')
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'tree_opening_wallet_recovery.json'


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def layouts():
    first = list(range(16))
    return {
        'aligned': list(range(32)),
        'shifted_one': list(range(1, 33)),
        'alternating': list(range(0, 64, 2)),
        'gap_19': first + list(range(35, 51)),
        'gap_20': first + list(range(36, 52)),
        'scattered': sorted(random.Random(10302).sample(range(WINDOW), 32)),
    }


def child(seed, direction):
    return hmac.digest(seed, b'Sitoshi/recovery-fixture/child/' + bytes([direction]), 'sha256')


def make_tree(label):
    nodes = {(0, 0): sha(b'public-regtest-fixture/' + label.encode())}
    for level in range(DEPTH):
        for pos in range(1 << level):
            for direction in (0, 1):
                nodes[level + 1, 2 * pos + direction] = child(nodes[level, pos], direction)
    return nodes


def script_for(seed, form):
    if form == 'p2wsh':
        return b'\x00\x20' + sha(b'\x20' + seed + b'\x75\x51')
    # An opaque witness-v2 program exercises the funding envelope and Core's UTXO index.
    # It carries no assertion about an enrolled BIP 360 spend policy.
    return b'\x52\x20' + sha(b'recovery-fixture/v2/' + seed)


def opening_stats(indices, tree):
    wanted = set(indices)
    frontier = {(DEPTH, i) for i in wanted}
    for level in range(DEPTH, 0, -1):
        for left in range(0, 1 << level, 2):
            pair = {(level, left), (level, left + 1)}
            if pair <= frontier:
                frontier.difference_update(pair)
                frontier.add((level - 1, left // 2))

    # Rebuild leaves using only the public node positions and the disclosed seeds.
    stack = [(level, pos, tree[level, pos]) for level, pos in sorted(frontier)]
    opened = {}
    derivations = 0
    while stack:
        level, pos, seed = stack.pop()
        if level == DEPTH:
            check(pos not in opened, 'overlapping openings')
            opened[pos] = seed
        else:
            for direction in (0, 1):
                stack.append((level + 1, 2 * pos + direction, child(seed, direction)))
                derivations += 1
    check(set(opened) == wanted, 'opened an unselected position or omitted a deposit')
    check(all(seed == tree[DEPTH, i] for i, seed in opened.items()), 'seed mismatch')
    check(derivations == 2 * (len(wanted) - len(frontier)), 'derivation count mismatch')
    return {'flat_seed_payload_B': sum(len(tree[DEPTH, i]) for i in wanted),
            'tree_seed_payload_B': sum(len(tree[node]) for node in frontier),
            'tree_openings': len(frontier), 'expand_child_hmac_calls': derivations,
            'frontier_level_position': [list(node) for node in sorted(frontier)]}


def discover(utxos, gap):
    found = []
    unused = 0
    for pos in range(WINDOW):
        if pos in utxos:
            unused = 0
            found.append(pos)
        else:
            unused += 1
        if gap is not None and unused == gap:
            return found, pos + 1
    return found, WINDOW


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def funding_tx(txid, outputs):
    vin = bytes.fromhex(txid)[::-1] + struct.pack('<I', 0) + b'\x00' + bytes.fromhex('ffffffff')
    txouts = b''.join(struct.pack('<Q', value) + compact(len(script)) + script for value, script in outputs)
    return struct.pack('<I', 2) + b'\x01' + vin + compact(len(outputs)) + txouts + bytes(4)


class Node:
    def __init__(self, directory):
        from base64 import b64encode
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        if not binary:
            raise RuntimeError('bitcoind unavailable on this runner')
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        password = os.urandom(24).hex()
        self.auth = 'Basic ' + b64encode(('bench:' + password).encode()).decode()
        self.process = subprocess.Popen([binary, '-datadir=' + directory, '-regtest', '-server',
            '-listen=0', '-connect=0', '-dnsseed=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1',
            '-rpcport=' + str(self.port), '-rpcuser=bench', '-rpcpassword=' + password,
            '-printtoconsole=0'])

    def rpc(self, method, *params):
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=45)
        try:
            body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params})
            conn.request('POST', '/', body, {'Authorization': self.auth, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read(), parse_float=Decimal)
        finally:
            conn.close()
        if reply['error']:
            raise RuntimeError(str(reply['error']))
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            if self.process.poll() is not None:
                raise RuntimeError('private regtest node exited during startup')
            try:
                return self.rpc('getnetworkinfo')['subversion']
            except (OSError, RuntimeError):
                time.sleep(0.15)
        raise RuntimeError('private regtest node failed to become ready')

    def close(self):
        if self.process.poll() is not None:
            return
        self.process.terminate()
        try:
            self.process.wait(timeout=10)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()


def measure(node):
    version = node.ready()
    cases = layouts()
    trees = {name: make_tree(name) for name in cases}
    catalog = {}
    outputs = []
    expected = {}
    for name, positions in cases.items():
        for form in FORMATS:
            for pos in range(WINDOW):
                script = script_for(trees[name][DEPTH, pos], form)
                check(script.hex() not in catalog, 'script collision')
                catalog[script.hex()] = (name, form, pos)
                if pos in positions:
                    expected[name, form, pos] = len(outputs)
                    outputs.append((VALUE, script))

    miner = node.rpc('getdescriptorinfo', 'raw(51)')['descriptor']
    blocks = node.rpc('generatetodescriptor', 101, miner)
    coinbase = node.rpc('getblock', blocks[0], 2)['tx'][0]
    prev = coinbase['vout'][0]
    check(prev['scriptPubKey']['hex'] == '51', 'unexpected regtest coinbase script')
    change = int(prev['value'] * 100000000) - sum(v for v, _ in outputs) - 10000
    check(change > 0, 'insufficient fixture funding')
    wire = funding_tx(coinbase['txid'], outputs + [(change, b'\x51')])
    txid = sha(sha(wire))[::-1].hex()
    tip = node.rpc('generateblock', miner, [wire.hex()])['hash']
    check(txid in node.rpc('getblock', tip, 1)['tx'], 'funding tx absent from block')
    scan = node.rpc('scantxoutset', 'start', ['raw(' + script + ')' for script in catalog])
    check(scan['success'] and scan['bestblock'] == tip, 'scan snapshot mismatch')
    observed = {}
    for utxo in scan['unspents']:
        key = catalog[utxo['scriptPubKey']]
        check(key not in observed and utxo['txid'] == txid, 'unexpected outpoint')
        check(utxo['vout'] == expected[key], 'wrong output index')
        sats = int(utxo['amount'] * 100000000)
        check(sats == VALUE, 'wrong funding amount')
        observed[key] = sats
    check(set(observed) == set(expected), 'UTXO receipt differs from funding plan')

    rows = []
    for name, positions in cases.items():
        by_form = {form: {p: v for (n, f, p), v in observed.items() if n == name and f == form}
                   for form in FORMATS}
        check(by_form[FORMATS[0]] == by_form[FORMATS[1]], 'funding envelope changed discovery')
        utxos = by_form[FORMATS[1]]
        for policy, limit in [('gap_20', GAP), ('retained_range', None)]:
            found, probes = discover(utxos, limit)
            missed = sorted(set(utxos) - set(found))
            if limit is None or name in ('aligned', 'shifted_one', 'alternating', 'gap_19'):
                check(found == positions, name + ' should recover every position')
            if limit == GAP and name == 'gap_20':
                check(found == list(range(16)) and probes == 36, 'gap boundary off by one')
            stats = opening_stats(found, trees[name])
            if name in ('aligned', 'alternating'):
                check(stats['tree_openings'] == (1 if name == 'aligned' else 32), 'cover control failed')
            rows.append({'wallet': name, 'policy': policy, 'positions_probed': probes,
                         'recovered_positions': found, 'missed_positions': missed,
                         'recovered_sats_per_format': sum(utxos[i] for i in found),
                         'missed_sats_per_format': sum(utxos[i] for i in missed), **stats})

    return {'schema_version': 1, 'bitcoin_core': version, 'network': 'regtest',
            'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'funding_txid': txid,
            'funding_block': tip, 'scanned_height': scan['height'], 'confirmed_outputs': len(observed),
            'funded_positions': cases, 'script_formats': list(FORMATS), 'issued_range_per_wallet': WINDOW,
            'funding_vout_by_wallet_format': {name: {form: [expected[name, form, i] for i in positions]
                for form in FORMATS} for name, positions in cases.items()}, 'rows': rows,
            'scope': 'Bitcoin Core scans the complete descriptor set once. The two wallet discovery policies replay its confirmed unspent outputs in address order. Every funded deposit remains unspent. Seeds and scripts are public fixture data. Byte counts exclude node positions, witness framing, signatures and transaction overhead. No PQ spending rule is activated.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-tree-restore-') as directory:
        node = Node(directory)
        try:
            receipt = measure(node)
        finally:
            node.close()
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
        json.dump(receipt, out, indent=2, allow_nan=False)
        out.write('\n')
    try:
        os.replace(out.name, DATA)
    finally:
        Path(out.name).unlink(missing_ok=True)
    for row in receipt['rows']:
        print(row['wallet'], row['policy'], 'found', len(row['recovered_positions']),
              'missed_sat', row['missed_sats_per_format'], 'openings', row['tree_openings'],
              'seed_payload_B', row['tree_seed_payload_B'])
    print('PASS', receipt['bitcoin_core'], receipt['confirmed_outputs'], 'confirmed outputs', DATA)


if __name__ == '__main__':
    main()
