"""Measure complete cached-key consolidation relay on an isolated Bitcoin Core regtest.

SG v1 is an experimental transport for a restricted transaction shape. It pins
version 2, final sequences, empty scriptSigs, locktime zero and one output. Each
parent contributes vouts 0..count-1 in that order. The peer needs confirmed
prevouts and an authenticated key cache, but needs no prior spend template.
Core checks ordinary v16 carrier consensus. liboqs checks the fixture's payment
statement separately. This does not activate a PQ leaf or implement BIP341.
"""
import argparse
import base64
import hashlib
import io
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import ExitStack, contextmanager
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

N = 256
LIMIT = 50_000
BLOCK_LIMIT = 4_000_000
VALUE = 25_000
FEE = 2_000
SUITES = {'MAYO-2': 1, 'Falcon-padded-512': 2}
DATA = Path(__file__).resolve().parents[2] / 'benchmarks/mayo2_grouped_funding_relay.json'


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def u32(x):
    return struct.pack('<I', x)


def cs(n):
    if 0 <= n < 253:
        return bytes([n])
    if n <= 65535 and n >= 253:
        return bytes([253]) + struct.pack('<H', n)
    raise ValueError('CompactSize outside fixture domain')


def take(stream, n):
    data = stream.read(n)
    require(len(data) == n, 'truncated relay')
    return data


def read_cs(stream):
    n = take(stream, 1)[0]
    if n < 253:
        return n
    require(n == 253, 'oversized CompactSize')
    n = int.from_bytes(take(stream, 2), 'little')
    require(n >= 253, 'nonminimal CompactSize')
    return n


def field(data):
    return cs(len(data)) + data


def output(value, script):
    return struct.pack('<Q', value) + field(script)


MINE_SCRIPT = bytes([0, 32]) + sha(bytes([81]))
DEST = output(N * VALUE - FEE, MINE_SCRIPT)


def tx(inputs, outputs, witnesses=None):
    vin = b''.join(parent + u32(index) + bytes(1) + u32(0xffffffff) for parent, index in inputs)
    body = cs(len(inputs)) + vin + cs(len(outputs)) + b''.join(outputs)
    if witnesses is None:
        return u32(2) + body + u32(0)
    require(len(witnesses) == len(inputs), 'witness arity')
    stacks = b''.join(cs(len(stack)) + b''.join(map(field, stack)) for stack in witnesses)
    return u32(2) + bytes([0, 1]) + body + stacks + u32(0)


def partition(k):
    small, extra = divmod(N, k)
    return [small + (i < extra) for i in range(k)]


def header(suite):
    return b'SG' + bytes([1, SUITES[suite]])


def encode(suite, groups, destination, signatures):
    refs = b''.join(parent + cs(count) for parent, count in groups)
    return header(suite) + cs(len(groups)) + refs + destination + b''.join(signatures)


def decode(frame, suite, width):
    stream = io.BytesIO(frame)
    require(take(stream, 4) == header(suite), 'suite/version mismatch')
    k = read_cs(stream)
    require(1 <= k <= N, 'parent count')
    inputs, seen = [], set()
    for _ in range(k):
        parent, count = take(stream, 32), read_cs(stream)
        require(parent not in seen and 1 <= count <= N - len(inputs), 'invalid parent run')
        seen.add(parent)
        inputs.extend((parent, i) for i in range(count))
    require(len(inputs) == N, 'input count')
    value = int.from_bytes(take(stream, 8), 'little')
    size = read_cs(stream)
    require(size <= 10000, 'output script length')
    destination = output(value, take(stream, size))
    signatures = [take(stream, width) for _ in inputs]
    require(stream.read(1) == b'', 'trailing relay data')
    return inputs, destination, signatures


def messages(suite, inputs, destination, prevouts):
    stripped = tx(inputs, [destination])
    spent = b''.join(output(*prevouts[point]) for point in inputs)
    root = sha(b'Sitoshi/SG1/fixture/payment' + header(suite) + stripped + spent)
    return [sha(root + u32(i)) for i in range(len(inputs))]


def sweep(suite, width):
    # Exercise the actual encoder for every partition. The parent IDs and
    # signature contents have fixed widths; their values cannot change size.
    signatures = [bytes(width)] * N
    return [len(encode(suite, [(u32(i) + bytes(28), n) for i, n in enumerate(partition(k))], DEST, signatures)) for k in range(1, N + 1)]


def case_counts(sizes):
    fits = [k for k, size in enumerate(sizes, 1) if size <= LIMIT]
    counts = {1, N}
    if fits:
        counts.update([max(fits), min(N, max(fits) + 1)])
    return sorted(counts)


@contextmanager
def regtest():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'bitcoind required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-sg1-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-datadir=' + directory, '-server=1', '-listen=0', '-networkactive=0', '-disablewallet=1', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-rpcport=' + str(port), '-printtoconsole=0']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(directory) / 'regtest' / '.cookie'

        def rpc(method, *params):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            req = Request('http://127.0.0.1:' + str(port), json.dumps({'jsonrpc': '1.0', 'id': 'sg', 'method': method, 'params': params}).encode(), {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(req, timeout=180) as reply:
                    result = json.load(reply, parse_float=Decimal)
            except HTTPError as exc:
                raise RuntimeError(method + ' ' + exc.read(2000).decode()) from exc
            require(result['error'] is None, str(result['error']))
            return result['result']

        try:
            end = time.monotonic() + 45
            while True:
                require(proc.poll() is None, 'isolated bitcoind exited during startup')
                try:
                    if rpc('getblockchaininfo')['chain'] == 'regtest':
                        break
                except (FileNotFoundError, URLError, RuntimeError):
                    pass
                require(time.monotonic() < end, 'regtest RPC startup timeout')
                time.sleep(0.15)
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except (OSError, ValueError, RuntimeError):
                    proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def mine(rpc, addr, transactions):
    return rpc('generateblock', addr, [raw.hex() for raw in transactions])['hash']


def mature_output(rpc, height):
    block = rpc('getblock', rpc('getblockhash', height), 2)
    coin = block['tx'][0]
    out = next(v for v in coin['vout'] if bytes.fromhex(v['scriptPubKey']['hex']) == MINE_SCRIPT)
    return (bytes.fromhex(coin['txid'])[::-1], out['n']), int(out['value'] * 100_000_000)


def fund(rpc, addr, height, counts, keys):
    point, amount = mature_output(rpc, height)
    values = [n * VALUE + FEE for n in counts]
    change = amount - sum(values) - FEE
    require(change > 0, 'splitter change')
    outs = [output(v, MINE_SCRIPT) for v in values + [change]]
    true_witness = [[bytes([81])]]
    mine(rpc, addr, [tx([point], outs, true_witness)])
    splitter = hash256(tx([point], outs))
    groups, parents, offset = [], [], 0
    for i, n in enumerate(counts):
        outputs = [output(VALUE, bytes([96, 32]) + sha(key)) for key in keys[offset:offset+n]]
        points = [(splitter, i)]
        groups.append((hash256(tx(points, outputs)), n))
        parents.append(tx(points, outputs, true_witness))
        offset += n
    block_hash = mine(rpc, addr, parents)
    # Resolve the receiver's prevouts from Core's confirmed transactions.
    prevouts = {}
    for parent in rpc('getblock', block_hash, 2)['tx'][1:]:
        parent_id = bytes.fromhex(parent['txid'])[::-1]
        for v in parent['vout']:
            prevouts[parent_id, v['n']] = int(v['value'] * 100_000_000), bytes.fromhex(v['scriptPubKey']['hex'])
    require(len(prevouts) == N, 'confirmed funding output count')
    return groups, prevouts, block_hash


def run_case(rpc, addr, height, suite, signers, keys, verifier, width, k):
    groups, confirmed, funding_hash = fund(rpc, addr, height, partition(k), keys)
    points = [(parent, i) for parent, n in groups for i in range(n)]
    sender_prevouts = {p: (VALUE, bytes([96, 32]) + sha(key)) for p, key in zip(points, keys)}
    require(sender_prevouts == confirmed, 'funding mismatch against Core')
    digests = messages(suite, points, DEST, sender_prevouts)
    signatures = [s.sign(m) for s, m in zip(signers, digests)]
    require(all(len(s) == width for s in signatures), 'variable-width signature')
    packet = encode(suite, groups, DEST, signatures)
    for damaged in (packet[:-1], packet + bytes(1)):
        try:
            decode(damaged, suite, width)
        except ValueError:
            continue
        raise ValueError('invalid framing accepted')
    decoded, destination, sigs = decode(packet, suite, width)
    cache = {sha(key): key for key in keys}
    resolved = []
    for point in decoded:
        spk = confirmed[point][1]
        require(spk[:2] == bytes([96, 32]) and len(spk) == 34, 'carrier program')
        resolved.append(cache[spk[2:]])
    receiver_messages = messages(suite, decoded, destination, confirmed)
    require(all(verifier.verify(m, s, key) for m, s, key in zip(receiver_messages, sigs, resolved)), 'native authorization failed')
    changed = output(N * VALUE - FEE - 1, MINE_SCRIPT)
    require(not verifier.verify(messages(suite, decoded, changed, confirmed)[0], sigs[0], resolved[0]), 'changed amount accepted')
    raw = tx(decoded, [destination], list(zip(sigs, resolved)))
    sender = tx(points, [DEST], list(zip(signatures, keys)))
    require(raw == sender, 'receiver reconstruction differs')
    block_hash = mine(rpc, addr, [raw])
    block = rpc('getblock', block_hash, 2)
    require(len(block['tx']) == 2, 'spend block transaction count')
    spend = block['tx'][1]
    stripped = tx(decoded, [destination])
    require(bytes.fromhex(spend['txid'])[::-1] == hash256(stripped), 'Core txid mismatch')
    require(bytes.fromhex(spend['hash'])[::-1] == hash256(raw), 'Core wtxid mismatch')
    require(rpc('getrawtransaction', spend['txid'], False, block_hash) == raw.hex(), 'Core transaction bytes differ')
    require(block['weight'] == 3 * block['strippedsize'] + block['size'], 'Core block weight mismatch')
    return {'parents': k, 'funding_block': funding_hash, 'spend_block': block_hash, 'txid': spend['txid'], 'wtxid': spend['hash'], 'verified': len(sigs), 'relay_B': len(packet), 'relay_sha256': sha(packet).hex(), 'stripped_tx_B': len(stripped), 'canonical_tx_B': len(raw), 'tx_WU': spend['weight'], 'block_WU': block['weight'], 'cache_key_payload_B': sum(map(len, resolved)), 'all_key_payload_plus_relay_B': len(packet) + sum(map(len, resolved)), 'within_relay_limit': len(packet) <= LIMIT}


def validate(report):
    require(report['schema'] == 1 and set(report['panels']) == set(SUITES), 'receipt schema')
    for suite, panel in report['panels'].items():
        width, key_width = panel['sig_B'], panel['pk_B']
        sizes = sweep(suite, width)
        require(sizes == panel['relay_B_by_parent_count_1_to_256'], 'sweep replay')
        fits = [k for k, n in enumerate(sizes, 1) if n <= LIMIT]
        require(panel['largest_fitting_parent_count'] == max(fits, default=0), 'relay cutoff')
        require([r['parents'] for r in panel['mined']] == case_counts(sizes), 'missing mined boundary')
        for row in panel['mined']:
            size = sizes[row['parents'] - 1]
            require(row['relay_B'] == size and row['within_relay_limit'] == (size <= LIMIT), 'mined relay size')
            require(row['verified'] == N and row['cache_key_payload_B'] == N * key_width, 'key accounting')
            require(row['all_key_payload_plus_relay_B'] == size + N * key_width, 'preload accounting')
            require(row['tx_WU'] == 3 * row['stripped_tx_B'] + row['canonical_tx_B'], 'transaction weight')
            require(row['tx_WU'] < row['block_WU'] <= BLOCK_LIMIT, 'mined block weight')


def live():
    import oqs
    report = {'schema': 1, 'inputs': N, 'relay_limit_B': LIMIT, 'panels': {}, 'scope': 'Cached full public keys, confirmed prevouts, consecutive vouts per parent, one consolidation output. Packet payload excludes network envelope. Preload column counts raw key payload only. Stock v16 carrier block weight; fixture authorizations independently verified by liboqs. No PQ consensus CPU charge applied.'}
    with regtest() as rpc:
        report['core'] = rpc('getnetworkinfo')['subversion']
        report['liboqs'] = oqs.oqs_version()
        addr = rpc('decodescript', MINE_SCRIPT.hex())['address']
        rpc('generatetoaddress', 110, addr)
        height = 1
        for suite in SUITES:
            with ExitStack() as stack:
                signers = [stack.enter_context(oqs.Signature(suite)) for _ in range(N)]
                keys = [s.generate_keypair() for s in signers]
                require(len(set(keys)) == N and len(set(map(len, keys))) == 1, 'independent fixed-width keys')
                verifier = stack.enter_context(oqs.Signature(suite))
                width = len(signers[0].sign(b'SG1 width probe'))
                sizes = sweep(suite, width)
                rows = []
                for k in case_counts(sizes):
                    rows.append(run_case(rpc, addr, height, suite, signers, keys, verifier, width, k))
                    height += 1
                fits = [k for k, n in enumerate(sizes, 1) if n <= LIMIT]
                report['panels'][suite] = {'pk_B': len(keys[0]), 'sig_B': width, 'relay_B_by_parent_count_1_to_256': sizes, 'largest_fitting_parent_count': max(fits, default=0), 'mined': rows}
    validate(report)
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False, encoding='utf-8') as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write(chr(10))
    os.replace(out.name, DATA)
    return report


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    replay = parser.parse_args().replay
    report = json.loads(DATA.read_text(encoding='utf-8')) if replay else live()
    validate(report)
    summary = {s: {'largest_fitting_parent_count': p['largest_fitting_parent_count'], 'mined': [[r['parents'], r['relay_B'], r['block_WU']] for r in p['mined']], 'preloaded_key_B': p['mined'][0]['cache_key_payload_B']} for s, p in report['panels'].items()}
    print(json.dumps({'status': 'PASS', 'mode': 'receipt_arithmetic' if replay else 'live_core_and_liboqs', 'dataset': DATA.name, 'sha256': sha(DATA.read_bytes()).hex(), 'panels': summary}, sort_keys=True))
