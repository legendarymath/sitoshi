"""Measure canonical SLH-DSA witness retrieval from a recent, known block.

The v2 program and signing digest are research fixtures. Stock Core validates
block inclusion and serves witness bytes. liboqs checks signature semantics.
All sockets use IPv4 loopback and the node has a fresh regtest datadir.
"""
import base64
import hashlib
import json
import os
import random
import secrets
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'slh128s_blocktxn_fallback_wire.json'
MAGIC = bytes.fromhex('fabfb5da')
PANELS = (1, 16, 32, 40, 64)
TX_COUNT = 64
HEADER = 24


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def hash256(data):
    return sha(sha(data))


def txid(data):
    return hash256(data)[::-1].hex()


def cs(n):
    if 0 <= n < 253:
        return bytes([n])
    if n <= 65535 and n >= 253:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('CompactSize outside fixture range')


def field(data):
    return cs(len(data)) + data


class RpcError(RuntimeError):
    def __init__(self, error):
        super().__init__(str(error))
        self.code = error['code']


@contextmanager
def private_node(folder):
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind missing from PATH')
    with socket.socket() as a, socket.socket() as b:
        a.bind(('127.0.0.1', 0))
        b.bind(('127.0.0.1', 0))
        rpc_port, peer_port = a.getsockname()[1], b.getsockname()[1]
    password = secrets.token_hex(24)
    config = folder / 'bitcoin.conf'
    config.write_text('rpcuser=bench\nrpcpassword=' + password + '\n')
    config.chmod(0o600)
    flags = [binary, '-regtest', '-server=1', '-listen=1', '-listenonion=0',
             '-discover=0', '-dnsseed=0', '-fixedseeds=0', '-connect=0',
             '-printtoconsole=0', '-datadir=' + str(folder),
             '-rpcport=' + str(rpc_port), '-bind=127.0.0.1:' + str(peer_port)]
    basic = base64.b64encode(('bench:' + password).encode()).decode()
    client = build_opener(ProxyHandler({}))

    def rpc(method, *params):
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        request = Request('http://127.0.0.1:' + str(rpc_port), data=body,
                          headers={'Authorization': 'Basic ' + basic, 'Content-Type': 'application/json'})
        try:
            with client.open(request, timeout=120) as response:
                result = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            with exc:
                result = json.load(exc, parse_float=Decimal)
        if result['error'] is not None:
            raise RpcError(result['error'])
        return result['result']

    with (folder / 'startup.log').open('wb') as log:
        process = subprocess.Popen(flags, stdout=log, stderr=log)
        try:
            deadline = time.monotonic() + 60
            while time.monotonic() < deadline:
                if process.poll() is not None:
                    raise RuntimeError((folder / 'startup.log').read_text(errors='replace')[-2000:])
                try:
                    info = rpc('getblockchaininfo')
                    break
                except RpcError as exc:
                    if exc.code != -28:
                        raise
                except (URLError, ConnectionError):
                    pass
                time.sleep(0.1)
            else:
                raise TimeoutError('private regtest RPC startup')
            require(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected a fresh regtest chain')
            yield rpc, peer_port
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def exact(sock, n):
    data = bytearray()
    while len(data) < n:
        chunk = sock.recv(n - len(data))
        if not chunk:
            raise EOFError('regtest peer closed the connection')
        data.extend(chunk)
    return bytes(data)


def send(sock, command, payload=b''):
    header = MAGIC + command.encode().ljust(12, b'\x00') + struct.pack('<I', len(payload)) + hash256(payload)[:4]
    frame = header + payload
    sock.sendall(frame)
    return len(frame)


def receive(sock):
    header = exact(sock, HEADER)
    require(header[:4] == MAGIC, 'wrong regtest message magic')
    size = struct.unpack_from('<I', header, 16)[0]
    require(size <= 4_000_000, 'unexpected peer response length')
    data = exact(sock, size)
    require(hash256(data)[:4] == header[20:24], 'bad Bitcoin message checksum')
    return header[4:16].rstrip(b'\x00').decode(), data, len(header) + len(data)


def wait_for(sock, target):
    for _ in range(64):
        name, payload, size = receive(sock)
        if name == target:
            return payload, size
        if name == 'ping':
            send(sock, 'pong', payload)
    raise RuntimeError('expected message missing: ' + target)


def handshake(sock, port, height):
    address = struct.pack('<Q', 9) + bytes(10) + b'\xff\xff\x7f\x00\x00\x01' + struct.pack('>H', port)
    version = struct.pack('<iQq', 70016, 9, int(time.time())) + address * 2 + secrets.token_bytes(8)
    send(sock, 'version', version + field(b'/sitoshi-bench/') + struct.pack('<iB', height, 0))
    peer, _ = wait_for(sock, 'version')
    require(struct.unpack_from('<i', peer)[0] >= 70016, 'peer protocol too old')
    send(sock, 'wtxidrelay')
    send(sock, 'verack')
    wait_for(sock, 'verack')
    send(sock, 'sendcmpct', struct.pack('<BQ', 0, 2))
    nonce = secrets.token_bytes(8)
    send(sock, 'ping', nonce)
    pong, _ = wait_for(sock, 'pong')
    require(pong == nonce, 'peer handshake barrier failed')


def mine_payments(rpc, oqs, algorithm):
    with oqs.Signature(algorithm) as signer, oqs.Signature(algorithm) as verifier:
        key = signer.generate_keypair()
        require(len(key) == 32, 'unexpected public key size')
        script = b'\x52\x20' + sha(key)
        descriptor = rpc('getdescriptorinfo', 'raw(' + script.hex() + ')')['descriptor']
        funding = rpc('generatetodescriptor', TX_COUNT + 101, descriptor)
        destination = rpc('decodescript', script.hex())['address']
        fixtures = []
        for block in funding[:TX_COUNT]:
            coinbase = rpc('getblock', block, 2)['tx'][0]
            output, = [v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == script.hex()]
            amount = int(Decimal(output['value']) * 100_000_000)
            outpoint = bytes.fromhex(coinbase['txid'])[::-1] + struct.pack('<I', output['n'])
            inputs = cs(1) + outpoint + field(b'') + bytes.fromhex('ffffffff')
            outputs = cs(1) + struct.pack('<Q', amount - 10000) + field(script)
            version = struct.pack('<i', 2)
            locktime = bytes(4)
            stripped = version + inputs + outputs + locktime
            digest = sha(b'Sitoshi/regtest/blocktxn/payment/v1\x00' + struct.pack('<Q', amount) + field(script) + stripped)
            signature = signer.sign(digest)
            require(len(signature) == 7856 and verifier.verify(digest, signature, key), 'SLH fixture failed')
            witness = cs(2) + field(signature) + field(key)
            full = version + b'\x00\x01' + inputs + outputs + witness + locktime
            fixtures.append((stripped, full))
    block_id = rpc('generateblock', destination, [full.hex() for _, full in fixtures])['hash']
    block = rpc('getblock', block_id, 2)
    require(len(block['tx']) == TX_COUNT + 1, 'unexpected transaction count')
    rows = []
    for index, ((stripped, full), decoded) in enumerate(zip(fixtures, block['tx'][1:]), 1):
        require(decoded['txid'] == txid(stripped) and decoded['hash'] == txid(full), 'Core identity mismatch')
        require(decoded['weight'] == len(stripped) * 3 + len(full), 'Core weight mismatch')
        rows.append({'index': index, 'txid': decoded['txid'], 'wtxid': decoded['hash'],
                     'full_B': len(full), 'stripped_B': len(stripped), 'core_weight': decoded['weight']})
    return block_id, block['height'], [full for _, full in fixtures], rows


def index_bytes(indexes):
    previous = -1
    parts = []
    for index in indexes:
        require(previous < index <= TX_COUNT, 'invalid block position')
        parts.append(cs(index - previous - 1))
        previous = index
    return b''.join(parts)


def fetch(sock, block_hash, full, indexes):
    count = cs(len(indexes))
    request_size = send(sock, 'getblocktxn', block_hash + count + index_bytes(indexes))
    payload, response_size = wait_for(sock, 'blocktxn')
    expected = block_hash + count + b''.join(full[i - 1] for i in indexes)
    require(payload == expected, 'served block hash, order or canonical witness bytes differ')
    return {'request_B': request_size, 'response_B': response_size, 'response_sha256': sha(payload).hex()}


def totals(records):
    return {key: sum(r[key] for r in records) for key in ('request_B', 'response_B')}


def run():
    import oqs
    enabled = oqs.get_enabled_sig_mechanisms()
    def normalized(name):
        return ''.join(ch for ch in name.upper() if ch.isalnum())
    algorithm = next((name for name in enabled if normalized(name) in
                      {'SLHDSAPURESHA2128S', 'SLHDSASHA2128S'}), None)
    require(algorithm, 'pure SLH-DSA SHA2-128s unavailable in liboqs')
    with tempfile.TemporaryDirectory(prefix='sitoshi-blocktxn-') as folder, private_node(Path(folder)) as (rpc, port):
        core = rpc('getnetworkinfo')
        block_id, height, full, rows = mine_payments(rpc, oqs, algorithm)
        block_hash = bytes.fromhex(block_id)[::-1]
        order = list(range(1, TX_COUNT + 1))
        random.Random(2250).shuffle(order)
        panels = []
        with socket.create_connection(('127.0.0.1', port), timeout=30) as sock:
            handshake(sock, port, height)
            singles = [fetch(sock, block_hash, full, [i]) for i in range(1, TX_COUNT + 1)]
            for size in PANELS:
                indexes = sorted(order[:size])
                grouped = fetch(sock, block_hash, full, indexes)
                separate = totals([singles[i - 1] for i in indexes])
                wire = grouped['request_B'] + grouped['response_B']
                panels.append({'indexes': indexes, 'single_requests': separate, 'batched': grouped,
                               'batched_total_B': wire, 'saved_by_batching_B': sum(separate.values()) - wire,
                               'signature_only_B': 7856 * size, 'batched_above_signature_only_B': wire - 7856 * size})
    return {'schema': 1, 'core': core['subversion'], 'protocol': core['protocolversion'],
            'algorithm': algorithm, 'liboqs': str(oqs.oqs_version()), 'block_hash': block_id, 'height': height,
            'transactions': rows, 'singleton_transfers': singles, 'panels': panels,
            'scope': 'Known recent block and positions. Counts application bytes of getblocktxn and blocktxn over Bitcoin v1 transport. Excludes discovery, handshake, TCP/IP and retransmissions. One independently signed payment per coinbase, one shared signing key, experimental v2 program and fixture digest. Core provides consensus inclusion, identities and P2P service. liboqs verifies the signatures. Subsets are deterministic workload selections.'}


def validate(data):
    rows, singles, panels = data['transactions'], data['singleton_transfers'], data['panels']
    require(data['schema'] == 1 and len(rows) == len(singles) == TX_COUNT, 'receipt dimensions')
    require([r['index'] for r in rows] == list(range(1, TX_COUNT + 1)), 'block order')
    require(len({r['txid'] for r in rows}) == len({r['wtxid'] for r in rows}) == TX_COUNT, 'duplicate identity')
    for row, transfer in zip(rows, singles):
        require(row['txid'] != row['wtxid'] and row['core_weight'] == 3 * row['stripped_B'] + row['full_B'], 'witness accounting')
        require(transfer['request_B'] == HEADER + 32 + 2, 'singleton request')
        require(transfer['response_B'] == HEADER + 32 + 1 + row['full_B'], 'singleton response')
    require(tuple(len(p['indexes']) for p in panels) == PANELS, 'panel sizes')
    for panel in panels:
        ids = panel['indexes']
        require(ids == sorted(set(ids)) and min(ids) >= 1 and max(ids) <= TX_COUNT, 'panel indexes')
        n = len(ids)
        separate = totals([singles[i - 1] for i in ids])
        request = HEADER + 32 + 1 + n
        response = HEADER + 32 + 1 + sum(rows[i - 1]['full_B'] for i in ids)
        require(panel['single_requests'] == separate, 'individual transfer totals')
        require(panel['batched']['request_B'] == request and panel['batched']['response_B'] == response, 'grouped wire sizes')
        require(panel['batched_total_B'] == request + response, 'round-trip bytes')
        require(panel['saved_by_batching_B'] == sum(separate.values()) - request - response == 114 * (n - 1), 'framing delta')
        require(panel['signature_only_B'] == n * 7856 and panel['batched_above_signature_only_B'] == request + response - n * 7856, 'signature baseline')


def main():
    if sys.argv[1:] == ['--check']:
        mode = 'receipt_replay'
        data = json.loads(DATA.read_text())
        validate(data)
    else:
        require(not sys.argv[1:], 'usage: run with no arguments or --check')
        mode = 'live_regtest'
        data = run()
        validate(data)
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', dir=DATA.parent, delete=False) as stream:
            tmp = Path(stream.name)
            json.dump(data, stream, indent=2, sort_keys=True)
            stream.write('\n')
        try:
            validate(json.loads(tmp.read_text()))
            os.replace(tmp, DATA)
        finally:
            tmp.unlink(missing_ok=True)
    focus, = [p for p in data['panels'] if len(p['indexes']) == 40]
    print(json.dumps({'status': 'PASS', 'mode': mode, 'core': data['core'], 'dataset': str(DATA.relative_to(ROOT)),
                      'sha256': sha(DATA.read_bytes()).hex(), 'panel_40': focus}, sort_keys=True))


if __name__ == '__main__':
    main()
