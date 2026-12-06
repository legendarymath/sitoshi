"""Measure BIP339 mempool refetch traffic from a private Bitcoin Core node.

Core enforces an ordinary P2WSH carrier. The harness checks the SLH signature.
The digest is fixture-specific. Timing, compact-packet decoding, peer discovery,
and the initial inventory exchange are outside the measured transfer.
"""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import ExitStack, contextmanager
from urllib.error import HTTPError
from urllib.request import Request, urlopen

import oqs


COUNT = 40
MAGIC = bytes.fromhex('fabfb5da')
WTX = 5
ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/slh128s_mempool_wtxid_refetch_wire.json'
DOMAIN = b'Sitoshi/mempool-refetch/payment/v1\x00'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def double(data):
    return sha(sha(data))


def u32(n):
    return struct.pack('<I', n)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + u32(n)


def field(data):
    return compact(len(data)) + data


def witness_script(i, pk):
    commitment = sha(b'Sitoshi/refetch/carrier/v1' + pk + u32(i))
    return b'\x20' + commitment + b'\x75' + b'\x75' * 99 + b'\x51'


def address(script):
    # BIP173 witness v0, 32-byte SHA256 witness program, regtest HRP.
    alphabet = 'qpzry9x8gf2tvdw0s3jn54khce6mua7l'
    hrp = 'bcrt'
    program = sha(script)
    bits = ''.join(format(x, '08b') for x in program) + '0000'
    words = [0] + [int(bits[i:i + 5], 2) for i in range(0, len(bits), 5)]
    expanded = [ord(c) >> 5 for c in hrp] + [0] + [ord(c) & 31 for c in hrp]
    generators = (0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3)
    chk = 1
    for word in expanded + words + [0] * 6:
        top = chk >> 25
        chk = ((chk & 0x1ffffff) << 5) ^ word
        for j, g in enumerate(generators):
            if top & (1 << j):
                chk ^= g
    chk ^= 1
    checksum = [(chk >> (5 * j)) & 31 for j in reversed(range(6))]
    return hrp + '1' + ''.join(alphabet[w] for w in words + checksum)


def transaction_parts(funding_txid, vout, destination):
    outpoint = bytes.fromhex(funding_txid)[::-1] + u32(vout)
    body = b'\x01' + outpoint + b'\x00' + u32(0xffffffff)
    body += b'\x01' + struct.pack('<Q', 90000) + field(destination)
    base = u32(2) + body + u32(0)
    return body, base


def serialize(body, sig, script):
    require(len(sig) == 7856, 'unexpected SLH signature size')
    stack = [sig[i:i + 80] for i in range(0, len(sig), 80)] + [script]
    return u32(2) + b'\x00\x01' + body + compact(len(stack)) + b''.join(map(field, stack)) + u32(0)


def message(command, payload):
    return MAGIC + command.encode().ljust(12, b'\x00') + u32(len(payload)) + double(payload)[:4] + payload


def exact(sock, size):
    buf = bytearray()
    while len(buf) < size:
        chunk = sock.recv(size - len(buf))
        if not chunk:
            raise EOFError('Core closed the P2P connection')
        buf.extend(chunk)
    return bytes(buf)


def receive(sock, deadline):
    left = deadline - time.monotonic()
    if left <= 0:
        raise TimeoutError('P2P phase timed out')
    sock.settimeout(left)
    header = exact(sock, 24)
    size = int.from_bytes(header[16:20], 'little')
    require(header[:4] == MAGIC and size <= 4_000_000, 'invalid v1 envelope')
    payload = exact(sock, size)
    require(header[20:24] == double(payload)[:4], 'P2P checksum mismatch')
    cmd = header[4:16].rstrip(b'\x00').decode('ascii')
    if cmd == 'ping':
        sock.sendall(message('pong', payload))
    return cmd, payload, header + payload


def handshake(sock, port):
    addr = struct.pack('<Q', 9) + bytes(10) + b'\xff\xff\x7f\x00\x00\x01' + struct.pack('>H', port)
    version = struct.pack('<iQq', 70016, 9, int(time.time())) + addr + addr
    version += secrets.token_bytes(8) + field(b'/SitoshiRefetch:1/') + u32(0) + b'\x01'
    sock.sendall(message('version', version))
    seen_version = False
    wtxidrelay = False
    deadline = time.monotonic() + 30
    while True:
        cmd, payload, _ = receive(sock, deadline)
        if cmd == 'version':
            require(not seen_version and int.from_bytes(payload[:4], 'little') >= 70016, 'peer version')
            seen_version = True
            sock.sendall(message('wtxidrelay', b'') + message('verack', b''))
        elif cmd == 'wtxidrelay':
            wtxidrelay = True
        elif cmd == 'verack':
            require(seen_version and wtxidrelay, 'BIP339 negotiation missing')
            return


def wait_inventory(sock, wanted):
    seen = set()
    deadline = time.monotonic() + 120
    while seen != wanted:
        cmd, data, _ = receive(sock, deadline)
        if cmd != 'inv':
            continue
        # Only this wallet broadcasts. At most COUNT transactions can be announced.
        require(data and data[0] < 253 and len(data) == 1 + 36 * data[0], 'unexpected inventory framing')
        for offset in range(1, len(data), 36):
            kind = int.from_bytes(data[offset:offset + 4], 'little')
            item = data[offset + 4:offset + 36][::-1].hex()
            if kind == WTX and item in wanted:
                seen.add(item)
    return sorted(seen)


def getdata(ids):
    vectors = [u32(WTX) + bytes.fromhex(item)[::-1] for item in ids]
    return message('getdata', compact(len(vectors)) + b''.join(vectors))


def transfer(sock, ids, raw_by_id, batched):
    requests = [getdata(ids)] if batched else [getdata([item]) for item in ids]
    sock.sendall(b''.join(requests))
    responses = {}
    deadline = time.monotonic() + 90
    while len(responses) < len(ids):
        cmd, payload, wire = receive(sock, deadline)
        require(cmd != 'notfound', 'announced transaction unavailable')
        if cmd == 'tx':
            item = double(payload)[::-1].hex()
            require(item not in responses and raw_by_id.get(item) == payload, 'unexpected witness response')
            responses[item] = {'wire_B': len(wire), 'wire_sha256': sha(wire).hex()}
    req = sum(map(len, requests))
    resp = sum(r['wire_B'] for r in responses.values())
    return {'requests_hex': [r.hex() for r in requests], 'responses': responses,
            'request_B': req, 'response_B': resp, 'total_B': req + resp}


@contextmanager
def node():
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-mempool-refetch-') as directory:
        with ExitStack() as ports:
            chosen = []
            for _ in range(2):
                listener = ports.enter_context(socket.socket())
                listener.bind(('127.0.0.1', 0))
                chosen.append(listener.getsockname()[1])
        p2p, rpcport = chosen
        args = [binary, '-regtest', '-server=1', '-daemon=0', '-listen=1', '-connect=0',
                '-dnsseed=0', '-discover=0', '-listenonion=0', '-v2transport=0', '-fallbackfee=0.0002',
                '-printtoconsole=0', f'-datadir={directory}', f'-port={p2p}', f'-bind=127.0.0.1:{p2p}',
                f'-rpcport={rpcport}', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(directory) / 'regtest/.cookie'

        def rpc(method, *params, wallet=False):
            path = '/wallet/refetch' if wallet else '/'
            request = Request(f'http://127.0.0.1:{rpcport}{path}', data=json.dumps(
                {'id': 1, 'method': method, 'params': params}).encode(), headers={
                'Authorization': 'Basic ' + base64.b64encode(cookie.read_bytes().strip()).decode(),
                'Content-Type': 'application/json'})
            try:
                with urlopen(request, timeout=60) as response:
                    result = json.load(response)
            except HTTPError as error:
                raise RuntimeError(f'{method}: {error.read().decode()}') from error
            require(result.get('error') is None, f'{method}: {result.get("error")}')
            return result['result']

        try:
            deadline = time.monotonic() + 60
            while True:
                require(proc.poll() is None, 'private bitcoind exited during startup')
                try:
                    rpc('getblockcount')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() > deadline:
                        raise
                    time.sleep(0.2)
            yield rpc, p2p
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def measure():
    names = {'slhdsasha2128s', 'slhdsapuresha2128s', 'slhdsasha2128spure'}
    alg = next((a for a in oqs.get_enabled_sig_mechanisms() if ''.join(
        c for c in a.lower() if c.isalnum()) in names), None)
    require(alg, 'pure SLH-DSA SHA2-128s missing from liboqs')
    with node() as (rpc, port), oqs.Signature(alg) as signer, ExitStack() as peers:
        pk = signer.generate_keypair()
        rpc('createwallet', 'refetch')
        dest = rpc('getnewaddress', '', 'bech32', wallet=True)
        destination = bytes.fromhex(rpc('getaddressinfo', dest, wallet=True)['scriptPubKey'])
        rpc('generatetoaddress', 101, dest)
        scripts = [witness_script(i, pk) for i in range(COUNT)]
        funding = rpc('sendmany', '', {address(s): 0.001 for s in scripts}, wallet=True)
        rpc('generatetoaddress', 1, dest)
        height = rpc('getblockcount')
        funded = rpc('decoderawtransaction', rpc('gettransaction', funding, wallet=True)['hex'])
        outputs = {o['scriptPubKey']['hex']: o for o in funded['vout']}
        sockets = []
        for _ in range(2):
            sock = peers.enter_context(socket.create_connection(('127.0.0.1', port), timeout=10))
            handshake(sock, port)
            sockets.append(sock)
        rows, raw_by_id = [], {}
        for i, script in enumerate(scripts):
            out = outputs[(b'\x00\x20' + sha(script)).hex()]
            require(out['value'] == 0.001, 'funding amount')
            body, base = transaction_parts(funding, out['n'], destination)
            sig = signer.sign(sha(DOMAIN + base))
            raw = serialize(body, sig, script)
            decoded = rpc('decoderawtransaction', raw.hex())
            txid, wtxid = decoded['txid'], decoded['hash']
            require(txid == double(base)[::-1].hex() and wtxid == double(raw)[::-1].hex(), 'Core identity mismatch')
            require(txid != wtxid and rpc('sendrawtransaction', raw.hex()) == txid, 'mempool admission')
            raw_by_id[wtxid] = raw
            rows.append({'vout': out['n'], 'txid': txid, 'wtxid': wtxid, 'sig_hex': sig.hex()})
        ids = [r['wtxid'] for r in rows]
        mempool = set(rpc('getrawmempool'))
        require(mempool == {r['txid'] for r in rows} and len(mempool) == COUNT, 'unexpected mempool')
        observed = [wait_inventory(sock, set(ids)) for sock in sockets]
        batch = transfer(sockets[0], ids, raw_by_id, True)
        singles = transfer(sockets[1], ids, raw_by_id, False)
        require(rpc('getblockcount') == height and set(rpc('getrawmempool')) == mempool, 'mempool changed')
        return {'schema': 1, 'core': rpc('getnetworkinfo')['subversion'], 'algorithm': alg,
                'funding_txid': funding, 'destination_hex': destination.hex(), 'public_key': pk.hex(),
                'block_height': height, 'announced_wtxids': observed, 'payments': rows,
                'batch': batch, 'singles': singles, 'saved_by_batching_B': singles['total_B'] - batch['total_B'],
                'scope': 'Private stock regtest, v1 framing, BIP339 MSG_WTX. Measured getdata and tx messages only. P2WSH carrier, fixture digest, independent liboqs authorization check.'}


def replay(data):
    rows = data['payments']
    ids = [r['wtxid'] for r in rows]
    require(data['schema'] == 1 and len(rows) == len(set(ids)) == COUNT, 'receipt size or version')
    require(len({r['vout'] for r in rows}) == COUNT, 'duplicate funding output')
    require(data['announced_wtxids'] == [sorted(ids), sorted(ids)], 'missing inventory')
    pk = bytes.fromhex(data['public_key'])
    destination = bytes.fromhex(data['destination_hex'])
    expected = {}
    with oqs.Signature(data['algorithm']) as verifier:
        for i, row in enumerate(rows):
            body, base = transaction_parts(data['funding_txid'], row['vout'], destination)
            sig = bytes.fromhex(row['sig_hex'])
            require(verifier.verify(sha(DOMAIN + base), sig, pk), 'SLH signature did not verify')
            raw = serialize(body, sig, witness_script(i, pk))
            require(double(base)[::-1].hex() == row['txid'] and double(raw)[::-1].hex() == row['wtxid'], 'ID replay')
            wire = message('tx', raw)
            expected[row['wtxid']] = {'wire_B': len(wire), 'wire_sha256': sha(wire).hex()}
    for key, groups in [('batch', [ids]), ('singles', [[item] for item in ids])]:
        panel = data[key]
        requests = [getdata(group) for group in groups]
        require(panel['requests_hex'] == [r.hex() for r in requests], 'request capture mismatch')
        require(panel['responses'] == expected, 'response capture mismatch')
        req = sum(map(len, requests))
        resp = sum(r['wire_B'] for r in expected.values())
        require((panel['request_B'], panel['response_B'], panel['total_B']) == (req, resp, req + resp), 'wire totals')
    saving = data['singles']['total_B'] - data['batch']['total_B']
    require(saving == data['saved_by_batching_B'] == (COUNT - 1) * (24 + 1), 'header/count saving')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        data = json.loads(DATA.read_text())
        replay(data)
    else:
        data = measure()
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as f:
            tmp = Path(f.name)
        try:
            tmp.write_text(json.dumps(data, sort_keys=True, indent=2) + '\n')
            replay(json.loads(tmp.read_text()))
            os.replace(tmp, DATA)
        finally:
            tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'mode': 'replay' if args.replay else 'live_regtest',
                      'dataset': str(DATA.relative_to(ROOT)), 'sha256': sha(DATA.read_bytes()).hex(),
                      'core': data['core'], 'payments': COUNT, 'saved_by_batching_B': data['saved_by_batching_B'],
                      'panels': {k: {f: data[k][f] for f in ('request_B', 'response_B', 'total_B')}
                                 for k in ('batch', 'singles')}}))


if __name__ == '__main__':
    main()
