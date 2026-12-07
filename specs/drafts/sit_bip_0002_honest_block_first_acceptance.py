"""SIT-BIP-0002 R6.5 measurement draft. Stock-Core honest control on Linux.

Build a signed regtest block from a public test key. Replay each ancestor into
an empty datadir, measure the target's first submitblock, then check the tip and
retrieve the accepted bytes. Each observation gets a fresh daemon. The parent
chain is warm. The target has never entered that daemon's mempool or block index.

--save-fixture FILE preserves the raw ancestors and target for another host.
--replay FILE uses those exact bytes. Compare full fixture and binary identities
before combining observations. This A/A control measures repeatability. Selecting
a release honest workload, checking a candidate on the frozen validator, and
physical-host attestation are separate council decisions.
"""
import argparse
import contextlib
import ctypes
import hashlib
import http.client
import json
import os
from pathlib import Path
import platform
import shutil
import socket
import subprocess
import tempfile
import time
from base64 import b64encode
from decimal import Decimal


INPUTS = 32
PARENT_HEIGHT = 132
MOCK_TIME = 1740000000
PUBKEY = '0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798'
SPK = '0014751e76e8199196d454941c45d1b3a323f1433bd6'
FLAGS = ['-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0',
         '-discover=0', '-disablewallet', '-persistmempool=0', '-par=1',
         '-assumevalid=0', '-mocktime=' + str(MOCK_TIME)]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def block_id(raw):
    require(len(raw) > 80, 'truncated block')
    return sha(sha(raw[:80]))[::-1].hex()


def regtest_test_wif():
    # Public scalar one, compressed, test-network WIF, used only on regtest.
    payload = bytes([239]) + (1).to_bytes(32, 'big') + bytes([1])
    value = int.from_bytes(payload + sha(sha(payload))[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    chars = []
    while value:
        value, digit = divmod(value, 58)
        chars.append(alphabet[digit])
    return ''.join(reversed(chars))


class Rpc:
    def __init__(self, port, cookie):
        self.conn = http.client.HTTPConnection('127.0.0.1', port, timeout=120)
        self.headers = {'Content-Type': 'application/json',
                        'Authorization': 'Basic ' + b64encode(cookie).decode('ascii')}

    @staticmethod
    def body(method, params):
        return json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method,
                           'params': params}, separators=(',', ':')).encode('ascii')

    def send(self, body):
        self.conn.request('POST', '/', body, self.headers)
        response = self.conn.getresponse()
        reply = json.loads(response.read(), parse_float=Decimal)
        if reply.get('error') is not None or response.status != 200:
            raise RuntimeError(str(reply.get('error', response.status)))
        return reply['result']

    def call(self, method, *params):
        return self.send(self.body(method, params))


@contextlib.contextmanager
def node(binary, datadir):
    datadir.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    args = [binary, *FLAGS, '-datadir=' + str(datadir), '-rpcbind=127.0.0.1',
            '-rpcport=' + str(port), '-printtoconsole=0']
    with (datadir / 'stderr.txt').open('wb') as log:
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=log)
        rpc = None
        try:
            deadline = time.monotonic() + 90
            while time.monotonic() < deadline:
                if proc.poll() is not None:
                    raise RuntimeError('bitcoind startup: ' + (datadir / 'stderr.txt').read_text(errors='replace')[-1600:])
                try:
                    cookie = (datadir / 'regtest' / '.cookie').read_bytes().strip()
                    rpc = Rpc(port, cookie)
                    info = rpc.call('getblockchaininfo')
                    break
                except (OSError, RuntimeError, http.client.HTTPException):
                    if rpc is not None:
                        rpc.conn.close()
                    time.sleep(0.05)
            else:
                raise TimeoutError('regtest startup')
            require(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected empty regtest')
            yield rpc, proc.pid
        finally:
            if rpc is not None:
                rpc.conn.close()
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def build(rpc):
    descriptor = rpc.call('getdescriptorinfo', 'wpkh(' + PUBKEY + ')')['descriptor']
    address = rpc.call('deriveaddresses', descriptor)[0]
    hashes = rpc.call('generatetoaddress', PARENT_HEIGHT, address)
    inputs = []
    sats = 0
    for h in hashes[:INPUTS]:
        coinbase = rpc.call('getblock', h, 2)['tx'][0]
        matches = [out for out in coinbase['vout'] if out['scriptPubKey']['hex'] == SPK]
        require(len(matches) == 1, 'unexpected coinbase payout')
        out = matches[0]
        inputs.append({'txid': coinbase['txid'], 'vout': out['n']})
        sats += int(Decimal(out['value']) * 100000000)
    amount = format(Decimal(sats - 20000) / 100000000, '.8f')
    unsigned = rpc.call('createrawtransaction', inputs, [{address: amount}])
    signed = rpc.call('signrawtransactionwithkey', unsigned, [regtest_test_wif()])
    require(signed['complete'], 'incomplete control transaction')
    target = rpc.call('generateblock', address, [signed['hex']])['hash']
    return {'format': 1, 'ancestors': [rpc.call('getblock', h, 0) for h in hashes],
            'target': rpc.call('getblock', target, 0)}


def fixture_identity(fixture):
    require(fixture['format'] == 1 and len(fixture['ancestors']) == PARENT_HEIGHT, 'fixture format or height')
    chain = hashlib.sha256(b'Sitoshi/R65/control-ancestors/v1\x00')
    for encoded in fixture['ancestors']:
        chain.update(sha(bytes.fromhex(encoded)))
    target = bytes.fromhex(fixture['target'])
    parent = block_id(bytes.fromhex(fixture['ancestors'][-1]))
    require(target[4:36][::-1].hex() == parent, 'target parent mismatch')
    return {'parent': parent, 'ancestor_bytes_digest': chain.hexdigest(),
            'block_id': block_id(target), 'full_block_sha256': sha(target).hex(),
            'serialized_block_bytes': len(target)}


def daemon_clock(pid):
    libc = ctypes.CDLL(None)
    lookup = libc.clock_getcpuclockid
    lookup.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
    lookup.restype = ctypes.c_int
    clock_id = ctypes.c_int()
    result = lookup(pid, ctypes.byref(clock_id))
    if result:
        raise OSError(result, os.strerror(result))
    return clock_id.value


def observe(rpc, pid, fixture, identity):
    for raw in fixture['ancestors']:
        require(rpc.call('submitblock', raw) is None, 'ancestor rejected')
    require(rpc.call('getbestblockhash') == identity['parent'], 'parent was not active')
    require(rpc.call('getrawmempool') == [], 'unexpected mempool entry')
    body = rpc.body('submitblock', [fixture['target']])
    clock_id = daemon_clock(pid)
    cpu0 = time.clock_gettime_ns(clock_id)
    wall0 = time.perf_counter_ns()
    accepted = rpc.send(body)
    wall_ns = time.perf_counter_ns() - wall0
    cpu_ns = time.clock_gettime_ns(clock_id) - cpu0
    require(accepted is None and rpc.call('getbestblockhash') == identity['block_id'], 'target not newly accepted as tip')
    require(rpc.call('getblock', identity['block_id'], 0) == fixture['target'], 'accepted bytes differ')
    block = rpc.call('getblock', identity['block_id'], 2)
    require(len(block['tx']) == 2 and block['height'] == PARENT_HEIGHT + 1, 'unexpected control block')
    payment = block['tx'][1]
    require(len(payment['vin']) == INPUTS and len(payment['vout']) == 1 and
            payment['vout'][0]['scriptPubKey']['hex'] == SPK, 'unexpected payment')
    # Bind the signed inputs to the actual named P2WPKH coinbase outputs. All
    # extra inspection runs after the timer. Core has already checked the spends.
    expected = []
    for encoded in fixture['ancestors'][:INPUTS]:
        bh = block_id(bytes.fromhex(encoded))
        cb = rpc.call('getblock', bh, 2)['tx'][0]
        matching = [o['n'] for o in cb['vout'] if o['scriptPubKey']['hex'] == SPK]
        require(len(matching) == 1, 'wrong funding script')
        expected.append((cb['txid'], matching[0]))
    require([(i['txid'], i['vout']) for i in payment['vin']] == expected, 'funding outpoints differ')
    for txin in payment['vin']:
        wit = txin['txinwitness']
        require(txin['scriptSig']['hex'] == '' and len(wit) == 2 and wit[1] == PUBKEY
                and wit[0].endswith('01'), 'unexpected witness or sighash type')
    require(cpu_ns > 0 and wall_ns > 0, 'unusable clock observation')
    return {'daemon_process_cpu_ns': cpu_ns, 'submitblock_rpc_elapsed_ns': wall_ns,
            'block_WU': block['weight'], 'payment_wtxid': payment['hash'],
            'core_version': rpc.call('getnetworkinfo')['version']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--save-fixture', type=Path, help='create a new raw-block fixture file')
    parser.add_argument('--replay', type=Path, help='use a saved raw-block fixture')
    args = parser.parse_args()
    binary = shutil.which('bitcoind')
    require(binary is not None, 'bitcoind missing')
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with open(binary, 'rb') as exe:
        binary_hash = hashlib.file_digest(exe, 'sha256').hexdigest()
    with tempfile.TemporaryDirectory(prefix='sitoshi-control-') as tmp:
        root = Path(tmp)
        if args.replay:
            fixture = json.loads(args.replay.read_text())
        else:
            with node(binary, root / 'builder') as (rpc, _):
                fixture = build(rpc)
        identity = fixture_identity(fixture)
        rows = []
        for i in range(2):
            with node(binary, root / ('reader-' + str(i))) as (rpc, pid):
                rows.append(observe(rpc, pid, fixture, identity))
        for field in ('payment_wtxid', 'block_WU', 'core_version'):
            require(rows[0][field] == rows[1][field], 'A/A disagrees on ' + field)
        if args.save_fixture:
            with args.save_fixture.open('x', encoding='utf-8') as out:
                json.dump(fixture, out, separators=(',', ':'))
    print(json.dumps({'status': 'control_replayed', 'fixture': identity,
                      'binary_sha256': binary_hash, 'daemon_flags': FLAGS,
                      'machine': platform.machine(), 'kernel': platform.release(),
                      'logical_cpu': core, 'signed_inputs': INPUTS, 'observations': rows,
                      'scope': 'Stock Core regtest A/A on a warm parent. CPU covers the daemon process. Elapsed time includes RPC. These samples do not establish a release denominator or a T-005 ratio.'}, sort_keys=True))


if __name__ == '__main__':
    main()
