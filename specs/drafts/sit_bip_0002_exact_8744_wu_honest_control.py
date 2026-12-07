"""SIT-BIP-0002 R6.5 research comparator for the weight reported by shard 61.

Profile R65-P2WPKH-8744-1. Build a fixed pool of independent, fully signed
payments. Select the first exact subset in the traversal below, before observing
any timing. Every input spends a native P2WPKH output. Every payment output is
P2WPKH. Selection uses whole transactions, with no padding or signature retries.
The 8,744-unit target refers specifically to Core's BIP141 block weight.

The archived bytes define the control for subsequent measurements. Each timed
submission gets a new daemon which has accepted the identical archived parent
chain and has never seen the control. The two samples characterize this control
on one host. A release comparison also needs an agreed denominator, the weight
definition of the report, and paired acceptance under the frozen verifier.

Run directly to build, replay twice, and print the path of the saved JSON bundle.
Use --replay PATH to replay an existing bundle. Use --output-dir DIR to retain a
new bundle in a persistent directory. Default storage is the host temp directory.
"""
import argparse
import base64
import ctypes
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
from contextlib import contextmanager
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.request import Request, build_opener, ProxyHandler

PROFILE = 'R65-P2WPKH-8744-1'
TARGET = 8744
UNIT = 1000000
FLAGS = ['-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0',
         '-dnsseed=0', '-disablewallet', '-persistmempool=0', '-assumevalid=0',
         '-par=1', '-mocktime=1740000000']


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def test_wif(index):
    # Public regtest fixture keys, restricted to test-network WIF encoding.
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    body = b'\xef' + index.to_bytes(32, 'big') + b'\x01'
    n = int.from_bytes(body + sha(sha(body))[:4], 'big')
    out = ''
    while n:
        n, digit = divmod(n, 58)
        out = alphabet[digit] + out
    return out


@contextmanager
def node(binary):
    with tempfile.TemporaryDirectory(prefix='r65-exact-node-') as home:
        with socket.socket() as reservation:
            reservation.bind(('127.0.0.1', 0))
            port = reservation.getsockname()[1]
        password = secrets.token_hex(24)
        authorization = base64.b64encode(('fixture:' + password).encode()).decode()
        opener = build_opener(ProxyHandler({}))
        def rpc(method, *params):
            body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method,
                               'params': list(params)}).encode()
            request = Request('http://127.0.0.1:%d/' % port, data=body,
                              headers={'Authorization': 'Basic ' + authorization,
                                       'Content-Type': 'application/json'})
            try:
                reply = opener.open(request, timeout=120)
            except HTTPError as exc:
                reply = exc
            with reply:
                result = json.load(reply, parse_float=Decimal)
            if result['error'] is not None:
                raise RuntimeError(str(result['error']))
            return result['result']
        command = [binary, *FLAGS, '-datadir=' + home, '-rpcbind=127.0.0.1',
                   '-rpcport=' + str(port), '-rpcuser=fixture', '-rpcpassword=' + password]
        with open(Path(home) / 'startup.log', 'w+') as log:
            proc = subprocess.Popen(command, stdout=log, stderr=log)
            try:
                deadline = time.monotonic() + 60
                while True:
                    if proc.poll() is not None:
                        log.seek(0)
                        raise RuntimeError('bitcoind startup failed: ' + log.read()[-1500:])
                    try:
                        chain = rpc('getblockchaininfo')['chain']
                        break
                    except (URLError, RuntimeError, OSError):
                        if time.monotonic() >= deadline:
                            raise RuntimeError('regtest RPC startup timeout')
                        time.sleep(0.05)
                require(chain == 'regtest', 'wrong chain')
                yield rpc, proc.pid
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def compact(n):
    if n < 253:
        return bytes([n])
    require(n <= 65535, 'fixture count exceeds uint16')
    return b'\xfd' + struct.pack('<H', n)


def unsigned(inputs, outputs):
    raw = bytearray(struct.pack('<I', 2) + compact(len(inputs)))
    for txid, index in inputs:
        raw.extend(bytes.fromhex(txid)[::-1] + struct.pack('<I', index) + b'\x00\xff\xff\xff\xff')
    raw.extend(compact(len(outputs)))
    for value, script in outputs:
        raw.extend(struct.pack('<Q', value) + compact(len(script)) + script)
    return (raw + bytes(4)).hex()


def signed(rpc, inputs, outputs, keys):
    result = rpc('signrawtransactionwithkey', unsigned(inputs, outputs), keys)
    require(result['complete'], 'incomplete fixture signature')
    return result['hex']


def exact_subset(weights, target):
    # Ascending pool index, descending subtotal. Keep the earliest predecessor.
    previous = {0: None}
    for index, weight in enumerate(weights):
        for subtotal in sorted(previous, reverse=True):
            total = subtotal + weight
            if total <= target and total not in previous:
                previous[total] = (subtotal, index)
        if target in previous:
            break
    require(target in previous, 'fixed payment pool did not reach the exact weight')
    chosen = []
    while target:
        target, index = previous[target]
        chosen.append(index)
    return chosen[::-1]


def build(rpc):
    keys = [test_wif(i) for i in range(1, 9)]
    addresses, scripts = [], []
    for key in keys:
        desc = rpc('getdescriptorinfo', 'wpkh(' + key + ')')['descriptor']
        address = rpc('deriveaddresses', desc)[0]
        script = bytes.fromhex(rpc('validateaddress', address)['scriptPubKey'])
        require(len(script) == 22 and script[:2] == b'\x00\x14', 'unexpected funding script')
        addresses.append(address)
        scripts.append(script)
    history = rpc('generatetoaddress', 101, addresses[0])
    coinbase = rpc('getblock', history[0], 2)['tx'][0]
    coin = next(v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == scripts[0].hex())
    shapes = [(1 + i % 4, 1 + (i // 4) % 4) for i in range(128)]
    count = sum(n for n, _ in shapes)
    funds = [(UNIT, scripts[j % len(keys)]) for j in range(count)]
    change = int(coin['value'] * 100000000) - UNIT * count - 20000
    require(change > 0, 'insufficient fixture funding')
    funding = signed(rpc, [(coinbase['txid'], coin['n'])], funds + [(change, scripts[0])], keys[:1])
    parent = rpc('generateblock', addresses[0], [funding])['hash']
    history.append(parent)
    parent_info = rpc('getblock', parent, 2)
    require(len(parent_info['tx']) == 2, 'unexpected transactions in funding block')
    funded = parent_info['tx'][1]
    overhead = parent_info['weight'] - funded['weight']
    payments, weights, ids = [], [], []
    cursor = 0
    for i, (nin, nout) in enumerate(shapes):
        indices = range(cursor, cursor + nin)
        ins = [(funded['txid'], j) for j in indices]
        amount, remainder = divmod(nin * UNIT - 2000, nout)
        outs = [(amount + int(k < remainder), scripts[(i + k + 1) % len(keys)]) for k in range(nout)]
        raw = signed(rpc, ins, outs, [keys[j % len(keys)] for j in indices])
        decoded = rpc('decoderawtransaction', raw)
        payments.append(raw)
        weights.append(decoded['weight'])
        ids.append(decoded['txid'])
        cursor += nin
    chosen = exact_subset(weights, TARGET - overhead)
    tip = rpc('generateblock', addresses[0], [payments[i] for i in chosen])['hash']
    info = rpc('getblock', tip, 1)
    require(info['weight'] == TARGET and info['previousblockhash'] == parent, 'mined block missed target')
    require(info['tx'][1:] == [ids[i] for i in chosen], 'payment order changed')
    return {'profile': PROFILE, 'ancestors': [rpc('getblock', h, 0) for h in history],
            'block_hex': rpc('getblock', tip, 0), 'selection': chosen}


def header_id(raw):
    require(len(raw) >= 81, 'short block')
    return sha(sha(raw[:80]))[::-1].hex()


def check_payments(rpc, info):
    require(info['weight'] == TARGET, 'Core reports a different block weight')
    require(len(info['tx']) > 1, 'missing payments')
    parent = rpc('getblock', info['previousblockhash'], 2)
    require(len(parent['tx']) == 2, 'unexpected funding parent')
    funding = parent['tx'][1]
    seen = set()
    inputs = 0
    for tx in info['tx'][1:]:
        for vin in tx['vin']:
            ref = (vin['txid'], vin['vout'])
            require(ref[0] == funding['txid'] and ref not in seen, 'unexpected funding reference')
            seen.add(ref)
            prevout = funding['vout'][ref[1]]
            require(prevout['scriptPubKey']['type'] == 'witness_v0_keyhash', 'unexpected prevout')
            require(vin['scriptSig']['hex'] == '' and len(vin['txinwitness']) == 2, 'unexpected witness')
            inputs += 1
        require(all(o['scriptPubKey']['type'] == 'witness_v0_keyhash' for o in tx['vout']), 'unexpected output')
    return inputs


def replay(binary, bundle):
    require(bundle['profile'] == PROFILE and len(bundle['ancestors']) == 102, 'unexpected bundle profile')
    raw = bytes.fromhex(bundle['block_hex'])
    expected = header_id(raw)
    parent = raw[4:36][::-1].hex()
    with node(binary) as (rpc, pid):
        for block in bundle['ancestors']:
            require(rpc('submitblock', block) is None, 'ancestor rejected')
        require(rpc('getbestblockhash') == parent, 'incorrect starting tip')
        clock = ctypes.c_int()
        libc = ctypes.CDLL(None)
        require(libc.clock_getcpuclockid(pid, ctypes.byref(clock)) == 0, 'missing daemon CPU clock')
        cpu = time.clock_gettime_ns(clock.value)
        wall = time.perf_counter_ns()
        result = rpc('submitblock', bundle['block_hex'])
        elapsed = time.perf_counter_ns() - wall
        used = time.clock_gettime_ns(clock.value) - cpu
        require(result is None and rpc('getbestblockhash') == expected, 'first acceptance failed')
        require(rpc('getblock', expected, 0) == bundle['block_hex'], 'accepted block bytes differ')
        info = rpc('getblock', expected, 2)
        inputs = check_payments(rpc, info)
        require(used > 0 and elapsed > 0, 'invalid clock reading')
        return {'block_id': expected, 'parent': parent, 'bip141_WU': info['weight'],
                'core_version': rpc('getnetworkinfo')['version'], 'payment_count': len(info['tx']) - 1,
                'signed_inputs': inputs, 'daemon_cpu_ns': used, 'submitblock_rpc_elapsed_ns': elapsed}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', type=Path)
    parser.add_argument('--output-dir', type=Path)
    args = parser.parse_args()
    binary = shutil.which('bitcoind')
    require(binary is not None, 'bitcoind missing from PATH')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    binary_hash = hashlib.sha256(Path(binary).read_bytes()).hexdigest()
    if args.replay:
        bundle = json.loads(args.replay.read_bytes())
        path = args.replay
    else:
        with node(binary) as (rpc, _):
            bundle = build(rpc)
    samples = [replay(binary, bundle) for _ in range(2)]
    if not args.replay:
        with tempfile.NamedTemporaryFile(mode='w', prefix='r65-8744-', suffix='.json',
                                         dir=args.output_dir, delete=False) as file:
            json.dump(bundle, file, separators=(',', ':'))
            path = Path(file.name)
    print(json.dumps({'status': 'honest_control_replayed', 'profile': PROFILE,
                      'logical_cpu': cpu, 'machine': os.uname().machine, 'kernel': os.uname().release,
                      'binary_sha256': binary_hash, 'flags': FLAGS, 'bundle_path': str(path.resolve()),
                      'bundle_sha256': sha(path.read_bytes()).hex(),
                      'block_sha256': sha(bytes.fromhex(bundle['block_hex'])).hex(), 'samples': samples,
                      'scope': 'Honest first acceptance on stock Core. Each daemon replays the same parents. OS page cache may be warm. Daemon CPU includes RPC and activation. Shard 61 comparison and council designation remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
