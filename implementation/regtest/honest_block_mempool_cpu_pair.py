"""Measure first acceptance of identical honest block bytes with two mempool histories.

Run from the repository root. Use --replay DATASET to repeat a saved fixture.
The dataset contains the public regtest blocks needed for replay. No private keys
are retained. Each observation starts a new daemon and replays all ancestors.
"""

import argparse
import base64
import ctypes
import hashlib
import http.client
import json
import os
import platform
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


WIDTH = 32
PAYMENTS = 32
COIN = 100_000_000
UNIT = 1_000_000
DATASET = Path('benchmarks/honest_block_mempool_cpu_pair.json')
ORDERS = [('empty', 'admitted'), ('admitted', 'empty'),
          ('admitted', 'empty'), ('empty', 'admitted')]
FLAGS = ['-regtest', '-server=1', '-listen=0', '-networkactive=0',
         '-persistmempool=0', '-assumevalid=0', '-par=1', '-dbcache=128',
         '-debuglogfile=0', '-printtoconsole=0', '-rpcbind=127.0.0.1',
         '-rpcallowip=127.0.0.1']


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def unsigned(inputs, outputs):
    data = bytearray(struct.pack('<I', 2) + compact(len(inputs)))
    for txid, vout in inputs:
        data.extend(bytes.fromhex(txid)[::-1] + struct.pack('<I', vout) + b'\x00\xff\xff\xff\xff')
    data.extend(compact(len(outputs)))
    for value, script in outputs:
        data.extend(struct.pack('<Q', value) + compact(len(script)) + script)
    return (data + bytes(4)).hex()


class RPC:
    def __init__(self, port, cookie):
        self.conn = http.client.HTTPConnection('127.0.0.1', port, timeout=120)
        auth = base64.b64encode(cookie.read_bytes().strip()).decode()
        self.headers = {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'}

    def __call__(self, method, *params):
        body = json.dumps({'id': 1, 'method': method, 'params': params}, separators=(',', ':'))
        self.conn.request('POST', '/', body, self.headers)
        response = self.conn.getresponse()
        answer = json.loads(response.read(), parse_float=Decimal)
        if answer.get('error') is not None or response.status != 200:
            raise RuntimeError(f'{method} failed: {answer.get("error")}')
        return answer['result']


@contextmanager
def daemon(exe, wallet=False):
    with tempfile.TemporaryDirectory(prefix='sitoshi-honest-cpu-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        proc = subprocess.Popen([exe, *FLAGS, f'-rpcport={port}', f'-datadir={directory}',
                                 f'-disablewallet={int(not wallet)}'], stdout=subprocess.DEVNULL)
        rpc = None
        try:
            cookie = Path(directory) / 'regtest' / '.cookie'
            deadline = time.monotonic() + 60
            while time.monotonic() < deadline:
                require(proc.poll() is None, 'bitcoind exited during startup')
                try:
                    rpc = RPC(port, cookie)
                    rpc('getblockcount')
                    break
                except (OSError, RuntimeError, http.client.HTTPException):
                    if rpc:
                        rpc.conn.close()
                    time.sleep(0.05)
            else:
                raise RuntimeError('bitcoind startup timed out')
            yield proc, rpc
        finally:
            if rpc:
                rpc.conn.close()
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def sign(rpc, inputs, outputs):
    result = rpc('signrawtransactionwithwallet', unsigned(inputs, outputs))
    require(result['complete'], 'wallet did not sign every input')
    return result['hex']


def make_fixture(exe):
    with daemon(exe, wallet=True) as (_, rpc):
        rpc('createwallet', 'fixture')
        miner = rpc('getnewaddress', '', 'bech32')
        change = bytes.fromhex(rpc('getaddressinfo', miner)['scriptPubKey'])
        rpc('generatetoaddress', 101, miner)
        coin = rpc('listunspent', 101)[0]
        scripts = []
        for _ in range(WIDTH):
            addr = rpc('getnewaddress', '', 'bech32')
            scripts.append(bytes.fromhex(rpc('getaddressinfo', addr)['scriptPubKey']))
        require(len(set(scripts)) == WIDTH and all(s[:2] == b'\x00\x14' and len(s) == 22 for s in scripts), 'funding scripts')
        sent = UNIT * WIDTH * PAYMENTS
        change_value = int(coin['amount'] * COIN) - sent - 100_000
        require(change_value > 0, 'funding amount')
        funding = sign(rpc, [(coin['txid'], coin['vout'])],
                       [(UNIT, s) for _ in range(PAYMENTS) for s in scripts] + [(change_value, change)])
        rpc('generateblock', miner, [funding])
        funding_id = rpc('decoderawtransaction', funding)['txid']
        ancestors = [rpc('getblock', rpc('getblockhash', height), 0)
                     for height in range(1, rpc('getblockcount') + 1)]
        raw = []
        for payment in range(PAYMENTS):
            inputs = [(funding_id, payment * WIDTH + i) for i in range(WIDTH)]
            raw.append(sign(rpc, inputs, [(WIDTH * UNIT - 10_000, change)]))
        target_id = rpc('generateblock', miner, raw)['hash']
        block_hex = rpc('getblock', target_id, 0)
        return {'ancestors_hex': ancestors, 'block_hex': block_hex, 'block_sha256': sha(bytes.fromhex(block_hex)),
                'block_id': target_id, 'funding_txid': funding_id}


def process_clock(pid):
    clock_id = ctypes.c_int()
    get_id = ctypes.CDLL(None).clock_getcpuclockid
    get_id.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
    get_id.restype = ctypes.c_int
    require(get_id(pid, ctypes.byref(clock_id)) == 0, 'Linux process CPU clock unavailable')
    return lambda: time.clock_gettime_ns(clock_id.value)


def check_fixture(exe, fixture):
    data = bytes.fromhex(fixture['block_hex'])
    require(sha(data) == fixture['block_sha256'], 'serialized block SHA-256 mismatch')
    chain_hash = hashlib.sha256()
    with daemon(exe) as (_, rpc):
        for blob in fixture['ancestors_hex']:
            block = bytes.fromhex(blob)
            chain_hash.update(struct.pack('<I', len(block)) + block)
            require(rpc('submitblock', blob) is None, 'ancestor rejected')
        parent = rpc('getbestblockhash')
        require(len(fixture['ancestors_hex']) == 102 and rpc('getblockcount') == 102, 'parent height')
        funding = rpc('getrawtransaction', fixture['funding_txid'], True, parent)
        require(rpc('submitblock', fixture['block_hex']) is None, 'fixture block rejected')
        require(rpc('getbestblockhash') == fixture['block_id'], 'fixture block identity')
        decoded = rpc('getblock', fixture['block_id'], 2)
        txs = decoded['tx'][1:]
        require(len(txs) == PAYMENTS and decoded['previousblockhash'] == parent, 'payment count or parent mismatch')
        scripts = []
        for index, tx in enumerate(txs):
            require(len(tx['vin']) == WIDTH and len(tx['vout']) == 1, 'payment shape')
            row = []
            for column, vin in enumerate(tx['vin']):
                vout = WIDTH * index + column
                require((vin['txid'], vin['vout']) == (fixture['funding_txid'], vout), 'funding outpoint')
                output = funding['vout'][vout]
                require(output['scriptPubKey']['type'] == 'witness_v0_keyhash' and len(vin['txinwitness']) == 2, 'P2WPKH witness')
                row.append(output['scriptPubKey']['hex'])
            if index == 0:
                scripts = row
            require(row == scripts and len(set(row)) == WIDTH, 'recurring-key pattern')
        payments = [(tx['txid'], tx['hex']) for tx in txs]
        info = {'parent': parent, 'parent_chain_length_prefixed_sha256': chain_hash.hexdigest(),
                'block_id': decoded['hash'], 'block_sha256': fixture['block_sha256'],
                'block_WU': decoded['weight'], 'block_bytes': len(data), 'signed_inputs': WIDTH * PAYMENTS,
                'payment_wtxids': [tx['hash'] for tx in txs], 'core_version': rpc('getnetworkinfo')['version']}
        return info, payments


def sample(exe, fixture, info, payments, mode, cpu):
    with daemon(exe) as (proc, rpc):
        require(os.sched_getaffinity(proc.pid) == {cpu}, 'daemon CPU affinity')
        for block in fixture['ancestors_hex']:
            require(rpc('submitblock', block) is None, 'ancestor replay failed')
        require(rpc('getbestblockhash') == info['parent'] and rpc('getrawmempool') == [], 'starting state')
        clock = process_clock(proc.pid)
        admission_ns = 0
        expected = set()
        if mode == 'admitted':
            expected = {txid for txid, _ in payments}
            start = clock()
            admitted = [rpc('sendrawtransaction', raw) for _, raw in payments]
            admission_ns = clock() - start
            require(admitted == [txid for txid, _ in payments] and admission_ns > 0, 'admission receipts')
        require(set(rpc('getrawmempool')) == expected, 'mempool membership before submission')
        wall = time.perf_counter_ns()
        start = clock()
        result = rpc('submitblock', fixture['block_hex'])
        block_cpu = clock() - start
        elapsed = time.perf_counter_ns() - wall
        tip = rpc('getbestblockhash')
        require(result is None and tip == info['block_id'] and block_cpu > 0, 'first acceptance')
        require(rpc('getrawmempool') == [], 'post-block mempool')
        return {'mode': mode, 'parent': info['parent'], 'accepted_tip': tip, 'admitted_payments': len(expected),
                'admission_daemon_cpu_ns': admission_ns, 'submitblock_daemon_cpu_ns': block_cpu,
                'submitblock_rpc_elapsed_ns': elapsed, 'admission_plus_submitblock_cpu_ns': admission_ns + block_cpu}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', type=Path)
    parser.add_argument('--output', type=Path, default=DATASET)
    args = parser.parse_args()
    if args.replay:
        require(args.replay.resolve() != args.output.resolve(), 'choose a separate output for replay')
    exe = shutil.which('bitcoind')
    require(exe is not None, 'bitcoind must be on PATH')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    fixture = json.loads(args.replay.read_text())['fixture'] if args.replay else make_fixture(exe)
    info, payments = check_fixture(exe, fixture)
    rounds = []
    for order in ORDERS:
        observations = [sample(exe, fixture, info, payments, mode, cpu) for mode in order]
        by_mode = {o['mode']: o for o in observations}
        def ratio(field):
            return by_mode['admitted'][field] / by_mode['empty'][field]
        rounds.append({'order': list(order), 'observations': observations,
                       'admitted_over_empty_block_cpu': ratio('submitblock_daemon_cpu_ns'),
                       'admitted_over_empty_total_cpu': ratio('admission_plus_submitblock_cpu_ns')})
    medians = {key: statistics.median(r[key] for r in rounds) for key in
               ('admitted_over_empty_block_cpu', 'admitted_over_empty_total_cpu')}
    receipt = {'status': 'passed', 'fixture': fixture, 'identity': info, 'rounds': rounds,
               'median_paired_ratios': medians, 'architecture': platform.machine(), 'kernel': platform.release(),
               'logical_cpu': cpu, 'bitcoind_sha256': sha(Path(exe).read_bytes()), 'core_flags': FLAGS,
               'scope': 'Process CPU includes local RPC handling. The admitted arm uses one RPC per payment. Each fresh daemon replays its parents before measurement. OS page cache is shared. This diagnostic measures an ordinary P2WPKH fixture. The T2659 full-block comparator and frozen PQ candidate timings require separate receipts.'}
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=args.output.parent, delete=False) as stream:
        json.dump(receipt, stream, separators=(',', ':'), allow_nan=False)
        stream.write('\n')
        temporary = stream.name
    os.replace(temporary, args.output)
    print(json.dumps({'status': 'passed', 'dataset': str(args.output), 'block_sha256': info['block_sha256'],
                      'block_WU': info['block_WU'], 'signed_inputs': info['signed_inputs'],
                      'first_acceptances': sum(len(r['observations']) for r in rounds), **medians}))


if __name__ == '__main__':
    main()
