"""Measure two ways to recover known funding transactions from a known block."""

import base64
import ctypes
import hashlib
import http.client
import json
import os
from pathlib import Path
import platform
import random
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from urllib.parse import quote


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sweep_block_fetch_crossover.json'
VERIFY = 'python3 implementation/regtest/sweep_block_fetch_crossover.py'
SIZES = (1, 4, 8, 16, 32, 48, 64)
METHODS = ('transaction_batch', 'whole_block')
SEED = 64403


def check(condition, message):
    if not condition:
        raise ValueError(message)


def hash_id(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()[::-1].hex()


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, count):
        end = self.pos + count
        check(end <= len(self.data), 'truncated Core response')
        value = self.data[self.pos:end]
        self.pos = end
        return value

    def compact(self):
        first = self.take(1)[0]
        if first < 253:
            return first
        return int.from_bytes(self.take({253: 2, 254: 4, 255: 8}[first]), 'little')

    def transaction(self):
        start = self.pos
        version = self.take(4)
        witness = self.data[self.pos:self.pos + 2] == b'\x00\x01'
        if witness:
            self.take(2)
        body = self.pos
        inputs = self.compact()
        for _ in range(inputs):
            self.take(36)
            self.take(self.compact())
            self.take(4)
        for _ in range(self.compact()):
            self.take(8)
            self.take(self.compact())
        body_end = self.pos
        if witness:
            for _ in range(inputs):
                for _ in range(self.compact()):
                    self.take(self.compact())
        locktime = self.take(4)
        signed = self.data[start:self.pos]
        stripped = version + self.data[body:body_end] + locktime if witness else signed
        return hash_id(stripped), signed


class Core:
    def __init__(self, port, cookie):
        self.http = http.client.HTTPConnection('127.0.0.1', port, timeout=45)
        token = base64.b64encode(cookie.encode()).decode()
        self.headers = {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'}

    def exchange(self, calls, wallet=False, batch=False):
        messages = [dict(jsonrpc='1.0', id=i, method=m, params=p) for i, (m, p) in enumerate(calls)]
        payload = json.dumps(messages if batch else messages[0], separators=(',', ':')).encode()
        self.http.request('POST', '/wallet/' + quote('bench') if wallet else '/', payload, self.headers)
        response = self.http.getresponse()
        body = response.read()
        decoded = json.loads(body)
        replies = decoded if batch else [decoded]
        check(isinstance(replies, list) and len(replies) == len(calls), 'incorrect RPC reply count')
        ordered = sorted(replies, key=lambda reply: reply['id'])
        for i, reply in enumerate(ordered):
            check(reply['id'] == i and reply['error'] is None, str(reply.get('error')))
        check(response.status == 200, 'Core HTTP ' + str(response.status))
        return [reply['result'] for reply in ordered], len(payload), len(body)

    def call(self, method, *params, wallet=False):
        return self.exchange([(method, list(params))], wallet=wallet)[0][0]


def fixture(core):
    core.call('createwallet', 'bench')
    address = core.call('getnewaddress', '', 'bech32m', wallet=True)
    core.call('generatetoaddress', 170, address)
    coins = core.call('listunspent', 101, wallet=True)
    coins = sorted((c for c in coins if c['spendable'] and c['amount'] == 50), key=lambda c: (c['txid'], c['vout']))
    check(len(coins) >= 64, 'fixture needs 64 mature 50 BTC coinbases')
    expected = {}
    for coin in coins[:64]:
        inputs = [{'txid': coin['txid'], 'vout': coin['vout']}]
        raw = core.call('createrawtransaction', inputs, [{address: 49.99999}])
        signed = core.call('signrawtransactionwithwallet', raw, wallet=True)
        check(signed['complete'], 'fixture signature incomplete')
        txid = core.call('sendrawtransaction', signed['hex'])
        expected[txid] = bytes.fromhex(signed['hex'])
    block = core.call('generatetoaddress', 1, address)[0]
    inventory = core.call('getblock', block, 1)['tx']
    check(len(inventory) == 65 and set(inventory[1:]) == set(expected), 'unexpected mined transaction set')
    return block, inventory, expected


def extract_block(raw, block, selected):
    reader = Reader(raw)
    check(hash_id(reader.take(80)) == block, 'incorrect block header')
    count = reader.compact()
    found = {}
    order = []
    for _ in range(count):
        txid, signed = reader.transaction()
        order.append(txid)
        if txid in selected:
            found[txid] = signed
    check(reader.pos == len(raw) and len(found) == len(selected), 'incomplete block extraction')
    return found, order


def cpu_clock(pid):
    clock = ctypes.c_int()
    get_clock = ctypes.CDLL(None).clock_getcpuclockid
    get_clock.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
    error = get_clock(pid, ctypes.byref(clock))
    if error:
        raise OSError(error, os.strerror(error))
    return lambda: time.clock_gettime_ns(clock.value)


def trial(core, clock, block, ids, expected, method):
    wanted = set(ids)
    node_start = clock()
    client_start = time.process_time_ns()
    start = time.perf_counter_ns()
    if method == 'transaction_batch':
        calls = [('getrawtransaction', [txid, False, block]) for txid in ids]
        items, sent, received = core.exchange(calls, batch=True)
    else:
        items, sent, received = core.exchange([('getblock', [block, 0])])
    node_ns = clock() - node_start
    if method == 'transaction_batch':
        found = {}
        for txid, item in zip(ids, items):
            reader = Reader(bytes.fromhex(item))
            key, signed = reader.transaction()
            check(key == txid and reader.pos == len(reader.data), 'incorrect individual transaction')
            found[key] = signed
    else:
        found, _ = extract_block(bytes.fromhex(items[0]), block, wanted)
    recovered = [found[txid] for txid in ids]
    elapsed = time.perf_counter_ns() - start
    client_ns = time.process_time_ns() - client_start
    check(recovered == [expected[txid] for txid in ids], 'recovered bytes differ from signed fixture')
    return dict(method=method, deposits=len(ids), node_cpu_ns=node_ns, client_cpu_ns=client_ns,
                elapsed_ns=elapsed, request_body_bytes=sent, response_body_bytes=received,
                total_body_bytes=sent + received, selected_signed_bytes=sum(map(len, recovered)))


def measure(core, pid):
    check('txindex' not in core.call('getindexinfo'), 'fixture requires txindex disabled')
    block, inventory, expected = fixture(core)
    raw = bytes.fromhex(core.call('getblock', block, 0))
    found, order = extract_block(raw, block, set(expected))
    check(found == expected and order == inventory, 'offline block parser disagrees with Core')
    rng = random.Random(SEED)
    shuffled = inventory[1:]
    rng.shuffle(shuffled)
    clock = cpu_clock(pid)
    for method in METHODS:
        trial(core, clock, block, shuffled, expected, method)
    samples = []
    for repeat in range(8):
        sizes = list(SIZES)
        rng.shuffle(sizes)
        for size in sizes:
            methods = METHODS if (repeat + SIZES.index(size)) % 2 == 0 else METHODS[::-1]
            for position, method in enumerate(methods):
                row = trial(core, clock, block, shuffled[:size], expected, method)
                samples.append(dict(row, repeat=repeat, position=position))
    fields = ('node_cpu_ns', 'client_cpu_ns', 'elapsed_ns', 'request_body_bytes', 'response_body_bytes', 'total_body_bytes', 'selected_signed_bytes')
    medians = []
    cheaper = {key: [] for key in ('node_cpu_ns', 'client_cpu_ns', 'elapsed_ns', 'total_body_bytes')}
    for size in SIZES:
        comparison = {}
        for method in METHODS:
            rows = [r for r in samples if r['deposits'] == size and r['method'] == method]
            check(len(rows) == 8 and sum(r['position'] == 0 for r in rows) == 4, 'unbalanced trials')
            comparison[method] = {key: statistics.median(r[key] for r in rows) for key in fields}
        for key in cheaper:
            if comparison['whole_block'][key] < comparison['transaction_batch'][key]:
                cheaper[key].append(size)
        medians.append(dict(deposits=size, methods=comparison))
    check(core.call('getbestblockhash') == block, 'fixture tip changed')
    return dict(schema='sitoshi/sweep-block-fetch-crossover/1', result='PASS', verify_cmd=VERIFY,
                core=core.call('getnetworkinfo')['subversion'], platform=platform.platform(),
                source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                scope='Warm isolated archival regtest node, txindex disabled, known block hash. One loopback HTTP request per method. Body sizes exclude headers. Node CPU covers the process through RPC decode. Client CPU and elapsed time extend through txid checks and recovery in requested order. Block inclusion is trusted to local Core.',
                block_hash=block, block_bytes=len(raw), inventory_txids=inventory, selection_order=shuffled,
                shuffle_seed=SEED, medians=medians, whole_block_cheaper_at_tested_sizes=cheaper, samples=samples)


def executable():
    choices = [os.environ.get('BITCOIND'), shutil.which('bitcoind')]
    for base in (Path('/opt'), Path('/workspace'), Path('/tmp')):
        for pattern in ('bitcoin*/bin/bitcoind', '*/bitcoin*/bin/bitcoind', 'sitoshi/tools/bitcoin*/bin/bitcoind'):
            choices.extend(base.glob(pattern))
    for path in choices:
        if path and Path(path).is_file() and os.access(path, os.X_OK):
            return str(path)
    raise FileNotFoundError('Set BITCOIND to the RunPod Bitcoin Core daemon')


def main():
    daemon = executable()
    with tempfile.TemporaryDirectory(prefix='sitoshi-block-fetch-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [daemon, '-regtest', '-server=1', '-listen=0', '-connect=0', '-txindex=0', '-prune=0',
                '-printtoconsole=0', '-datadir=' + directory, '-rpcport=' + str(port)]
        proc = subprocess.Popen(args)
        core = None
        try:
            cookie = Path(directory) / 'regtest' / '.cookie'
            deadline = time.monotonic() + 60
            while time.monotonic() < deadline:
                check(proc.poll() is None, 'bitcoind exited during startup')
                if cookie.exists():
                    core = Core(port, cookie.read_text().strip())
                    try:
                        core.call('getblockcount')
                        break
                    except (OSError, ValueError, http.client.HTTPException):
                        core.http.close()
                time.sleep(0.1)
            else:
                raise TimeoutError('isolated Core RPC did not become ready')
            report = measure(core, proc.pid)
            core.call('stop')
            check(proc.wait(timeout=30) == 0, 'bitcoind did not stop cleanly')
        finally:
            if core:
                core.http.close()
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
        json.dump(report, out, indent=2, allow_nan=False)
        out.write('\n')
    os.replace(out.name, DATA)
    print(json.dumps(dict(result=report['result'], core=report['core'], dataset=str(DATA.relative_to(ROOT)),
                          trials=len(report['samples']), block_bytes=report['block_bytes'],
                          whole_block_cheaper_at_tested_sizes=report['whole_block_cheaper_at_tested_sizes'],
                          endpoints=[report['medians'][0], report['medians'][-1]])))


if __name__ == '__main__':
    main()
