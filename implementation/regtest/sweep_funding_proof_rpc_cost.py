"""Measure the cost of serving confirmed funding proofs to a sweep wallet."""

import base64
import ctypes
from decimal import Decimal
import hashlib
import http.client
import itertools
import json
import os
from pathlib import Path
import platform
import random
import shutil
import socket
import statistics
import subprocess
import tempfile
import time


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_funding_proof_rpc_cost.json'
VERIFY = 'python3 implementation/regtest/sweep_funding_proof_rpc_cost.py'
MODES = ('individual', 'http_batch', 'shared_proof')


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


class RPC:
    def __init__(self, port, cookie):
        token = base64.b64encode(cookie.strip()).decode('ascii')
        self.headers = {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'}
        self.conn = http.client.HTTPConnection('127.0.0.1', port, timeout=30)

    def exchange(self, payload, path='/'):
        body = json.dumps(payload, separators=(',', ':')).encode('ascii')
        self.conn.request('POST', path, body=body, headers=self.headers)
        response = self.conn.getresponse()
        raw = response.read()
        check(response.status == 200, f'RPC HTTP {response.status}: {raw[:240]!r}')
        return json.loads(raw), len(body), len(raw)

    @staticmethod
    def request(method, params, index=0):
        return {'jsonrpc': '2.0', 'id': index, 'method': method, 'params': params}

    @staticmethod
    def result(reply, index):
        check(reply.get('id') == index and 'result' in reply and not reply.get('error'),
              f'RPC reply failed for id {index}: {str(reply)[:240]}')
        return reply['result']

    def call(self, method, params=(), wallet=False):
        path = '/wallet/proofbench' if wallet else '/'
        reply, _, _ = self.exchange(self.request(method, params), path)
        return self.result(reply, 0)


def ready(proc, datadir, port):
    deadline = time.monotonic() + 45
    cookie = datadir / 'regtest' / '.cookie'
    last_error = None
    while time.monotonic() < deadline:
        check(proc.poll() is None, f'bitcoind exited during startup: {proc.returncode}')
        rpc = None
        try:
            rpc = RPC(port, cookie.read_bytes())
            info = rpc.call('getblockchaininfo')
            check(info['chain'] == 'regtest', 'unexpected chain')
            return rpc
        except (OSError, RuntimeError, http.client.HTTPException) as exc:
            last_error = exc
            if rpc is not None:
                rpc.conn.close()
            time.sleep(0.1)
    raise RuntimeError(f'bitcoind readiness timeout: {last_error}')


def funding_block(rpc):
    rpc.call('createwallet', ['proofbench'])
    miner = rpc.call('getnewaddress', ['', 'bech32m'], wallet=True)
    rpc.call('generatetoaddress', [165, miner])
    coins = rpc.call('listunspent', [101], wallet=True)
    coins = sorted((u for u in coins if u['spendable']), key=lambda u: (u['txid'], u['vout']))
    check(len(coins) >= 64, 'insufficient independent matured coinbases')
    deposits = set()
    for coin in coins[:64]:
        dest = rpc.call('getnewaddress', ['', 'bech32m'], wallet=True)
        amount = Decimal(str(coin['amount'])) - Decimal('0.00001000')
        prevout = {'txid': coin['txid'], 'vout': coin['vout']}
        unsigned = rpc.call('createrawtransaction', [[prevout], {dest: format(amount, '.8f')}])
        signed = rpc.call('signrawtransactionwithwallet', [unsigned], wallet=True)
        check(signed['complete'], 'funding signature missing')
        deposits.add(rpc.call('sendrawtransaction', [signed['hex']]))
    blockhash, = rpc.call('generatetoaddress', [1, miner])
    block = rpc.call('getblock', [blockhash, 1])
    check(len(deposits) == 64 and len(block['tx']) == 65 and set(block['tx'][1:]) == deposits,
          'fixture block must contain exactly the coinbase and 64 funding transactions')
    check(not rpc.call('getrawmempool'), 'fixture left pending transactions')
    return blockhash, block['tx'][1:]


def proof_requests(mode, selected, blockhash):
    groups = [selected] if mode == 'shared_proof' else [[txid] for txid in selected]
    requests = [RPC.request('gettxoutproof', [group, blockhash], i) for i, group in enumerate(groups)]
    return [requests] if mode == 'http_batch' else requests


def fetch(rpc, requests):
    proofs = []
    request_bytes = response_bytes = 0
    for request in requests:
        reply, sent, received = rpc.exchange(request)
        request_bytes += sent
        response_bytes += received
        if isinstance(request, list):
            check(isinstance(reply, list) and len(reply) == len(request), 'batch response count')
            by_id = {item['id']: item for item in reply}
            proofs.extend(rpc.result(by_id[item['id']], item['id']) for item in request)
        else:
            proofs.append(rpc.result(reply, request['id']))
    return proofs, request_bytes, response_bytes


def process_clock(pid):
    clock_id = ctypes.c_int()
    get_clock = ctypes.CDLL(None).clock_getcpuclockid
    get_clock.argtypes = [ctypes.c_int, ctypes.POINTER(ctypes.c_int)]
    get_clock.restype = ctypes.c_int
    error = get_clock(pid, ctypes.byref(clock_id))
    if error:
        raise OSError(error, os.strerror(error))
    return clock_id.value


def run_trials(rpc, pid):
    blockhash, ordered = funding_block(rpc)
    clock_id = process_clock(pid)
    cpu_resolution = time.clock_getres(clock_id)
    order_rng = random.Random(635636)
    trials = []
    selections = {}
    for count in (1, 8, 32, 64):
        selected = ordered[::64 // count]
        selections[str(count)] = selected
        requests = {m: proof_requests(m, selected, blockhash) for m in MODES}
        # Warm every serving path and check the actual mined txids before timing.
        expected = {m: fetch(rpc, requests[m])[0] for m in MODES}
        check(expected['individual'] == expected['http_batch'], 'batch changed a singleton proof')
        for proof, txid in zip(expected['individual'], selected, strict=True):
            check(rpc.call('verifytxoutproof', [proof]) == [txid], 'singleton inclusion mismatch')
        grouped, = expected['shared_proof']
        check(rpc.call('verifytxoutproof', [grouped]) == selected, 'shared inclusion mismatch')
        if count == 1:
            check(expected['individual'] == [grouped], 'one-deposit proof control failed')
        sizes = {m: sum(len(bytes.fromhex(p)) for p in expected[m]) for m in MODES}
        orders = list(itertools.permutations(MODES))
        order_rng.shuffle(orders)
        for repeat, order in enumerate(orders):
            for position, mode in enumerate(order):
                cpu0 = time.clock_gettime_ns(clock_id)
                wall0 = time.perf_counter_ns()
                proofs, sent, received = fetch(rpc, requests[mode])
                elapsed = time.perf_counter_ns() - wall0
                cpu = time.clock_gettime_ns(clock_id) - cpu0
                check(proofs == expected[mode], 'timed proof bytes changed')
                trials.append({'deposits': count, 'repeat': repeat, 'order_index': position,
                               'mode': mode, 'http_requests': len(requests[mode]),
                               'core_process_cpu_ns': cpu, 'client_elapsed_ns': elapsed,
                               'request_body_bytes': sent, 'response_body_bytes': received,
                               'serialized_proof_bytes': sizes[mode]})
    medians = []
    for count in (1, 8, 32, 64):
        for mode in MODES:
            rows = [r for r in trials if r['deposits'] == count and r['mode'] == mode]
            check(sorted(r['order_index'] for r in rows) == [0, 0, 1, 1, 2, 2], 'unbalanced trials')
            medians.append({'deposits': count, 'mode': mode, **{
                key: statistics.median(r[key] for r in rows) for key in
                ('core_process_cpu_ns', 'client_elapsed_ns', 'response_body_bytes', 'serialized_proof_bytes')}})
    return {'schema': 'sitoshi/sweep-funding-proof-rpc-cost/1', 'result': 'PASS',
            'verify_cmd': VERIFY, 'core': rpc.call('getnetworkinfo')['subversion'],
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'machine': platform.machine(), 'kernel': platform.release(),
            'core_cpu_affinity': sorted(os.sched_getaffinity(pid)),
            'core_clock_resolution_seconds': cpu_resolution, 'blockhash': blockhash,
            'selected_txids_in_block_order': selections, 'raw_trials': trials, 'medians': medians,
            'scope': 'Warm loopback RPC with explicit block hash and one reused HTTP client. CPU covers the whole isolated daemon during each trial. Elapsed time includes client JSON handling. HTTP byte counts cover message bodies. Inclusion checks run outside the timer. The shared proof applies to deposits in one block.'}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    check(binary, 'bitcoind binary required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-proof-rpc-') as directory:
        datadir = Path(directory)
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        args = [binary, '-regtest', '-server', '-listen=0', '-dnsseed=0', '-txindex=0',
                '-printtoconsole=0', f'-datadir={datadir}', f'-rpcport={port}']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        rpc = None
        try:
            rpc = ready(proc, datadir, port)
            report = run_trials(rpc, proc.pid)
        finally:
            if rpc is not None:
                rpc.conn.close()
            if proc.poll() is None:
                proc.terminate()
            try:
                proc.wait(timeout=20)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        temp = Path(out.name)
    try:
        temp.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
        check(json.loads(temp.read_text(encoding='utf-8')) == report, 'dataset readback failed')
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'dataset': DATASET.relative_to(ROOT).as_posix(),
                      'core': report['core'], 'medians': report['medians']}))


if __name__ == '__main__':
    main()
