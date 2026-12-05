"""Measure the fee-quote value of complete per-input signature history on Core 28."""
import base64
import hashlib
import itertools
import json
import os
import platform
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_signature_history_fee_value.json'
VERIFY = 'python3 implementation/regtest/sweep_signature_history_fee_value.py'
COIN = 100_000_000
DEPOSIT = 1_000_000
POOLS = ('fixed', 'dual', 'peer')


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def btc(sats):
    return format(Decimal(sats) / COIN, '.8f')


class Node:
    def __init__(self, directory, port):
        self.cookie = Path(directory) / 'regtest/.cookie'
        self.url = f'http://127.0.0.1:{port}'

    def call(self, method, args=(), wallet=None):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        endpoint = self.url + (f'/wallet/{wallet}' if wallet else '/')
        data = json.dumps({'id': 1, 'method': method, 'params': args}).encode()
        req = Request(endpoint, data, {'Authorization': f'Basic {auth}', 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=30) as response:
                result = json.load(response)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if result['error']:
            raise RuntimeError(f"{method}: {result['error']}")
        return result['result']


def group(i):
    return ('fixed', 'fixed', 'dual', 'peer')[i % 4]


def signed_parts(node, raw, pool, mode, n):
    # Each wallet holds only its pool's keys. An ALL-only input is never signed DEFAULT.
    signed = node.call('signrawtransactionwithwallet', [raw, [], mode], wallet=pool)
    vins = node.call('decoderawtransaction', [signed['hex']])['vin']
    check(len(vins) == n, 'wrong signed input count')
    parts = {}
    for i, vin in enumerate(vins):
        stack = vin.get('txinwitness', [])
        if group(i) != pool:
            check(not stack, 'wallet produced a signature outside its key pool')
            continue
        check(len(stack) == 1, 'expected one Taproot key-path signature')
        sig = bytes.fromhex(stack[0])
        check(len(sig) == (64 if mode == 'DEFAULT' else 65), 'wrong signature width')
        if mode == 'ALL':
            check(sig[-1] == 1, 'wrong explicit sighash byte')
        parts[i] = sig
    return parts


def witness_tx(raw, signatures):
    body = bytes.fromhex(raw)
    witness = b''.join(bytes((1, len(sig))) + sig for sig in signatures)
    return (body[:4] + b'\x00\x01' + body[4:-4] + witness + body[-4:]).hex()


def vsize_floor(raw, n, credits):
    # Marker and flag weigh 2 WU. Each single-item witness needs two framing bytes.
    weight = 4 * len(bytes.fromhex(raw)) + 2 + 66 * n + credits
    return (weight + 3) // 4


def fee_quote(prior_fee, prior_vb, replacement_vb):
    next_rate = prior_fee * 1000 // prior_vb + 1
    rate_fee = (next_rate * replacement_vb + 999) // 1000
    # This node is configured for 1 sat/vB incremental relay and the prior has no descendants.
    return max(rate_fee, prior_fee + replacement_vb)


def make_case(node, inputs, destinations, n, rate, held_mode):
    total = n * DEPOSIT
    pay, change = destinations

    def template(outputs):
        return node.call('createrawtransaction', [inputs, outputs, 0, True])

    prior_seed = template([{pay: btc(total)}])
    prior_fee = rate * vsize_floor(prior_seed, n, 0)
    prior = template([{pay: btc(total - prior_fee)}])
    own_releases = [[] for _ in inputs]
    short_copy = [None] * n
    wide_copy = [None] * n
    for pool in POOLS:
        modes = ('ALL',) if pool == 'fixed' else ('DEFAULT', 'ALL')
        by_mode = {mode: signed_parts(node, prior, pool, mode, n) for mode in modes}
        for i, sig in by_mode['ALL'].items():
            short_copy[i] = by_mode[modes[0]][i]
            wide_copy[i] = sig
            if pool != 'peer':
                own_releases[i] = [len(by_mode[mode][i]) for mode in modes]
    variants = {}
    for name, sigs in [('short', short_copy), ('wide', wide_copy)]:
        wire = witness_tx(prior, sigs)
        check(node.call('testmempoolaccept', [[wire]])[0]['allowed'], f'invalid {name} prior')
        variants[name] = (wire, node.call('decoderawtransaction', [wire]))
    shortest, widest = (variants[name][1] for name in ('short', 'wide'))
    check(shortest['txid'] == widest['txid'] and shortest['hash'] != widest['hash'], 'prior witness control')
    txid = node.call('sendrawtransaction', [variants[held_mode][0]])
    entry = node.call('getmempoolentry', [txid])
    held_vb = entry['vsize']
    check(held_vb == variants[held_mode][1]['vsize'] and entry['descendantcount'] == 1, 'wrong mempool fixture')
    check(int(Decimal(str(entry['fees']['base'])) * COIN) == prior_fee, 'funding fee mismatch')

    def replacement(fee):
        return template([{pay: btc(total // 2)}, {change: btc(total - total // 2 - fee)}])

    replacement_seed = replacement(prior_fee)
    replacement_vb = vsize_floor(replacement_seed, n, n)
    observed = {}

    def admission(fee):
        if fee not in observed:
            raw = replacement(fee)
            parts = {}
            for pool in POOLS:
                parts.update(signed_parts(node, raw, pool, 'ALL', n))
            wire = witness_tx(raw, [parts[i] for i in range(n)])
            dec = node.call('decoderawtransaction', [wire])
            check(dec['vsize'] == replacement_vb, 'fully signed replacement changed size')
            answer = node.call('testmempoolaccept', [[wire]])[0]
            observed[fee] = {'fee_sat': fee, 'allowed': answer['allowed'], 'reason': answer.get('reject-reason'), 'vsize': dec['vsize'], 'wtxid': dec['hash']}
        return observed[fee]

    boundary = fee_quote(prior_fee, held_vb, replacement_vb)
    lower = admission(boundary - 1)
    check(not lower['allowed'] and 'fee' in (lower['reason'] or '').lower(), f'unexpected lower boundary: {lower}')
    check(admission(boundary)['allowed'], 'Core refused calculated boundary')
    results = {}
    own = {i for i in range(n) if group(i) != 'peer'}
    # Partial recovery deliberately discards whole input histories. A stale prefix cannot earn credit.
    for name, retained in [('complete', own), ('partial', {i for i in own if i % 2 == 0}), ('unavailable', set())]:
        credited = [i for i in sorted(retained) if own_releases[i] and min(own_releases[i]) == 65]
        floor = vsize_floor(prior, n, len(credited))
        quote = fee_quote(prior_fee, floor, replacement_vb)
        check(floor <= shortest['vsize'] <= held_vb, 'recovered floor exceeds eligible prior')
        check(quote >= boundary and admission(quote)['allowed'], f'{name} quote failed')
        results[name] = {'complete_input_records': len(retained), 'credited_inputs': credited, 'prior_floor_vb': floor, 'quote_sat': quote, 'premium_over_core_sat': quote - boundary}
    check(results['complete']['prior_floor_vb'] == shortest['vsize'], 'full record missed exact shortest copy')
    ordered = [results[name]['quote_sat'] for name in ('complete', 'partial', 'unavailable')]
    check(ordered == sorted(ordered), 'discarded evidence reduced fee quote')
    return {'inputs': n, 'prior_rate_setting_sat_per_min_vb': rate, 'held_copy': held_mode, 'prior_txid': txid, 'prior_wtxid': variants[held_mode][1]['hash'], 'prior_fee_sat': prior_fee, 'held_vsize': held_vb, 'shortest_signed_vsize': shortest['vsize'], 'widest_signed_vsize': widest['vsize'], 'replacement_vsize': replacement_vb, 'core_boundary_sat': boundary, 'saving_complete_vs_unavailable_sat': ordered[-1] - ordered[0], 'history': results, 'core_admission': [observed[k] for k in sorted(observed)]}


def measure(node):
    network = node.call('getnetworkinfo')
    check(280000 <= network['version'] < 290000, 'requires Bitcoin Core 28.x')
    check(node.call('getblockchaininfo')['chain'] == 'regtest', 'requires regtest')
    relay = Decimal(str(node.call('getmempoolinfo')['incrementalrelayfee'])) * COIN
    check(relay == 1000, 'unexpected incremental relay setting')
    for wallet in ('fund', *POOLS):
        node.call('createwallet', [wallet])

    def address(wallet):
        return node.call('getnewaddress', ['', 'bech32m'], wallet=wallet)

    miner = address('fund')
    node.call('generatetoaddress', [101, miner])
    matrix = list(itertools.product((12, 32), (25, 400), ('short', 'wide')))
    bundles = [[address(group(i)) for i in range(n)] for n, _, _ in matrix]
    payments = {addr: btc(DEPOSIT) for bundle in bundles for addr in bundle}
    funding = node.call('sendmany', ['', payments], wallet='fund')
    funded = node.call('getrawtransaction', [funding, True])
    outputs = {out['scriptPubKey'].get('address'): out['n'] for out in funded['vout']}
    node.call('generatetoaddress', [1, miner])
    rows = []
    for (n, rate, mode), bundle in zip(matrix, bundles):
        inputs = [{'txid': funding, 'vout': outputs[addr]} for addr in bundle]
        rows.append(make_case(node, inputs, (address('fund'), address('fund')), n, rate, mode))
    check(len(rows) == 8 and len({r['prior_txid'] for r in rows}) == 8, 'independence check')
    return {'schema': 'sitoshi/sweep-signature-history-fee-value/1', 'result': 'PASS', 'verify_cmd': VERIFY, 'core': network['subversion'], 'platform': platform.platform(), 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'incremental_relay_sat_per_kvb': int(relay), 'scope': 'Single direct conflict without descendants. Two disjoint Core wallet key pools model one signing authority. Each retained input record covers its entire release history. Recovery masks model availability and do not authenticate backup freshness. Every replacement uses ALL on all inputs.', 'cases': rows}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    check(binary, 'set BITCOIND to a Bitcoin Core 28 executable')
    with tempfile.TemporaryDirectory(prefix='sitoshi-history-fee-') as d:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(d, port)
        proc = subprocess.Popen([binary, f'-datadir={d}', '-regtest', '-server=1', '-listen=0', '-connect=0', f'-rpcport={port}', '-fallbackfee=0.0002', '-incrementalrelayfee=0.00001000', '-printtoconsole=0'])
        try:
            for _ in range(300):
                check(proc.poll() is None, 'private regtest node exited during startup')
                try:
                    node.call('getblockcount')
                    break
                except (FileNotFoundError, URLError, RuntimeError):
                    time.sleep(0.1)
            else:
                raise RuntimeError('private regtest RPC startup timed out')
            report = measure(node)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, encoding='utf-8', delete=False) as f:
        json.dump(report, f, indent=2, allow_nan=False)
        f.write('\n')
        temp = Path(f.name)
    try:
        check(json.loads(temp.read_text()) == report, 'dataset readback mismatch')
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'result': report['result'], 'core': report['core'], 'dataset': str(DATASET.relative_to(ROOT)), 'cases': [{k: r[k] for k in ('inputs', 'prior_rate_setting_sat_per_min_vb', 'held_copy', 'core_boundary_sat', 'saving_complete_vs_unavailable_sat')} for r in report['cases']]}))


if __name__ == '__main__':
    main()
