"""Measure the value of local signature knowledge for an isolated RBF replacement.

Each prior pays one P2TR output. Its replacement spends the same confirmed
inputs, pays two P2TR outputs, and carries ALL signatures. There are no children.
The three views share a replacement quote. Only prior-size information varies.
Core admission authenticates the completed prior. Local signatures counted in
this experiment must survive byte for byte in that admitted transaction.
"""
import base64
import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_cosigner_fee_quote_readback.json'
PRIOR_FEE = 200_000
DEPOSIT = 1_000_000
SECOND_OUTPUT = 100_000


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def btc(sats):
    whole, fraction = divmod(sats, 100_000_000)
    return f'{whole}.{fraction:08d}'


def ceil_div(a, b):
    return (a + b - 1) // b


def quote(prior_vb, replacement_vb):
    # One direct conflict, no descendants, 1 sat/vB incremental relay fee.
    prior_sat_per_kvb = 1000 * PRIOR_FEE // prior_vb
    rate_step = ceil_div((prior_sat_per_kvb + 1) * replacement_vb, 1000)
    return max(PRIOR_FEE + replacement_vb, rate_step)


class Node:
    def __init__(self, datadir, port):
        self.url = f'http://127.0.0.1:{port}'
        self.cookie = datadir / 'regtest' / '.cookie'
        self.http = build_opener(ProxyHandler({}))

    def call(self, method, *params, wallet=None):
        url = self.url + ('/wallet/' + wallet if wallet else '/')
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        data = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params}).encode()
        req = Request(url, data, {'Content-Type': 'application/json', 'Authorization': 'Basic ' + auth})
        try:
            with self.http.open(req, timeout=30) as reply:
                result = json.load(reply)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if result['error']:
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']


def address(node, wallet):
    return node.call('getnewaddress', '', 'bech32m', wallet=wallet)


def digest_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as source:
        for chunk in iter(lambda: source.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def read_witness(vin, mode):
    stack = vin.get('txinwitness', [])
    check(len(stack) == 1, 'expected one key-path witness item')
    sig = bytes.fromhex(stack[0])
    if mode == 'ALL':
        check(len(sig) == 65 and sig[-1] == 1, 'expected explicit SIGHASH_ALL')
    else:
        check(len(sig) == 64, 'expected implicit SIGHASH_DEFAULT')
    return sig


def sign_pair(node, unsigned, left_mode, right_mode):
    partial = node.call('signrawtransactionwithwallet', unsigned, [], left_mode, wallet='left')
    check(not partial['complete'], 'left wallet unexpectedly signed the full sweep')
    final = node.call('signrawtransactionwithwallet', partial['hex'], [], right_mode, wallet='right')
    check(final['complete'], 'right wallet did not complete the sweep')
    return partial['hex'], final['hex']


def measure(node, miner, count, left_mode, right_mode):
    left_count = 3
    owners = ['left'] * left_count + ['right'] * (count - left_count)
    deposits = [address(node, owner) for owner in owners]
    fund = node.call('sendmany', '', {addr: btc(DEPOSIT) for addr in deposits}, wallet='left')
    node.call('generatetoaddress', 1, miner)
    funding = node.call('gettransaction', fund, wallet='left')
    check(funding['confirmations'] >= 1, 'funding must be confirmed')
    parent = node.call('decoderawtransaction', funding['hex'])
    indices = {o['scriptPubKey'].get('address'): o['n'] for o in parent['vout']}
    inputs = [{'txid': fund, 'vout': indices[a], 'sequence': 4294967293} for a in deposits]
    recipient, change = address(node, 'left'), address(node, 'right')
    total = count * DEPOSIT
    raw = node.call('createrawtransaction', inputs, [{recipient: btc(total - PRIOR_FEE)}])
    base_weight = 4 * len(bytes.fromhex(raw)) + 2 + 66 * count
    partial, signed = sign_pair(node, raw, left_mode, right_mode)
    local = node.call('decoderawtransaction', partial)
    prior = node.call('decoderawtransaction', signed)
    observed = []
    for i, vin in enumerate(prior['vin']):
        mode = left_mode if i < left_count else right_mode
        sig = read_witness(vin, mode)
        if i < left_count:
            check(read_witness(local['vin'][i], mode) == sig, 'local signature changed at handoff')
        else:
            check(not local['vin'][i].get('txinwitness'), 'peer signature already present')
        observed.append(int(len(sig) == 65))
    txid = node.call('sendrawtransaction', signed)
    entry = node.call('getmempoolentry', txid)
    check(entry['weight'] == prior['weight'] == base_weight + sum(observed), 'prior weight disagrees with witness readback')
    check(entry['vsize'] == ceil_div(entry['weight'], 4), 'prior vsize disagrees with weight')
    check(round(entry['fees']['base'] * 100_000_000) == PRIOR_FEE, 'prior fee disagrees with Core')
    check(entry['descendantcount'] == entry['ancestorcount'] == 1, 'expected an isolated prior')

    probes = {}
    replacement_sizes = set()

    def admitted(fee):
        if fee in probes:
            return probes[fee]['allowed']
        outputs = [{recipient: btc(total - SECOND_OUTPUT - fee)}, {change: btc(SECOND_OUTPUT)}]
        unsigned = node.call('createrawtransaction', inputs, outputs)
        expected_weight = 4 * len(bytes.fromhex(unsigned)) + 2 + 67 * count
        _, candidate = sign_pair(node, unsigned, 'ALL', 'ALL')
        decoded = node.call('decoderawtransaction', candidate)
        check(decoded['weight'] == expected_weight, 'replacement did not realize its ALL upper quote')
        replacement_sizes.add(decoded['vsize'])
        check(len(replacement_sizes) == 1, 'fee search changed the signed replacement size')
        result, = node.call('testmempoolaccept', [candidate])
        check(result['txid'] == decoded['txid'], 'admission receipt identifies a different candidate')
        if result['allowed']:
            check(result['vsize'] == decoded['vsize'], 'admission size differs from decoded size')
            check(round(result['fees']['base'] * 100_000_000) == fee, 'admitted fee differs from candidate fee')
        else:
            check('fee' in result.get('reject-reason', '').lower(), f'unrelated refusal at {fee}: {result}')
        probes[fee] = {'allowed': result['allowed'], 'reason': result.get('reject-reason'), 'txid': decoded['txid']}
        return result['allowed']

    low, high = PRIOR_FEE, 2 * PRIOR_FEE
    check(not admitted(low) and admitted(high), 'fee search did not bracket the transition')
    while high - low > 1:
        mid = (low + high) // 2
        if admitted(mid):
            high = mid
        else:
            low = mid
    check(not admitted(high - 1) and admitted(high), 'missing adjacent Core receipts')
    replacement_vb, = replacement_sizes
    views = []
    for label, known in [('unsigned', 0), ('local', sum(observed[:left_count])), ('final', sum(observed))]:
        lower_vb = ceil_div(base_weight + known, 4)
        check(lower_vb <= entry['vsize'], 'observed signatures exceed actual signed size')
        if label == 'final':
            check(lower_vb == entry['vsize'], 'full witness readback did not recover the prior vsize')
        fee = quote(lower_vb, replacement_vb)
        accepted = admitted(fee)
        check(accepted == (fee >= high), 'quote probe disagrees with measured fee boundary')
        views.append({'view': label, 'verified_all_count': known, 'prior_lower_vb': lower_vb,
                      'quoted_sat': fee, 'quote_minus_first_admitted_sat': fee - high, 'core_admitted_quote': accepted})
    check(node.call('getmempoolentry', txid)['descendantcount'] == 1, 'probe altered the live prior')
    return {'inputs': count, 'left_inputs': left_count, 'left_mode': left_mode, 'right_mode': right_mode,
            'prior_txid': txid, 'prior_default_weight_wu': base_weight, 'prior_weight_wu': entry['weight'],
            'prior_vb': entry['vsize'], 'replacement_vb': replacement_vb, 'first_admitted_sat': high,
            'views': views, 'fee_probes': [{'fee_sat': f, **probes[f]} for f in sorted(probes)]}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        for base in (Path('/workspace/sitoshi'), Path('/opt'), Path('/usr/local')):
            paths = sorted(p for pat in ('bin/bitcoind', 'bitcoin*/bin/bitcoind') for p in base.glob(pat))
            if paths:
                binary = str(paths[0])
                break
    check(binary, 'Bitcoin Core bitcoind executable is required')
    binary = shutil.which(binary) or binary
    with tempfile.TemporaryDirectory(prefix='sitoshi-cosigner-fee-') as tmp:
        datadir = Path(tmp)
        with socket.socket() as reserve:
            reserve.bind(('127.0.0.1', 0))
            port = reserve.getsockname()[1]
        node = Node(datadir, port)
        args = [binary, '-regtest', f'-datadir={tmp}', f'-rpcport={port}', '-listen=0', '-connect=0',
                '-dnsseed=0', '-server=1', '-printtoconsole=0', '-fallbackfee=0.00002000',
                '-minrelaytxfee=0.00001000', '-incrementalrelayfee=0.00001000']
        proc = subprocess.Popen(args)
        try:
            deadline = time.monotonic() + 60
            while True:
                try:
                    info = node.call('getnetworkinfo')
                    break
                except (OSError, RuntimeError) as exc:
                    if proc.poll() is not None or time.monotonic() >= deadline:
                        raise RuntimeError('private regtest failed to start') from exc
                    time.sleep(0.15)
            check(280000 <= info['version'] < 290000, 'this receipt targets Core 28')
            check(node.call('getblockchaininfo')['chain'] == 'regtest', 'wrong chain')
            policy = node.call('getmempoolinfo')
            check(round(policy['incrementalrelayfee'] * 100_000_000) == 1000, 'unexpected incremental relay fee')
            for name in ('left', 'right'):
                node.call('createwallet', name)
            miner = address(node, 'left')
            node.call('generatetoaddress', 105, miner)
            rows = [measure(node, miner, n, left, right) for n, left, right in
                    itertools.product((8, 9), ('DEFAULT', 'ALL'), ('DEFAULT', 'ALL'))]
        finally:
            if proc.poll() is None:
                try:
                    node.call('stop')
                except (OSError, RuntimeError):
                    proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    local_savings = [r['views'][0]['quoted_sat'] - r['views'][1]['quoted_sat'] for r in rows]
    report = {'result': 'PASS', 'core': info['subversion'], 'binary_sha256': digest_file(binary),
              'scope': 'Core 28 isolated key-path RBF fee policy. Local signatures are authenticated retrospectively by admission of the prior. The experiment exercises the fee display arithmetic only.',
              'prior_fee_sat': PRIOR_FEE, 'incremental_relay_sat_per_kvb': 1000,
              'quote_rule': 'max(F + V, ceil((floor(1000*F/v_lo) + 1)*V/1000))',
              'views_per_history': 3, 'histories': rows,
              'all_local_quotes_admitted': all(r['views'][1]['core_admitted_quote'] for r in rows),
              'local_savings_vs_unsigned_sat': local_savings,
              'verify_cmd': 'python3 implementation/regtest/sweep_cosigner_fee_quote_readback.py'}
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=DATASET.parent, delete=False) as handle:
        json.dump(report, handle, indent=2, allow_nan=False)
        handle.write('\n')
        temp = Path(handle.name)
    try:
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'core': info['subversion'],
                      'histories': len(rows), 'local_quotes_all_admitted': report['all_local_quotes_admitted'],
                      'local_savings_vs_unsigned_sat': local_savings,
                      'first_admitted_sat': [r['first_admitted_sat'] for r in rows]}))


if __name__ == '__main__':
    main()
