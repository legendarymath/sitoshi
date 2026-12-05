"""Compare offline replacement quotes for a declared set of Core 28 receivers.

All inputs are confirmed native Taproot key-path spends without annexes. Each
replacement preserves the inputs, recipient, and change script. Only change
value and signature width vary. Each receiver holds the same original, with no
fee deltas or descendants. Relay and incremental rates are both 1 sat/vB.
"""
import base64
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]
DATASET = 'benchmarks/sweep_paired_receiver_fee_quote.json'
VERIFY = 'python3 implementation/regtest/sweep_paired_receiver_fee_quote.py'
POLICIES = (10, 20, 40)
ORIGINAL_FEE = 40000
SAT = 100000000


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def sats(btc):
    value = Decimal(str(btc)) * SAT
    require(value == value.to_integral_value(), 'fractional satoshi')
    return int(value)


@contextmanager
def receiver(binary, datadir, policy):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0',
            '-persistmempool=0', '-acceptnonstdtxn=0', '-permitbaremultisig=1',
            '-minrelaytxfee=0.00001000', '-incrementalrelayfee=0.00001000',
            f'-datadir={datadir}', f'-rpcport={port}', f'-bytespersigop={policy}']
    process = subprocess.Popen(args, stdout=subprocess.DEVNULL)
    cookie = datadir / 'regtest' / '.cookie'

    def rpc(method, *params, wallet=False):
        url = f'http://127.0.0.1:{port}/' + ('wallet/bench' if wallet else '')
        auth = base64.b64encode(cookie.read_bytes().strip()).decode()
        request = Request(url, json.dumps({'id': 'bench', 'method': method, 'params': params}).encode(),
                          {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=90) as response:
                reply = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    try:
        deadline = time.monotonic() + 90
        while True:
            require(process.poll() is None, f'bitcoind exited: {process.returncode}')
            try:
                rpc('getblockchaininfo')
                break
            except (OSError, URLError, RuntimeError):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.15)
        version = rpc('getnetworkinfo')['version']
        require(280000 <= version < 290000, f'expected Core 28, got {version}')
        info = rpc('getmempoolinfo')
        require(all(sats(info[field]) == 1000 for field in
                    ('minrelaytxfee', 'incrementalrelayfee', 'mempoolminfee')), 'unexpected relay fee settings')
        require(info['size'] == 0, 'expected a fresh mempool')
        yield rpc
    finally:
        if process.poll() is None:
            try:
                rpc('stop')
            except (OSError, RuntimeError):
                process.terminate()
            try:
                process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                process.kill()
                process.wait()


def compact_small(n):
    require(0 <= n < 253, 'fixture exceeds one-byte CompactSize')
    return bytes([n])


def stripped(coins, pay_script, change_script, fee):
    total = sum(sats(c['amount']) for c in coins)
    outputs = [(SAT, pay_script), (total - SAT - fee, change_script)]
    require(outputs[1][0] > 0, 'insufficient change')
    wire = bytearray(struct.pack('<i', 2) + compact_small(len(coins)))
    for coin in coins:
        wire.extend(bytes.fromhex(coin['txid'])[::-1] + struct.pack('<I', coin['vout']))
        wire.extend(b'\x00' + struct.pack('<I', 0xfffffffd))
    wire.extend(compact_small(len(outputs)))
    for value, script in outputs:
        wire.extend(struct.pack('<Q', value) + compact_small(len(script)) + script)
    return bytes(wire) + bytes(4)


def size_bounds(stripped_bytes, inputs, sigop_cost, policy):
    # Marker and flag add two witness bytes. Key-path stacks use one byte for
    # the count, one for the item length, and 64 or 65 for the signature.
    low_weight = 4 * stripped_bytes + 2 + 66 * inputs
    high_weight = low_weight + inputs
    return tuple((max(weight, policy * sigop_cost) + 3) // 4 for weight in (low_weight, high_weight))


def fee_bound(old_low, new_high):
    # Clear the old feerate even after Core truncates to integral sat/kvB.
    next_rate = (1000 * ORIGINAL_FEE) // old_low + 1
    rate_fee = (next_rate * new_high + 999) // 1000
    return max(ORIGINAL_FEE + new_high, rate_fee)


def sign(rpc, wire, mode):
    signed = rpc('signrawtransactionwithwallet', wire.hex(), [], mode, wallet=True)
    require(signed['complete'], f'incomplete {mode} signature')
    tx = rpc('decoderawtransaction', signed['hex'])
    width = 64 if mode == 'DEFAULT' else 65
    for txin in tx['vin']:
        stack = txin['txinwitness']
        require(len(stack) == 1 and len(bytes.fromhex(stack[0])) == width, 'unexpected witness')
    return {'hex': signed['hex'], 'txid': tx['txid'], 'wtxid': tx['hash'], 'weight': tx['weight']}


def build(rpc):
    rpc('createwallet', 'bench')
    def address_info(kind):
        addr = rpc('getnewaddress', '', kind, wallet=True)
        return rpc('getaddressinfo', addr, wallet=True)
    funding = address_info('bech32m')
    change = bytes.fromhex(address_info('bech32m')['scriptPubKey'])
    taproot = bytes.fromhex(address_info('bech32m')['scriptPubKey'])
    key = bytes.fromhex(address_info('legacy')['pubkey'])
    require(len(key) == 33, 'expected a compressed public key')
    multisig = b'\x51\x21' + key + b'\x51\xae'
    rpc('generatetoaddress', 121, funding['address'])
    coins = sorted((c for c in rpc('listunspent', 101, wallet=True)
                    if c['scriptPubKey'] == funding['scriptPubKey']), key=lambda c: (c['txid'], c['vout']))
    cases = []
    for inputs in (1, 8):
        for label, script, cost in [('p2tr', taproot, 0), ('bare-1-of-1', multisig, 80)]:
            chosen, coins = coins[:inputs], coins[inputs:]
            require(len(chosen) == inputs, 'missing mature fixture outputs')
            wire = stripped(chosen, script, change, ORIGINAL_FEE)
            bounds = {p: size_bounds(len(wire), inputs, cost, p) for p in POLICIES}
            paired = max(fee_bound(lo, hi) for lo, hi in bounds.values())
            independent = fee_bound(min(lo for lo, _ in bounds.values()), max(hi for _, hi in bounds.values()))
            require(paired <= independent, 'pairing increased the fee quote')
            prior = sign(rpc, wire, 'DEFAULT')
            candidates = {}
            for fee in sorted({paired, independent}):
                replacement = stripped(chosen, script, change, fee)
                require(len(replacement) == len(wire), 'stripped size changed')
                candidates[fee] = sign(rpc, replacement, 'ALL')
            cases.append(dict(inputs=inputs, recipient=label, sigop_cost=cost, stripped_bytes=len(wire),
                              bounds=bounds, paired=paired, independent=independent, prior=prior,
                              candidates=candidates, observations=[]))
    return cases


def observe(rpc, case, policy):
    prior = case['prior']
    require(rpc('sendrawtransaction', prior['hex']) == prior['txid'], 'original txid mismatch')
    entry = rpc('getmempoolentry', prior['txid'])
    lo, hi = case['bounds'][policy]
    require(entry['descendantcount'] == 1 and entry['ancestorcount'] == 1, 'unexpected package')
    require(entry['vsize'] == lo and sats(entry['fees']['base']) == ORIGINAL_FEE, 'original size or fee mismatch')
    trials = []
    for fee, tx in case['candidates'].items():
        result = rpc('testmempoolaccept', [tx['hex']])[0]
        require(result.get('allowed') is True, (policy, fee, result))
        require(result['wtxid'] == tx['wtxid'] and sats(result['fees']['base']) == fee, 'quote readback mismatch')
        trials.append({'fee_sat': fee, 'wtxid': tx['wtxid'], 'allowed': True})
    tx = case['candidates'][case['paired']]
    require(rpc('sendrawtransaction', tx['hex']) == tx['txid'], 'replacement txid mismatch')
    replacement = rpc('getmempoolentry', tx['txid'])
    require(replacement['wtxid'] == tx['wtxid'] and replacement['vsize'] == hi, 'replacement size or identity mismatch')
    require(sats(replacement['fees']['base']) == case['paired'], 'replacement fee mismatch')
    require(prior['txid'] not in rpc('getrawmempool'), 'original still in mempool')
    case['observations'].append(dict(bytes_per_sigop=policy, original_vsize=entry['vsize'],
                                     replacement_vsize=replacement['vsize'], local_fee_bound_sat=fee_bound(lo, hi),
                                     admission_trials=trials))


def run():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'bitcoind must be on PATH or supplied via BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-paired-fee-') as tmp:
        for policy in POLICIES:
            with receiver(binary, Path(tmp), policy) as rpc:
                if policy == POLICIES[0]:
                    core = rpc('getnetworkinfo')['subversion']
                    cases = build(rpc)
                for case in cases:
                    observe(rpc, case, policy)
    rows = []
    for case in cases:
        prior = case['prior']
        tx = case['candidates'][case['paired']]
        saving = case['independent'] - case['paired']
        if case['recipient'] == 'p2tr':
            require(saving == 0, 'policy-independent control gained a premium')
        if case['recipient'] == 'bare-1-of-1' and case['inputs'] == 1:
            require(saving > 0, 'single-input multisig control did not separate the quotes')
        rows.append(dict(inputs=case['inputs'], recipient=case['recipient'], stripped_bytes=case['stripped_bytes'],
                         original_wtxid=prior['wtxid'], original_weight_wu=prior['weight'],
                         replacement_wtxid=tx['wtxid'], replacement_weight_wu=tx['weight'],
                         paired_quote_sat=case['paired'], independent_quote_sat=case['independent'],
                         quote_reduction_sat=saving, observations=case['observations']))
    return dict(schema='sitoshi/paired-receiver-fee-quote/1', core=core, verify_cmd=VERIFY,
                bytes_per_sigop=list(POLICIES), original_fee_sat=ORIGINAL_FEE, relay_sat_per_kvb=1000,
                incremental_sat_per_kvb=1000, cases=rows,
                scope='Core 28 wallet fee display. Declared receiver settings, confirmed Taproot key-path inputs, same output scripts, one direct conflict, empty descendant set. Quote differences are upper-bound differences.')


if __name__ == '__main__':
    report = run()
    path = ROOT / DATASET
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=path.parent, delete=False) as output:
        json.dump(report, output, indent=2, allow_nan=False)
        output.write('\n')
    os.replace(output.name, path)
    print(json.dumps({'result': 'PASS', 'core': report['core'], 'dataset': DATASET, 'quotes': [
        {k: row[k] for k in ('inputs', 'recipient', 'paired_quote_sat', 'independent_quote_sat', 'quote_reduction_sat')}
        for row in report['cases']]}))
