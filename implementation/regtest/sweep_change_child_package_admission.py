"""Measure direct package admission for the two fee choices from Turn 556."""
import base64
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_change_child_package_admission.json'
SAT = 100_000_000
PARENT_FEE = 2_400
CHILD_FEES = (1_600, 3_330)


def check(value, message):
    if not value:
        raise RuntimeError(message)


def btc(sat):
    return format(Decimal(sat) / SAT, '.8f')


def sats(amount):
    value = Decimal(str(amount)) * SAT
    check(value == value.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(value)


@contextmanager
def node(binary, directory, floor):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0',
            '-dnsseed=0', '-persistmempool=0', '-printtoconsole=0',
            '-fallbackfee=0.00020000', '-incrementalrelayfee=0.00001000',
            '-rpcbind=127.0.0.1', f'-rpcport={port}', f'-datadir={directory}',
            f'-minrelaytxfee={btc(1000 * floor)}']
    cookie = directory / 'regtest/.cookie'
    with (directory / 'startup.log').open('ab') as log:
        proc = subprocess.Popen(args, stdout=log, stderr=log)
    def rpc(method, *params, wallet=False):
        path = '/wallet/sweep' if wallet else '/'
        token = base64.b64encode(cookie.read_bytes().strip()).decode()
        request = Request(f'http://127.0.0.1:{port}{path}',
                          data=json.dumps({'id': 1, 'method': method, 'params': params}).encode(),
                          headers={'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=45) as response:
                reply = json.load(response, parse_float=Decimal)
        except HTTPError as error:
            raise RuntimeError(f'{method}: {error.read().decode()}') from error
        if reply.get('error') is not None:
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']
    try:
        deadline = time.monotonic() + 60
        while True:
            if proc.poll() is not None or time.monotonic() >= deadline:
                raise RuntimeError('regtest startup failed: ' + (directory / 'startup.log').read_text(errors='replace')[-1500:])
            try:
                rpc('getblockcount')
                break
            except (OSError, URLError, RuntimeError):
                time.sleep(0.1)
        yield rpc
    finally:
        if proc.poll() is None:
            try:
                rpc('stop')
                proc.wait(timeout=30)
            except Exception:
                proc.kill()
                proc.wait()
                raise


def build_fixture(rpc):
    rpc('createwallet', 'sweep')
    def address():
        return rpc('getnewaddress', '', 'bech32m', wallet=True)
    def script(addr):
        return rpc('getaddressinfo', addr, wallet=True)['scriptPubKey']
    def sign(inputs, outputs, prevouts):
        raw = rpc('createrawtransaction', inputs, outputs)
        signed = rpc('signrawtransactionwithwallet', raw, prevouts, 'DEFAULT', wallet=True)
        check(signed['complete'], f'incomplete wallet signature: {signed.get("errors")}')
        tx = rpc('decoderawtransaction', signed['hex'])
        return tx, signed['hex']

    miner = address()
    rpc('generatetoaddress', 101, miner)
    deposits = [address() for _ in range(13)]
    funding_id = rpc('sendmany', '', {addr: btc(1_000_000) for addr in deposits}, wallet=True)
    block = rpc('generatetoaddress', 1, miner)[0]
    funding = rpc('getrawtransaction', funding_id, True, block)
    wanted = {script(addr) for addr in deposits}
    outputs = [v for v in funding['vout'] if v['scriptPubKey']['hex'] in wanted]
    check(len(wanted) == len(outputs) == 13, 'funding must produce 13 distinct deposits')
    check({v['scriptPubKey']['hex'] for v in outputs} == wanted, 'funding script mismatch')
    for v in outputs:
        coin = rpc('gettxout', funding_id, v['n'])
        check(coin and coin['scriptPubKey']['hex'] == v['scriptPubKey']['hex'] and
              sats(coin['value']) == sats(v['value']) == 1_000_000, 'unexpected funded prevout')
    inputs = [{'txid': funding_id, 'vout': v['n'], 'sequence': 4294967293} for v in outputs]
    change, payment, destination = address(), address(), address()
    parent, parent_hex = sign(inputs, [{payment: btc(12_700_000)}, {change: btc(297_600)}], [])
    check(13_000_000 - sum(sats(v['value']) for v in parent['vout']) == PARENT_FEE and
          parent['vsize'] == 844, 'parent fee or signed vsize differs from Turn 556')
    change_script = script(change)
    change_out, = [v for v in parent['vout'] if v['scriptPubKey']['hex'] == change_script]
    outpoint = {'txid': parent['txid'], 'vout': change_out['n']}
    prev = dict(outpoint, scriptPubKey=change_script, amount=btc(297_600))
    children = {}
    for fee in CHILD_FEES:
        tx, raw = sign([dict(outpoint, sequence=4294967293)], [{destination: btc(297_600 - fee)}], [prev])
        check(297_600 - sum(sats(v['value']) for v in tx['vout']) == fee and
              tx['vsize'] == 111, 'child fee or signed vsize differs from Turn 556')
        children[fee] = {'txid': tx['txid'], 'wtxid': tx['hash'], 'vsize': tx['vsize'], 'hex': raw}
    return {'funding_txid': funding_id, 'funding_hex': funding['hex'], 'tip': block,
            'parent': {'txid': parent['txid'], 'wtxid': parent['hash'], 'vsize': parent['vsize'],
                       'fee_sat': PARENT_FEE, 'change_vout': change_out['n'], 'hex': parent_hex},
            'children_by_fee_sat': children}


def submit_trial(rpc, fixture, floor, child_fee):
    check(rpc('getbestblockhash') == fixture['tip'] and rpc('getrawmempool') == [],
          'each trial must start with the same chain tip and an empty mempool')
    info = rpc('getmempoolinfo')
    check(sats(info['minrelaytxfee']) == sats(info['mempoolminfee']) == 1000 * floor,
          'effective mempool floor differs from the configured floor')
    parent = fixture['parent']
    child = fixture['children_by_fee_sat'][child_fee]
    single, = rpc('testmempoolaccept', [parent['hex']])
    check(single['allowed'] == (floor == 1), 'unexpected standalone parent decision')
    check(rpc('getrawmempool') == [], 'standalone probe changed trial state')
    reply = rpc('submitpackage', [parent['hex'], child['hex']])
    pool = set(rpc('getrawmempool'))
    expected = {parent['txid'], child['txid']}
    check(pool <= expected and (child['txid'] not in pool or parent['txid'] in pool),
          'unexpected mempool membership')
    check((reply['package_msg'] == 'success') == (pool == expected),
          'RPC outcome disagrees with actual mempool membership')
    if floor == 1:
        check(pool == expected, 'the low-floor control must admit both signed transactions')
    if pool != expected:
        check('fee' in json.dumps(reply, default=str).lower() and
              any('fee' in str(item.get('error', '')).lower() for item in reply['tx-results'].values()),
              f'package failure lacks a transaction fee diagnostic: {reply}')
    for txid in pool:
        entry = rpc('getmempoolentry', txid)
        member, fee = (parent, PARENT_FEE) if txid == parent['txid'] else (child, child_fee)
        check(entry['wtxid'] == member['wtxid'] and entry['vsize'] == member['vsize'] and
              sats(entry['fees']['base']) == fee, 'admitted transaction differs from fixture')
    return {'min_relay_sat_per_kvb': floor * 1000, 'mempool_min_sat_per_kvb': sats(info['mempoolminfee']),
            'package_fee_sat': PARENT_FEE + child_fee, 'package_vsize': parent['vsize'] + child['vsize'],
            'standalone_probe': single, 'submitpackage_reply': reply,
            'parent_in_pool': parent['txid'] in pool, 'child_in_pool': child['txid'] in pool}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    check(binary, 'set BITCOIND to the Bitcoin Core executable')
    trials = []
    with tempfile.TemporaryDirectory(prefix='sitoshi-package-') as tmp:
        directory = Path(tmp)
        with node(binary, directory, 1) as rpc:
            network = rpc('getnetworkinfo')
            check(280000 <= network['version'] < 290000, 'this comparison requires Bitcoin Core 28.x')
            fixture = build_fixture(rpc)
        for floor in (1, 5):
            for fee in CHILD_FEES:
                with node(binary, directory, floor) as rpc:
                    trials.append(submit_trial(rpc, fixture, floor, fee))
    report = {'schema': 'sitoshi/sweep-change-child-package-admission/1', 'core': network['subversion'],
              'scope': 'direct submitpackage RPC on stock Core with Taproot key-path inputs',
              'verify_cmd': 'python3 implementation/regtest/sweep_change_child_package_admission.py',
              'fixture': fixture, 'trials': trials}
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False) as out:
        json.dump(report, out, default=str, indent=2)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps({'result': 'PASS', 'core': network['subversion'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'trials': [{k: row[k] for k in ('min_relay_sat_per_kvb', 'package_fee_sat',
                                 'parent_in_pool', 'child_in_pool')} for row in trials]}))


if __name__ == '__main__':
    main()
