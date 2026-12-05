"""Measure the transactions a sponsor must make available to relay each DR-3 reserve marker."""
import argparse
import base64
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


SAT = 100_000_000
FUND = 1_000_000
FEE = 1_000
RUNGS = 9
VERIFY = 'python3 implementation/regtest/dormant_reserve_rung_availability.py --output benchmarks/dormant_reserve_rung_availability.json'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def btc(sats):
    return format(Decimal(sats) / SAT, '.8f')


def sats(amount):
    value = Decimal(amount) * SAT
    check(value == value.to_integral_value(), 'fractional satoshi')
    return int(value)


def executable():
    candidates = [os.environ.get('BITCOIND'), shutil.which('bitcoind'), '/opt/bitcoin/bin/bitcoind', '/workspace/bitcoin/bin/bitcoind']
    candidates.extend(sorted(Path('/workspace').glob('bitcoin-*/bin/bitcoind')))
    for candidate in candidates:
        if candidate and Path(candidate).is_file() and os.access(candidate, os.X_OK):
            return str(Path(candidate).resolve())
    raise RuntimeError('Set BITCOIND to the Bitcoin Core daemon executable')


class Node:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        password = secrets.token_hex(24)
        self.url = f'http://127.0.0.1:{port}'
        self.auth = 'Basic ' + base64.b64encode(f'bench:{password}'.encode()).decode()
        self.log = Path(directory) / 'regtest' / 'debug.log'
        self.process = subprocess.Popen([executable(), '-regtest', f'-datadir={directory}', '-server=1', '-listen=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0', '-acceptnonstdtxn=0', '-datacarrier=1', '-fallbackfee=0.0002', f'-rpcport={port}', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-rpcuser=bench', f'-rpcpassword={password}'])

    def call(self, method, *params, wallet=False):
        body = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params}).encode()
        req = Request(self.url + ('/wallet/sponsor' if wallet else '/'), body, {'Authorization': self.auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=30) as reply:
                data = json.load(reply, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if data.get('error'):
            raise RuntimeError(f'{method}: {data["error"]}')
        return data['result']

    def ready(self):
        deadline = time.monotonic() + 60
        while self.process.poll() is None and time.monotonic() < deadline:
            try:
                check(self.call('getblockchaininfo')['chain'] == 'regtest', 'unexpected chain')
                return
            except (RuntimeError, URLError, OSError):
                time.sleep(0.2)
        detail = self.log.read_text(errors='replace')[-2000:] if self.log.exists() else ''
        raise RuntimeError('isolated Core node did not start: ' + detail)

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()

    def address(self):
        return self.call('getnewaddress', '', 'bech32', wallet=True)


def coin(decoded, output):
    return {'txid': decoded['txid'], 'vout': output['n'], 'scriptPubKey': output['scriptPubKey']['hex'], 'amount': btc(sats(output['value']))}


def marker(layout, rung):
    return hashlib.sha256(f'sitoshi/dr3/rung-availability/v1/{layout}/{rung}'.encode()).hexdigest()


def signed_marker(node, layout, rung, prev, amounts):
    payload = marker(layout, rung)
    outputs = [{'data': payload}] + [{node.address(): btc(n)} for n in amounts]
    raw = node.call('createrawtransaction', [{'txid': prev['txid'], 'vout': prev['vout']}], outputs, 0, True)
    signed = node.call('signrawtransactionwithwallet', raw, [prev], wallet=True)
    check(signed['complete'], f'could not pre-sign {layout} rung {rung}')
    tx = node.call('decoderawtransaction', signed['hex'])
    check(len(tx['vin']) == 1 and (tx['vin'][0]['txid'], tx['vin'][0]['vout']) == (prev['txid'], prev['vout']), 'funding outpoint mismatch')
    check(tx['vout'][0]['scriptPubKey']['hex'] == '6a20' + payload and sats(tx['vout'][0]['value']) == 0, 'marker mismatch')
    change = [coin(tx, out) for out in tx['vout'][1:]]
    actual = [sats(c['amount']) for c in change]
    check(actual == amounts and sats(prev['amount']) - sum(actual) == FEE, 'signed sponsor change or fee mismatch')
    return {'rung': rung, 'raw': signed['hex'], 'txid': tx['txid'], 'parent': prev['txid'], 'marker': payload, 'weight': tx['weight'], 'vsize': tx['vsize'], 'change': change}


def build(node, layout, funding):
    if layout == 'eight_children':
        share, extra = divmod(FUND - FEE, RUNGS - 1)
        root = signed_marker(node, layout, 0, funding, [share + extra] + [share] * (RUNGS - 2))
        children = [signed_marker(node, layout, i, prev, [sats(prev['amount']) - FEE]) for i, prev in enumerate(root['change'], 1)]
        return [root] + children
    order = list(range(RUNGS)) if layout == 'ascending' else [0, RUNGS - 1, *range(1, RUNGS - 1)]
    rows = []
    prev = funding
    for rung in order:
        row = signed_marker(node, layout, rung, prev, [sats(prev['amount']) - FEE])
        rows.append(row)
        prev = row['change'][0]
    return rows


def probe(node, row):
    result, = node.call('testmempoolaccept', [row['raw']])
    check(result['txid'] == row['txid'] and isinstance(result.get('allowed'), bool), 'incomplete Core admission result')
    return {'allowed': result['allowed'], 'reason': result.get('reject-reason'), 'details': result.get('reject-details')}


def send(node, row):
    check(node.call('sendrawtransaction', row['raw']) == row['txid'], 'submitted txid mismatch')


def run(node):
    node.ready()
    node.call('createwallet', 'sponsor')
    miner = node.address()
    node.call('generatetoaddress', 101, miner)
    layouts = ['ascending', 'highest_second', 'eight_children']
    addresses = {name: node.address() for name in layouts}
    funding_id = node.call('sendmany', '', {addr: btc(FUND) for addr in addresses.values()}, wallet=True)
    funding_block, = node.call('generatetoaddress', 1, miner)
    funding = node.call('getrawtransaction', funding_id, True, funding_block)
    fixtures = {}
    for name, addr in addresses.items():
        out, = [v for v in funding['vout'] if v['scriptPubKey'].get('address') == addr]
        check(sats(out['value']) == FUND, 'unequal initial funding')
        fixtures[name] = build(node, name, coin(funding, out))
    reports = {}
    for name, rows in fixtures.items():
        root = rows[0]
        send(node, root)
        probes = {row['rung']: probe(node, row) for row in rows[1:]}
        for row in rows[1:]:
            check(probes[row['rung']]['allowed'] == (row['parent'] == root['txid']), f'unexpected admission for {name} rung {row["rung"]}: {probes[row["rung"]]}')
        for row in rows[1:]:
            send(node, row)
        entries = []
        closures = {funding_id: set()}
        for row in rows:
            txid = row['txid']
            ancestors = closures[row['parent']] | {txid}
            closures[txid] = ancestors
            entry = node.call('getmempoolentry', txid)
            actual = set(node.call('getmempoolancestors', txid)) | {txid}
            check(actual == ancestors and entry['ancestorcount'] == len(actual), 'ancestor membership mismatch')
            check(sats(entry['fees']['base']) == FEE and sats(entry['fees']['ancestor']) == len(actual) * FEE, 'Core fee mismatch')
            check(entry['ancestorsize'] == sum(r['vsize'] for r in rows if r['txid'] in actual), 'ancestor vsize mismatch')
            entries.append({'rung': row['rung'], 'txid': txid, 'weight_wu': row['weight'], 'vsize': row['vsize'], 'required_transactions_including_self': entry['ancestorcount'], 'required_vbytes_including_self': entry['ancestorsize'], 'required_fee_sat_including_self': sats(entry['fees']['ancestor'])})
        reports[name] = {'admission_with_only_own_root_available': probes, 'rungs': sorted(entries, key=lambda r: r['rung']), 'total_weight_wu': sum(r['weight'] for r in rows), 'total_fee_sat': FEE * len(rows)}
    blockhash, = node.call('generatetoaddress', 1, miner)
    mined = {tx['txid']: tx for tx in node.call('getblock', blockhash, 2)['tx']}
    for name, rows in fixtures.items():
        live = []
        for row in rows:
            tx = mined[row['txid']]
            check(tx['weight'] == row['weight'] and tx['vout'][0]['scriptPubKey']['hex'] == '6a20' + row['marker'], 'mined marker mismatch')
            for out in row['change']:
                unspent = node.call('gettxout', out['txid'], out['vout'], False)
                if unspent is not None:
                    check(unspent['confirmations'] == 1 and sats(unspent['value']) == sats(out['amount']), 'confirmed change mismatch')
                    live.append(sats(unspent['value']))
        check(sum(live) == FUND - len(rows) * FEE, 'sponsor balance mismatch')
        check(len(live) == (RUNGS - 1 if name == 'eight_children' else 1), 'terminal sponsor output count mismatch')
        reports[name]['confirmed_change_sat'] = live
        reports[name]['confirmed_change_outputs'] = len(live)
    return {'schema': 'sitoshi/dormant-reserve-rung-availability/1', 'result': 'PASS', 'core_version': node.call('getnetworkinfo')['version'], 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY, 'funding_txid': funding_id, 'funding_sat_per_layout': FUND, 'confirmation_block': blockhash, 'layouts': reports, 'scope': 'Each layout spends a distinct equal-valued output from the same confirmed funding transaction. All sponsor transactions are signed before relay. Each admission probe supplies one transaction to one standard-policy regtest node with only its own layout root available as an unconfirmed ancestor. The reported fee includes the selected transaction and its unconfirmed ancestors. Markers are distinct synthetic 32-byte payloads. The test measures sponsor dependencies and confirmed change. It does not exercise CR-F openings, determine an admissible reserve schedule, or measure network propagation.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-rung-') as directory:
        node = Node(directory)
        try:
            report = run(node)
        finally:
            node.close()
    data = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=args.output.parent, encoding='utf-8', delete=False) as tmp:
            tmp.write(data)
        os.replace(tmp.name, args.output)
    print(data, end='')


if __name__ == '__main__':
    main()
