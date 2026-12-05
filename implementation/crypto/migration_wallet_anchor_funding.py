"""Check wallet funding and relay of a committed P2A output on private regtest."""

import base64
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


P2A = bytes.fromhex('51024e73')
COIN = 100_000_000
CHILD_FEE = 12_600


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sats(amount):
    value = Decimal(str(amount)) * COIN
    require(value == value.to_integral_value(), 'fractional satoshi')
    return int(value)


def unsigned_v3(inputs, outputs):
    # All counts and script lengths in these fixtures use one-byte CompactSize.
    require(0 < len(inputs) < 253 and 0 < len(outputs) < 253, 'fixture count')
    wire = bytearray(struct.pack('<iB', 3, len(inputs)))
    for txid, vout in inputs:
        wire.extend(bytes.fromhex(txid)[::-1])
        wire.extend(struct.pack('<IBI', vout, 0, 0xfffffffd))
    wire.append(len(outputs))
    for value, script in outputs:
        require(0 <= value <= 21_000_000 * COIN and len(script) < 253, 'fixture output')
        wire.extend(struct.pack('<QB', value, len(script)))
        wire.extend(script)
    wire.extend(struct.pack('<I', 0))
    return wire.hex()


class Core:
    def __init__(self, directory, port):
        self.cookie = directory / 'regtest' / '.cookie'
        self.base = f'http://127.0.0.1:{port}'

    def call(self, method, params=(), wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        data = json.dumps({'jsonrpc': '1.0', 'id': 'survey', 'method': method, 'params': list(params)}).encode()
        url = self.base + ('/wallet/survey' if wallet else '/')
        req = Request(url, data, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=90) as response:
                reply = json.load(response)
        except HTTPError as error:
            with error:
                detail = error.read().decode(errors='replace')
            raise RuntimeError(f'{method}: HTTP {error.code} {detail}') from error
        if reply.get('error') is not None:
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    def wallet(self, method, *params):
        return self.call(method, params, wallet=True)


def fresh_script(core):
    address = core.wallet('getnewaddress', '', 'bech32m')
    return bytes.fromhex(core.wallet('getaddressinfo', address)['scriptPubKey'])


def outpoint(coin):
    return coin['txid'], coin['vout']


def run_case(core, funding, sponsor, payment, change, anchor_value, parent_fee):
    funding_value = sats(funding['amount'])
    sponsor_value = sats(sponsor['amount'])
    parent_outputs = [(funding_value - parent_fee - anchor_value, payment), (anchor_value, P2A)]
    parent_raw = unsigned_v3([outpoint(funding)], parent_outputs)
    parent = core.wallet('signrawtransactionwithwallet', parent_raw)
    require(parent['complete'], 'opening fixture did not sign')
    p = core.call('decoderawtransaction', [parent['hex']])
    observed_outputs = [(sats(o['value']), bytes.fromhex(o['scriptPubKey']['hex'])) for o in p['vout']]
    require(observed_outputs == parent_outputs, 'signed parent outputs changed')
    require(p['vin'][0].get('txinwitness') and p['version'] == 3, 'parent witness or version')

    anchor = (p['txid'], 1)
    returned = sponsor_value + anchor_value - CHILD_FEE
    child_raw = unsigned_v3([anchor, outpoint(sponsor)], [(returned, change)])
    prevout = {'txid': anchor[0], 'vout': anchor[1], 'scriptPubKey': P2A.hex(),
               'amount': format(Decimal(anchor_value) / COIN, '.8f')}
    signed = core.wallet('signrawtransactionwithwallet', child_raw, [prevout])
    # Some wallet versions report the anyone-can-spend anchor as unsolved.
    # The wallet must sign the sponsor. Core checks the complete child at admission.
    for error in signed.get('errors', []):
        require(outpoint(error) == anchor, f'sponsor signing error: {error}')
    c = core.call('decoderawtransaction', [signed['hex']])
    require([outpoint(v) for v in c['vin']] == [anchor, outpoint(sponsor)], 'child prevouts changed')
    require(c['version'] == 3 and not c['vin'][0].get('txinwitness'), 'anchor spend framing')
    require(c['vin'][1].get('txinwitness'), 'missing sponsor signature')
    require(len(c['vout']) == 1 and c['vout'][0]['scriptPubKey']['hex'] == change.hex(), 'sponsor return script')
    change_value = sats(c['vout'][0]['value'])
    require(sponsor_value + anchor_value - change_value == CHILD_FEE, 'child fee mismatch')

    alone, = core.call('testmempoolaccept', [[parent['hex']]])
    submitted = core.call('submitpackage', [[parent['hex'], signed['hex']]])
    pool = set(core.call('getrawmempool'))
    present = [tx['txid'] in pool for tx in (p, c)]
    require(not present[1] or present[0], 'child admitted without its unconfirmed parent')
    package_ok = submitted['package_msg'] == 'success'
    require(package_ok == all(present), 'package status disagrees with mempool membership')
    return {'anchor_sat': anchor_value, 'parent_fee_sat': parent_fee, 'child_fee_sat': CHILD_FEE,
            'sponsor_value_minus_return_sat': sponsor_value - change_value,
            'parent_vb': p['vsize'], 'child_vb': c['vsize'], 'package_vb': p['vsize'] + c['vsize'],
            'parent_alone_allowed': alone['allowed'], 'parent_alone_reason': alone.get('reject-reason'),
            'parent_in_pool': present[0], 'child_in_pool': present[1], 'package_msg': submitted['package_msg'],
            'tx_errors': [r['error'] for r in submitted.get('tx-results', {}).values() if 'error' in r]}


def exercise(core):
    core.call('help', ['submitpackage'])
    core.call('createwallet', ['survey'])
    miner = core.wallet('getnewaddress', '', 'bech32m')
    core.call('generatetoaddress', [112, miner])
    coins = [c for c in core.wallet('listunspent', 101) if c['spendable']]
    require(len(coins) >= 8, 'eight independent mature funding coins required')
    payment, change = fresh_script(core), fresh_script(core)
    network = core.call('getnetworkinfo')
    pool = core.call('getmempoolinfo')
    print(json.dumps({'core': network['subversion'], 'relay_sat_per_kvb': sats(network['relayfee']),
                      'mempool_min_sat_per_kvb': sats(pool['mempoolminfee']),
                      'fixture': 'v3 Taproot parent, P2A output, confirmed Taproot sponsor'}), flush=True)
    rows = []
    for anchor_value in (0, 330):
        for parent_fee in (0, 2000):
            row = run_case(core, coins.pop(), coins.pop(), payment, change, anchor_value, parent_fee)
            rows.append(row)
            print(json.dumps(row, sort_keys=True), flush=True)
    control = next(r for r in rows if r['anchor_sat'] == 330 and r['parent_fee_sat'] == 2000)
    require(control['parent_alone_allowed'] and control['child_in_pool'], 'funded positive control failed')
    require(len({(r['anchor_sat'], r['parent_fee_sat']) for r in rows}) == 4, 'missing fee case')
    print('PASS wallet sponsor signed all four fixtures and Core admitted the funded positive control')


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'bitcoind missing from PATH and BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-wallet-anchor-') as tmp:
        directory = Path(tmp)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        core = Core(directory, port)
        args = [binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-server=1',
                '-listen=0', '-connect=0', '-dnsseed=0', '-listenonion=0', '-printtoconsole=0']
        proc = subprocess.Popen(args)
        try:
            deadline = time.monotonic() + 45
            while True:
                require(proc.poll() is None, f'private bitcoind exited with {proc.returncode}')
                try:
                    core.call('getblockcount')
                    break
                except (OSError, URLError, RuntimeError) as error:
                    if time.monotonic() >= deadline:
                        raise RuntimeError('private regtest RPC failed to start') from error
                    time.sleep(0.1)
            exercise(core)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


if __name__ == '__main__':
    main()
