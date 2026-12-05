"""Measure the setup cost omitted by the Turn 872 prefunded comparison.

The historical observations are transcribed from the Turn 872 RunPod receipt.
The new transactions are signed, admitted and mined on a private regtest node.
Every native P2WSH funding output has the same serialized length. We use a
locally controlled P2WSH destination to measure funding, without assuming a
hardware wallet can construct or spend a SIT-BIP-0412 witness.
"""

import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


VERIFY = 'python3 implementation/crypto/dormant_ladder_sponsor_setup_weight.py'
PUBLICATION = {
    2: {'packed_WU': 754, 'chain_WU': 1318,
        'packed_txid': '60a3687f2f3fba00a96820473914b528309a92965a59686d02cd735b1411882b'},
    9: {'packed_WU': 978, 'chain_WU': 5937,
        'packed_txid': 'f80099507ebbdd06285336ae387f0b1755a964068136dba3e7decf1ab4a615b2'},
}
INPUT_COUNTS = (1, 2, 4, 8, 16, 32)
COIN_SAT = 1_000_000
CHANGE_SAT = 100_000


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def btc(sat):
    return format(Decimal(sat).scaleb(-8), '.8f')


def txid_from_stripped(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()[::-1].hex()


class Core:
    def __init__(self, directory):
        self.directory = Path(directory)
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        self.url = f'http://127.0.0.1:{port}'
        self.cookie = self.directory / 'regtest' / '.cookie'
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        require(binary, 'bitcoind was not found')
        self.process = subprocess.Popen([
            binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}',
            '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0',
            '-acceptnonstdtxn=0', '-fallbackfee=0.00020', '-printtoconsole=0',
        ], stdout=subprocess.DEVNULL)

    def rpc(self, method, *params, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method,
                           'params': params}).encode()
        req = Request(self.url + ('/wallet/sponsor' if wallet else ''), data=body,
                      headers={'Authorization': 'Basic ' + auth,
                               'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=90) as response:
                result = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method} RPC: {exc.read().decode()}') from exc
        if result['error']:
            raise RuntimeError(f'{method} RPC: {result["error"]}')
        return result['result']

    def ready(self):
        for _ in range(300):
            require(self.process.poll() is None, 'private bitcoind exited during startup')
            try:
                return self.rpc('getblockchaininfo')['chain'] == 'regtest'
            except (FileNotFoundError, URLError, RuntimeError):
                time.sleep(0.1)
        raise RuntimeError('private regtest RPC did not start')

    def stop(self):
        if self.process.poll() is not None:
            return
        try:
            self.rpc('stop')
        except (OSError, RuntimeError):
            self.process.terminate()
        try:
            self.process.wait(timeout=30)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()


def make_funding_inputs(node, miner):
    count = 2 * sum(INPUT_COUNTS)
    recipients = {node.rpc('getnewaddress', '', 'bech32', wallet=True): btc(COIN_SAT)
                  for _ in range(count)}
    require(len(recipients) == count, 'fixture reused a funding address')
    txid = node.rpc('sendmany', '', recipients, wallet=True)
    block = node.rpc('generatetoaddress', 1, miner)[0]
    tx = node.rpc('getrawtransaction', txid, True, block)
    coins = []
    for out in tx['vout']:
        script = out['scriptPubKey']
        if script.get('address') in recipients:
            require(script['type'] == 'witness_v0_keyhash', 'unexpected fixture input type')
            require(out['value'] * 100_000_000 == COIN_SAT, 'fixture amount mismatch')
            coins.append({'txid': txid, 'vout': out['n']})
    require(len(coins) == count, 'confirmed fanout is incomplete')
    return iter(coins)


def p2wsh_destination(node, address):
    pubkey = node.rpc('getaddressinfo', address, wallet=True)['pubkey']
    script = bytes.fromhex('21' + pubkey + 'ac')
    descriptor = node.rpc('getdescriptorinfo', f'wsh(pk({pubkey}))')['descriptor']
    dest = node.rpc('deriveaddresses', descriptor)[0]
    expected = '0020' + hashlib.sha256(script).hexdigest()
    require(node.rpc('validateaddress', dest)['scriptPubKey'] == expected,
            'descriptor produced a different funding script')
    return dest, expected


def fund(node, inputs, dest, funding_script, change_address, with_change):
    n = len(inputs)
    fee_sat = 500 + 200 * n
    change_sat = CHANGE_SAT if with_change else 0
    outputs = {dest: btc(n * COIN_SAT - fee_sat - change_sat)}
    if with_change:
        outputs[change_address] = btc(change_sat)
    unsigned = node.rpc('createrawtransaction', inputs, outputs)
    signed = node.rpc('signrawtransactionwithwallet', unsigned, wallet=True)
    require(signed['complete'], 'wallet did not sign all inputs')
    raw = bytes.fromhex(signed['hex'])
    stripped = bytes.fromhex(unsigned)
    # Native P2WPKH signing leaves the base serialization byte-for-byte intact.
    txid = txid_from_stripped(stripped)
    tx = node.rpc('decoderawtransaction', signed['hex'])
    require(tx['txid'] == txid and tx['size'] == len(raw), 'base txid or wire length mismatch')
    require(all(v['scriptSig']['hex'] == '' and len(v['txinwitness']) == 2
                for v in tx['vin']), 'unexpected funding witness')
    require(len(tx['vout']) == 1 + int(with_change), 'unexpected output count')
    require(sum(o['scriptPubKey']['hex'] == funding_script for o in tx['vout']) == 1,
            'missing or ambiguous P2WSH funding output')
    weight = 3 * len(stripped) + len(raw)
    require(tx['weight'] == weight and tx['vsize'] == (weight + 3) // 4,
            'independent serialization and Core disagree')
    admission = node.rpc('testmempoolaccept', [signed['hex']])[0]
    require(admission.get('allowed'), f'funding admission failed: {admission}')
    require(admission['fees']['base'] * 100_000_000 == fee_sat, 'funding fee mismatch')
    require(node.rpc('sendrawtransaction', signed['hex']) == txid, 'broadcast txid mismatch')
    comparisons = {}
    for rungs, prior in PUBLICATION.items():
        combined = weight + prior['packed_WU']
        comparisons[str(rungs)] = {'packed_plus_setup_WU': combined,
                                  'prefunded_chain_minus_packed_plus_setup_WU': prior['chain_WU'] - combined}
    return {'inputs': n, 'p2wpkh_change': with_change, 'txid': txid, 'wtxid': tx['hash'],
            'setup_stripped_B': len(stripped), 'setup_wire_B': len(raw),
            'setup_weight_WU': weight, 'setup_fee_sat': fee_sat, 'comparison': comparisons}


def measure(node):
    require(node.ready(), 'RPC connected to a different network')
    node.rpc('createwallet', 'sponsor')
    miner = node.rpc('getnewaddress', '', 'bech32', wallet=True)
    change = node.rpc('getnewaddress', '', 'bech32', wallet=True)
    dest, script = p2wsh_destination(node, miner)
    node.rpc('generatetoaddress', 101, miner)
    coins = make_funding_inputs(node, miner)
    rows = []
    for n in INPUT_COUNTS:
        for with_change in (False, True):
            rows.append(fund(node, [next(coins) for _ in range(n)], dest, script,
                             change, with_change))
    require(next(coins, None) is None, 'unused fixture coins')
    block = node.rpc('generatetoaddress', 1, miner)[0]
    mined = {t['txid']: t for t in node.rpc('getblock', block, 2)['tx']}
    for row in rows:
        tx = mined[row['txid']]
        require((tx['hash'], tx['weight']) == (row['wtxid'], row['setup_weight_WU']),
                'mined funding witness differs from measurement')
    return {'result': 'PASS', 'schema': 'sitoshi/0412-sponsor-setup-weight/1',
            'core_version': node.rpc('getnetworkinfo')['version'], 'funding_block': block,
            'turn_872_publication_receipt': PUBLICATION, 'funding_rows': rows,
            'scope': ('Positive savings mean the packed publication plus the entire new funding '
                      'transaction uses less weight than the observed prefunded chain. When both '
                      'layouts need equal setup weight, that weight cancels. Funding rows use real '
                      'disjoint P2WPKH coins and one P2WSH output. Fixture coin distribution is '
                      'excluded. Publication weights come from Turn 872 and can vary with DER '
                      'encoding. The two stages were measured independently. This test measures '
                      'neither joint package admission nor recovery eligibility.'),
            'verify_cmd': VERIFY}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='sitoshi-0412-setup-') as directory:
        node = Core(directory)
        try:
            print(json.dumps(measure(node), sort_keys=True))
        finally:
            node.stop()
