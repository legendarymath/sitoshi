"""Measure P2MR deposit discovery and historical fee retrieval on a manually pruned Core node."""

import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'p2mr_hourglass_pruned_fee_history.json'
SATOSHIS = Decimal(100_000_000)
FIXTURE_FEE = 300
COMPARISON_RATE = 3


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def sats(btc):
    exact = Decimal(btc) * SATOSHIS
    require(exact == exact.to_integral_value(), f'Fractional satoshi value {exact}')
    return int(exact)


class Core:
    def __init__(self, directory, port):
        options = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        self.cli = [shutil.which('bitcoin-cli') or 'bitcoin-cli', *options]
        self.binary = shutil.which('bitcoind') or 'bitcoind'
        self.args = [self.binary, *options, '-server=1', '-listen=0', '-connect=0',
                     '-discover=0', '-dnsseed=0', '-txindex=0', '-prune=1',
                     '-fastprune=1', '-acceptnonstdtxn=1', '-printtoconsole=0']

    def call(self, method, *args, wallet=None):
        options = [] if wallet is None else [f'-rpcwallet={wallet}']
        encoded = [a if isinstance(a, str) else json.dumps(a) for a in args]
        return subprocess.run(self.cli + options + [method, *encoded], text=True,
                              capture_output=True, check=True, timeout=180).stdout.strip()

    def obj(self, method, *args, wallet=None):
        return json.loads(self.call(method, *args, wallet=wallet), parse_float=Decimal)

    def block_available(self, block_hash):
        try:
            self.call('getblock', block_hash, 0)
            return True
        except subprocess.CalledProcessError as error:
            if 'pruned data' not in error.stderr.lower():
                raise
            return False

    def generate(self, count, address):
        while count:
            batch = min(200, count)
            self.call('generatetoaddress', batch, address)
            count -= batch


def p2mr_script():
    # A one-leaf tree committing to OP_0. This fixture exercises funding and discovery.
    tag = hashlib.sha256(b'TapLeaf').digest()
    leaf_hash = hashlib.sha256(tag + tag + bytes.fromhex('c00100')).digest()
    return b'\x52\x20' + leaf_hash


def unsigned_payment(parent_txid, index, amount, script):
    txin = (bytes.fromhex(parent_txid)[::-1] + struct.pack('<I', index)
            + b'\x00' + bytes.fromhex('ffffffff'))
    txout = struct.pack('<Q', amount) + bytes([len(script)]) + script
    return (struct.pack('<I', 2) + b'\x01' + txin + b'\x01' + txout + bytes(4)).hex()


def observe(node, stage, fixture):
    script = fixture['output_script_hex']
    scan = node.obj('scantxoutset', 'start', [f'raw({script})'])
    require(scan['success'], f'UTXO scan failed during {stage}')
    require(scan['bestblock'] == node.call('getbestblockhash'), 'Scan used another tip')
    require(len(scan['unspents']) == 1, f'Expected one matching output during {stage}')
    coin = scan['unspents'][0]
    require((coin['txid'], coin['vout'], coin['scriptPubKey'], coin['height'], sats(coin['amount'])) ==
            (fixture['txid'], 0, script, fixture['deposit_height'], fixture['deposit_sat']),
            f'Wrong deposit returned during {stage}')
    block_hash = fixture['deposit_block']
    header = node.obj('getblockheader', block_hash)
    require(header['confirmations'] > 0 and header['height'] == fixture['deposit_height'],
            'Deposit block left the active chain')
    parent_available = node.block_available(fixture['parent_block'])
    funding_available = node.block_available(block_hash)
    fee = None
    prevout = None
    if funding_available:
        block = node.obj('getblock', block_hash, 3)
        payment, = [tx for tx in block['tx'] if tx['txid'] == fixture['txid']]
        txin, = payment['vin']
        require((txin['txid'], txin['vout']) == (fixture['parent_txid'], fixture['parent_vout']),
                'Verbose block identified another spent coin')
        undo = txin['prevout']
        prevout = {'height': undo['height'], 'amount_sat': sats(undo['value']),
                   'script_hex': undo['scriptPubKey']['hex']}
        require(prevout == fixture['expected_prevout'], 'Undo disagrees with saved parent output')
        fee = prevout['amount_sat'] - sum(sats(out['value']) for out in payment['vout'])
        require(fee == sats(payment['fee']) == fixture['fee_sat'], 'Fee cross-check failed')
        require(payment['vsize'] == fixture['vbytes'], 'Signed transaction size changed')
    return {'stage': stage, 'tip_height': scan['height'], 'lowest_retained_height':
            node.obj('getblockchaininfo')['pruneheight'], 'spent_parent_block_readable': parent_available,
            'deposit_block_readable': funding_available, 'deposit_header_active': True,
            'utxo_matches': len(scan['unspents']), 'utxo_amount_sat': sats(coin['amount']),
            'block_rpc_prevout': prevout, 'block_rpc_fee_sat': fee,
            'fee_at_or_below_threshold': None if fee is None else
            fee <= COMPARISON_RATE * fixture['vbytes']}


def exercise(node):
    wallet = 'pruning_fixture'
    node.call('createwallet', wallet)
    source = node.call('getnewaddress', '', 'bech32', wallet=wallet)
    source_script = node.obj('getaddressinfo', source, wallet=wallet)['scriptPubKey']
    parent_block, = node.obj('generatetoaddress', 1, source)
    parent = node.obj('getblock', parent_block, 2)['tx'][0]
    output, = [v for v in parent['vout'] if v['scriptPubKey']['hex'] == source_script]
    amount = sats(output['value'])
    # Keep subsequent coinbases out of the source wallet and out of the scan target.
    filler_desc = node.obj('getdescriptorinfo', 'raw(0014' + 'ab' * 20 + ')')['descriptor']
    filler, = node.obj('deriveaddresses', filler_desc)
    node.generate(100, filler)
    script = p2mr_script()
    payment = unsigned_payment(parent['txid'], output['n'], amount - FIXTURE_FEE, script)
    signed = node.obj('signrawtransactionwithwallet', payment, wallet=wallet)
    require(signed['complete'], 'Wallet did not sign the coinbase spend')
    decoded = node.obj('decoderawtransaction', signed['hex'])
    require(len(decoded['vin']) == len(decoded['vout']) == 1, 'Unexpected transaction shape')
    require(decoded['vout'][0]['scriptPubKey']['hex'] == script.hex(), 'P2MR script mismatch')
    fee = amount - sats(decoded['vout'][0]['value'])
    require(0 < fee == FIXTURE_FEE and fee <= COMPARISON_RATE * decoded['vsize'],
            'Fixture does not meet the R13 fee comparison')
    node.call('unloadwallet', wallet)
    node.generate(1500, filler)
    txid = node.call('sendrawtransaction', signed['hex'])
    require(txid == decoded['txid'], 'Broadcast returned a different txid')
    deposit_block, = node.obj('generatetoaddress', 1, filler)
    fixture = {'txid': txid, 'output_script_hex': script.hex(), 'deposit_block': deposit_block,
               'deposit_height': int(node.call('getblockcount')), 'parent_block': parent_block,
               'parent_txid': parent['txid'], 'parent_vout': output['n'],
               'expected_prevout': {'amount_sat': amount, 'height': 1, 'script_hex': source_script},
               'deposit_sat': amount - fee, 'fee_sat': fee, 'vbytes': decoded['vsize']}
    rows = [observe(node, 'both_blocks_retained', fixture)]
    node.call('pruneblockchain', fixture['deposit_height'] - 300)
    rows.append(observe(node, 'spent_parent_block_pruned', fixture))
    for _ in range(5):
        node.generate(800, filler)
        node.call('pruneblockchain', int(node.call('getblockcount')) - 300)
        if not node.block_available(deposit_block):
            break
    rows.append(observe(node, 'deposit_block_pruned', fixture))
    states = [(r['spent_parent_block_readable'], r['deposit_block_readable']) for r in rows]
    require(states == [(True, True), (False, True), (False, False)], f'Pruning stages differed: {states}')
    require([r['block_rpc_fee_sat'] for r in rows] == [fee, fee, None], 'Unexpected fee evidence')
    info = node.obj('getnetworkinfo')
    return {'schema_version': 1, 'core_version': info['subversion'], 'chain': 'regtest',
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'proposals': ['bip-360-p2qrh', 'sit-bip-0401-exposed-key-rate-limit'],
            'options': ['manual pruning', 'fastprune', 'txindex disabled', 'nonstandard relay enabled'],
            'comparison_sat_per_vbyte': COMPARISON_RATE, 'fixture': fixture, 'observations': rows,
            'scope': 'One unspent witness-v2 deposit on stock Core. Historical fee availability refers '
                     'to getblock verbosity 3 on this node. No wallet was loaded during observation. '
                     'Relay history, P2MR spend authorization and miner readiness were outside the test.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-pruning-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Core(directory, port)
        with subprocess.Popen(node.args, stdout=subprocess.DEVNULL) as daemon:
            try:
                subprocess.run(node.cli + ['-rpcwait', '-rpcwaittimeout=45', 'getblockchaininfo'],
                               check=True, stdout=subprocess.DEVNULL, timeout=55)
                data = exercise(node)
            finally:
                if daemon.poll() is None:
                    try:
                        node.call('stop')
                        daemon.wait(timeout=30)
                    except (subprocess.SubprocessError, OSError):
                        daemon.kill()
                        daemon.wait()
        require(daemon.returncode == 0, 'Core did not shut down cleanly')
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False) as out:
        temporary = Path(out.name)
        try:
            json.dump(data, out, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    for row in data['observations']:
        print(json.dumps(row, sort_keys=True))
    print('PASS benchmarks/p2mr_hourglass_pruned_fee_history.json')


if __name__ == '__main__':
    main()
