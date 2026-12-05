"""Measure honest reserve-challenge relay and fee funding on isolated Bitcoin Core 28.

The escrow and sponsor are independent P2TR wallet coins. The construction fixes
output shape in the fixture. Stock Core enforces the signatures and BIP68. It
does not implement SIT-BIP-0412 priority, challenge authorization or covenants.
"""

import base64
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import ProxyHandler, Request, build_opener


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'reserve_challenge_maturity_and_sponsor.json'
COIN = 100_000_000
ESCROW = 100_000
TARGET_FEE = 2_000
LARGE_SPONSOR = 10_000
PARENT_FEE = 2_000
CAP_WU = 3_700
SEQUENCE_RBF = 0xfffffffd


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def btc(sats):
    return format(Decimal(sats) / COIN, '.8f')


def sats(amount):
    value = Decimal(str(amount)) * COIN
    check(value == value.to_integral_value(), 'fractional satoshi in RPC result')
    return int(value)


class Node:
    def __init__(self, directory):
        self.directory = Path(directory)
        self.cookie = self.directory / 'regtest' / '.cookie'
        self.http = build_opener(ProxyHandler({}))
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        check(binary, 'bitcoind missing from PATH and BITCOIND')
        self.process = subprocess.Popen([
            binary, '-regtest', '-server=1', '-listen=0', '-connect=0',
            '-dnsseed=0', '-discover=0', '-printtoconsole=0', '-rpcbind=127.0.0.1',
            '-rpcallowip=127.0.0.1', f'-rpcport={self.port}',
            f'-datadir={self.directory}', '-fallbackfee=0.00010000',
        ], stdout=subprocess.DEVNULL)

    def rpc(self, method, *params, wallet=None):
        path = '' if wallet is None else '/wallet/' + wallet
        url = f'http://127.0.0.1:{self.port}{path}'
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        body = json.dumps({'jsonrpc': '1.0', 'id': 'reserve', 'method': method,
                           'params': list(params)}).encode()
        request = Request(url, data=body, headers={'Authorization': 'Basic ' + auth,
                                                  'Content-Type': 'application/json'})
        try:
            response = self.http.open(request, timeout=60)
        except HTTPError as error:
            response = error
        with response:
            packet = json.load(response, parse_float=Decimal)
        if packet.get('error') is not None:
            raise RuntimeError(f'{method}: {packet["error"]}')
        return packet['result']

    def ready(self):
        deadline = time.monotonic() + 60
        while time.monotonic() < deadline:
            check(self.process.poll() is None, 'private bitcoind exited during startup')
            try:
                info = self.rpc('getblockchaininfo')
            except (OSError, RuntimeError):
                time.sleep(0.15)
                continue
            check(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected fresh regtest')
            return
        raise RuntimeError('private bitcoind did not become ready')

    def close(self):
        if self.process.poll() is not None:
            return
        try:
            self.rpc('stop')
            self.process.wait(timeout=30)
        except (OSError, RuntimeError, subprocess.TimeoutExpired):
            self.process.terminate()
            self.process.wait(timeout=30)

    def address(self, wallet):
        return self.rpc('getnewaddress', '', 'bech32m', wallet=wallet)

    def output(self, tx, address):
        outputs = [out for out in tx['vout'] if out['scriptPubKey'].get('address') == address]
        check(len(outputs) == 1, 'expected one matching funding output')
        out = outputs[0]
        check(out['scriptPubKey']['type'] == 'witness_v1_taproot', 'expected P2TR coin')
        return {'txid': tx['txid'], 'vout': out['n']}, sats(out['value'])

    def signed_v3(self, inputs, outputs, wallets):
        unsigned = self.rpc('createrawtransaction', inputs, outputs)
        raw = (3).to_bytes(4, 'little').hex() + unsigned[8:]
        for idx, wallet in enumerate(wallets):
            signed = self.rpc('signrawtransactionwithwallet', raw, wallet=wallet)
            check(signed['complete'] == (idx == len(wallets) - 1),
                  'unexpected wallet signing authority')
            raw = signed['hex']
        decoded = self.rpc('decoderawtransaction', raw)
        check(decoded['version'] == 3, 'lost v3 during signing')
        check(all(len(vin['txinwitness']) == 1 and len(vin['txinwitness'][0]) == 128
                  for vin in decoded['vin']), 'expected default 64-byte key-path signatures')
        return raw, decoded


def trial(node, mining, fanout, case):
    name, change, delay, sponsor_value, parent_address, sponsor_address = case
    parent_input, parent_value = node.output(fanout, parent_address)
    sponsor_input, sponsor_coin = node.output(fanout, sponsor_address)
    check((parent_value, sponsor_coin) == (ESCROW + PARENT_FEE, sponsor_value), 'funding mismatch')
    escrow_address = node.address('owner')
    parent_raw, parent = node.signed_v3([dict(parent_input, sequence=SEQUENCE_RBF)],
                                        {escrow_address: btc(ESCROW)}, ['owner'])
    check(node.rpc('sendrawtransaction', parent_raw) == parent['txid'], 'parent txid mismatch')
    escrow_input, escrow_coin = node.output(parent, escrow_address)
    escrow_seq = 1 if delay else SEQUENCE_RBF
    recipient = node.address('owner')
    outputs = {recipient: btc(ESCROW)}
    change_address = None
    if change:
        change_address = node.address('sponsor')
        outputs[change_address] = btc(sponsor_value - TARGET_FEE)
    raw, tx = node.signed_v3([dict(escrow_input, sequence=escrow_seq),
                              dict(sponsor_input, sequence=SEQUENCE_RBF)],
                             outputs, ['owner', 'sponsor'])
    check(len(tx['vin']) == 2 and tx['vin'][0]['sequence'] == escrow_seq, 'escrow sequence')
    check(len(tx['vout']) == 1 + int(change) and node.output(tx, recipient)[1] == ESCROW,
          'escrow principal or output count changed')
    returned = node.output(tx, change_address)[1] if change else 0
    fee = escrow_coin + sponsor_coin - sum(sats(out['value']) for out in tx['vout'])
    check(fee == sponsor_value - returned, 'fee did not reconcile')
    check(tx['vsize'] == (tx['weight'] + 3) // 4, 'Core size mismatch')
    if delay and not change:
        check(tx['weight'] <= CAP_WU, 'one-output fixture exceeds CH-W2 cap')

    def probe():
        result, = node.rpc('testmempoolaccept', [raw])
        check(result['txid'] == tx['txid'] and result['wtxid'] == tx['hash'], 'probe identity')
        if result['allowed']:
            check(result['vsize'] == tx['vsize'] and sats(result['fees']['base']) == fee,
                  'relay fee or size mismatch')
        return {'allowed': result['allowed'], 'reason': result.get('reject-reason')}

    check(node.rpc('getrawmempool') == [parent['txid']], 'unexpected mempool before first probe')
    before = probe()
    check(before['allowed'] == (not delay), f'{name}: unexpected unconfirmed result {before}')
    if delay:
        check(before['reason'] == 'non-BIP68-final', f'{name}: unexpected rejection {before}')
    parent_block, = node.rpc('generatetoaddress', 1, mining)
    block = node.rpc('getblock', parent_block, 1)
    check(parent['txid'] in block['tx'] and tx['txid'] not in block['tx'], 'parent block contents')
    confirmed_coin = node.rpc('gettxout', parent['txid'], escrow_input['vout'])
    check(confirmed_coin['confirmations'] == 1, 'expected exactly one confirmation')
    after = probe()
    check(after['allowed'], f'{name}: confirmed parent admission {after}')
    check(node.rpc('sendrawtransaction', raw) == tx['txid'], 'challenge txid mismatch')
    entry = node.rpc('getmempoolentry', tx['txid'])
    check(sats(entry['fees']['base']) == fee and entry['weight'] == tx['weight'], 'mempool mismatch')
    child_block, = node.rpc('generatetoaddress', 1, mining)
    mined = node.rpc('getrawtransaction', tx['txid'], True, child_block)
    check(mined['hex'] == raw and mined['hash'] == tx['hash'], 'mined witness changed')
    check(node.rpc('getblockheader', child_block)['previousblockhash'] == parent_block,
          'challenge did not confirm in the next block')
    return {'case': name, 'escrow_sequence': escrow_seq, 'outputs': len(outputs),
            'sponsor_sat': sponsor_value, 'escrow_sat': escrow_coin, 'recipient_sat': ESCROW,
            'change_sat': returned, 'fee_sat': fee, 'weight_wu': tx['weight'], 'vsize': tx['vsize'],
            'zero_conf': before, 'one_conf': after, 'parent_txid': parent['txid'],
            'challenge_txid': tx['txid'], 'challenge_wtxid': tx['hash'],
            'parent_block': parent_block, 'challenge_block': child_block}


def run(node):
    node.ready()
    version = node.rpc('getnetworkinfo')
    check(280000 <= version['version'] < 290000, f'expected Core 28, got {version["subversion"]}')
    policy = node.rpc('getmempoolinfo')
    for wallet in ('owner', 'sponsor'):
        node.rpc('createwallet', wallet)
    mining = node.address('owner')
    node.rpc('generatetoaddress', 101, mining)
    cases = []
    funding = {}
    for name, change, delay, amount in [
        ('change_no_lock', True, False, LARGE_SPONSOR),
        ('change_one_block', True, True, LARGE_SPONSOR),
        ('one_output_no_lock', False, False, LARGE_SPONSOR),
        ('one_output_one_block', False, True, LARGE_SPONSOR),
        ('one_output_exact_fee', False, True, TARGET_FEE),
    ]:
        parent_address, sponsor_address = node.address('owner'), node.address('sponsor')
        cases.append((name, change, delay, amount, parent_address, sponsor_address))
        funding[parent_address] = btc(ESCROW + PARENT_FEE)
        funding[sponsor_address] = btc(amount)
    funding_txid = node.rpc('sendmany', '', funding, wallet='owner')
    funding_block, = node.rpc('generatetoaddress', 1, mining)
    fanout = node.rpc('getrawtransaction', funding_txid, True, funding_block)
    rows = [trial(node, mining, fanout, case) for case in cases]
    index = {row['case']: row for row in rows}
    for a, b in [('change_no_lock', 'change_one_block'),
                 ('one_output_no_lock', 'one_output_one_block'),
                 ('one_output_one_block', 'one_output_exact_fee')]:
        check(index[a]['weight_wu'] == index[b]['weight_wu'], 'matched P2TR shapes differ')
    change_case = index['change_one_block']
    single = index['one_output_one_block']
    exact = index['one_output_exact_fee']
    check(single['fee_sat'] - change_case['fee_sat'] == change_case['change_sat'],
          'missing change must reconcile to additional fee')
    check(exact['fee_sat'] == change_case['fee_sat'] == TARGET_FEE, 'exact-fee control')
    return {'status': 'PASS', 'core': version['subversion'], 'chain': 'regtest',
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'minrelay_sat_kvb': sats(policy['minrelaytxfee']), 'target_fee_sat': TARGET_FEE,
            'observed_change_output_weight_wu': change_case['weight_wu'] - single['weight_wu'],
            'observed_extra_fee_without_change_sat': single['fee_sat'] - change_case['fee_sat'],
            'rows': rows, 'scope': 'Two independent Taproot wallets on stock Core 28. Tests honest v3 payment admission, BIP68 and fee funding. Weight is for these signed key-path fixtures. Escrow covenant, priority evidence, contested replacement fees and the Turn 989 challenge witness are outside this experiment.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-challenge-maturity-') as directory:
        node = Node(directory)
        try:
            result = run(node)
        finally:
            node.close()
    payload = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as output:
        tmp = Path(output.name)
        try:
            output.write(payload)
            output.flush()
            os.fsync(output.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': result['status'], 'core': result['core'],
                      'dataset': DATASET.relative_to(ROOT).as_posix(),
                      'sha256': hashlib.sha256(payload).hexdigest(),
                      'cases': [{k: row[k] for k in ('case', 'zero_conf', 'one_conf',
                                                     'fee_sat', 'weight_wu', 'vsize')}
                                for row in result['rows']]}))


if __name__ == '__main__':
    main()
