"""Measure the cost of keeping an offline sweep approval at equal mined sat/vB.

Run with python3 implementation/regtest/shared_sweep_equal_feerate.py.
Requires Bitcoin Core with descriptor wallets and liboqs-python. BITCOIND can
select the daemon. Both nodes use private temporary regtest directories.
"""
import base64
import hashlib
import http.client
import json
import os
from contextlib import ExitStack
from decimal import Decimal
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time

import oqs

ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'benchmarks' / 'sit_bip_0103_equal_feerate.json'
COIN = 100_000_000
RATE = 20
PARENT_FEE = 2_000


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sats(btc):
    value = Decimal(str(btc)) * COIN
    check(value == value.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(value)


def btc(value):
    return format(Decimal(value) / COIN, '.8f')


def daemon():
    explicit = os.environ.get('BITCOIND')
    if explicit:
        return explicit
    found = shutil.which('bitcoind')
    if found:
        return found
    for base in (ROOT, ROOT / 'tools', ROOT.parent, Path('/opt')):
        for candidate in sorted(base.glob('bitcoin*/bin/bitcoind')):
            if os.access(candidate, os.X_OK):
                return str(candidate)
    raise FileNotFoundError('Set BITCOIND to the RunPod Bitcoin Core daemon')


class Node:
    def __init__(self, path, binary, cleanup):
        path.mkdir()
        self.cookie = path / 'regtest' / '.cookie'
        with socket.socket() as port:
            port.bind(('127.0.0.1', 0))
            self.port = port.getsockname()[1]
        args = [binary, '-regtest', f'-datadir={path}', f'-rpcport={self.port}',
                '-server=1', '-listen=0', '-connect=0', '-discover=0',
                '-acceptnonstdtxn=0', '-fallbackfee=0.0001', '-printtoconsole=0']
        self.process = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cleanup.callback(self.close)
        end = time.monotonic() + 40
        while time.monotonic() < end:
            if self.process.poll() is not None:
                raise RuntimeError(f'bitcoind exited with {self.process.returncode}')
            try:
                if self.rpc('getblockchaininfo')['chain'] == 'regtest':
                    return
            except (OSError, RuntimeError, http.client.HTTPException):
                time.sleep(0.1)
        raise TimeoutError('regtest RPC startup')

    def rpc(self, method, *params, wallet=None):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode('ascii')
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=45)
        try:
            conn.request('POST', '/wallet/' + wallet if wallet else '/',
                         json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}),
                         {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read(), parse_float=Decimal)
        finally:
            conn.close()
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    def close(self):
        if self.process.poll() is None:
            try:
                self.rpc('stop')
                self.process.wait(timeout=20)
            except (OSError, RuntimeError, ValueError, http.client.HTTPException, subprocess.TimeoutExpired):
                if self.process.poll() is None:
                    self.process.kill()
                self.process.wait()


def coin(tx, out):
    return {'txid': tx['txid'], 'vout': out['n'], 'scriptPubKey': out['scriptPubKey']['hex'],
            'amount': btc(sats(out['value']))}


def signed(node, wallet, coins, address, fee):
    inputs = [{'txid': c['txid'], 'vout': c['vout'], 'sequence': 0xfffffffd} for c in coins]
    value = sum(sats(c['amount']) for c in coins) - fee
    raw = node.rpc('createrawtransaction', inputs, [{address: btc(value)}], 0, True)
    result = node.rpc('signrawtransactionwithwallet', raw, coins, 'DEFAULT', wallet=wallet)
    check(result['complete'], 'wallet did not sign every input')
    tx = node.rpc('decoderawtransaction', result['hex'])
    check(all(len(i['txinwitness']) == 1 and len(i['txinwitness'][0]) == 128
              for i in tx['vin']), 'expected default-sighash Taproot key spends')
    return result['hex'], tx


def approval_message(tx, coins):
    # Host receipt for this experiment. The txid binds the stripped transaction.
    # Append the authenticated prevout amounts and scripts in mined input order.
    prev = {(c['txid'], c['vout']): c for c in coins}
    data = bytearray(b'Sitoshi/0103/equal-feerate/host-review/v1\x00')
    data.extend(bytes.fromhex(tx['txid'])[::-1])
    for vin in tx['vin']:
        c = prev[vin['txid'], vin['vout']]
        script = bytes.fromhex(c['scriptPubKey'])
        data.extend(sats(c['amount']).to_bytes(8, 'little'))
        data.extend(len(script).to_bytes(4, 'little'))
        data.extend(script)
    return hashlib.sha256(data).digest()


def mine(node, miner, expected, recipient_address):
    tip = node.rpc('generatetoaddress', 1, miner)[0]
    rows = node.rpc('getblock', tip, 2)['tx'][1:]
    check([t['txid'] for t in rows] == expected, 'unexpected mined transaction list')
    stats = node.rpc('getblockstats', tip, ['totalfee', 'total_weight'])
    size = sum(t['vsize'] for t in rows)
    weight = sum(t['weight'] for t in rows)
    check(stats['totalfee'] == RATE * size, 'mined fee missed the common rate')
    check(stats['total_weight'] == weight, 'weight differs from block statistics')
    outputs = rows[-1]['vout']
    check(len(outputs) == 1 and outputs[0]['scriptPubKey']['address'] == recipient_address,
          'final output was not paid to the reviewed recipient wallet')
    return rows, {'block': tip, 'txids': expected, 'fee_sat': stats['totalfee'],
                  'sum_vsize': size, 'weight': weight,
                  'recipient_final_sat': sats(outputs[0]['value'])}


def experiment(a, b):
    for wallet in ('owner', 'receiver'):
        a.rpc('createwallet', wallet)
    def address(wallet):
        return a.rpc('getnewaddress', '', 'bech32m', wallet=wallet)
    miner = address('owner')
    a.rpc('generatetoaddress', 101, miner)
    deposits = [address('owner') for _ in range(8)]
    fund_id = a.rpc('sendmany', '', {d: '0.01000000' for d in deposits}, wallet='owner')
    common = a.rpc('generatetoaddress', 1, miner)[0]
    fund = a.rpc('getrawtransaction', fund_id, True, common)
    outputs = {o['scriptPubKey'].get('address'): o for o in fund['vout']}
    coins = [coin(fund, outputs[d]) for d in deposits]
    initial = sum(sats(c['amount']) for c in coins)
    for height in range(1, a.rpc('getblockcount') + 1):
        block = a.rpc('getblock', a.rpc('getblockhash', height), 0)
        check(b.rpc('submitblock', block) is None, 'common block import failed')
    check(b.rpc('getbestblockhash') == common, 'branch tips differ before trial')

    receive, change = address('receiver'), address('receiver')
    raw, parent = signed(a, 'owner', coins, receive, PARENT_FEE)
    replacement_fee = RATE * parent['vsize']
    replacement_raw, replacement = signed(a, 'owner', coins, receive, replacement_fee)
    check(replacement['vsize'] == parent['vsize'], 'replacement changed serialized size')
    for node in (a, b):
        check(node.rpc('sendrawtransaction', raw) == parent['txid'], 'parent submission failed')
    child_coins = [coin(parent, parent['vout'][0])]
    _, probe = signed(a, 'receiver', child_coins, change, 2_000)
    child_fee = RATE * (parent['vsize'] + probe['vsize']) - PARENT_FEE
    child_raw, child = signed(a, 'receiver', child_coins, change, child_fee)
    check(child['vsize'] == probe['vsize'], 'final child changed size after fee selection')

    with oqs.Signature('ML-DSA-44') as signer:
        key = signer.generate_keypair()
        approval = signer.sign(approval_message(parent, coins))
        check(signer.verify(approval_message(parent, coins), approval, key), 'approval setup failed')
        check(a.rpc('sendrawtransaction', replacement_raw) == replacement['txid'], 'RBF failed')
        check(b.rpc('sendrawtransaction', child_raw) == child['txid'], 'CPFP failed')
        check(a.rpc('getrawmempool') == [replacement['txid']], 'original survived RBF')
        entry = b.rpc('getmempoolentry', child['txid'])
        check(entry['ancestorcount'] == 2 and entry['ancestorsize'] == parent['vsize'] + child['vsize'],
              'unexpected CPFP ancestry')
        check(sats(entry['fees']['ancestor']) == PARENT_FEE + child_fee, 'ancestor fee mismatch')
        r_rows, rbf = mine(a, miner, [replacement['txid']], receive)
        c_rows, cpfp = mine(b, miner, [parent['txid'], child['txid']], change)
        for record, sweep in ((rbf, r_rows[0]), (cpfp, c_rows[0])):
            record['original_approval_valid'] = bool(signer.verify(approval_message(sweep, coins), approval, key))
            record['changed_owner_signatures'] = sum(old['txinwitness'] != new['txinwitness']
                for old, new in zip(parent['vin'], sweep['vin'], strict=True))
            check(initial - record['recipient_final_sat'] == record['fee_sat'], 'recipient value mismatch')
    check(not rbf['original_approval_valid'] and cpfp['original_approval_valid'], 'approval continuity mismatch')
    check(rbf['changed_owner_signatures'] == len(coins) and cpfp['changed_owner_signatures'] == 0,
          'signature continuity mismatch')
    extra = cpfp['fee_sat'] - rbf['fee_sat']
    check(extra == RATE * child['vsize'] == rbf['recipient_final_sat'] - cpfp['recipient_final_sat'],
          'extra mined fee and recipient balance do not reconcile')
    cpfp.update(parent_fee_sat=PARENT_FEE, child_fee_sat=child_fee, child_vsize=child['vsize'])
    return {'schema': 'sitoshi/0103-equal-feerate/1', 'common_tip': common,
            'core': a.rpc('getnetworkinfo')['subversion'], 'liboqs': oqs.oqs_version(),
            'target_sat_per_vbyte': RATE, 'inputs': len(coins), 'input_total_sat': initial,
            'original_txid': parent['txid'], 'approval_bytes': len(approval), 'rbf': rbf, 'cpfp': cpfp,
            'additional_fee_to_preserve_parent_sat': extra,
            'scope': 'Isolated Core regtest, Taproot key spends, host ML-DSA receipt, one recipient wallet.',
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


def main():
    binary = daemon()
    with tempfile.TemporaryDirectory() as tmp, ExitStack() as cleanup:
        a = Node(Path(tmp) / 'replacement', binary, cleanup)
        b = Node(Path(tmp) / 'package', binary, cleanup)
        report = experiment(a, b)
    payload = json.dumps(report, indent=2, sort_keys=True) + '\n'
    with tempfile.NamedTemporaryFile('w', dir=RECEIPT.parent, delete=False, encoding='utf-8') as out:
        out.write(payload)
    os.replace(out.name, RECEIPT)
    print(payload, end='')


if __name__ == '__main__':
    main()
