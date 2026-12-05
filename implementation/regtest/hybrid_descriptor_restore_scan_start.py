"""Measure outgoing-payment discovery and witness identity after descriptor restore.

Run from the repository root. The detached signature approves the first signed
transaction's wtxid under a fixture-specific domain. Core validates the native
Taproot payments. No PQ consensus changes or private-key imports are required.
"""
import base64
import hashlib
import http.client
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
import time
from urllib.parse import quote

import oqs


VERIFY = 'python3 implementation/regtest/hybrid_descriptor_restore_scan_start.py'
DATASET = 'benchmarks/hybrid_descriptor_restore_scan_start.json'


def check(condition, message):
    if not condition:
        raise AssertionError(message)


class RpcError(RuntimeError):
    def __init__(self, method, error):
        super().__init__(f'{method}: {error}')
        self.code = error['code']


class Node:
    def __init__(self, directory):
        self.directory = Path(directory)
        with socket.socket() as listener:
            listener.bind(('127.0.0.1', 0))
            self.port = listener.getsockname()[1]
        binary = shutil.which('bitcoind')
        if not binary:
            raise RuntimeError('bitcoind missing from PATH')
        self.process = subprocess.Popen([
            binary, '-regtest', f'-datadir={directory}', '-server=1', '-listen=0',
            '-connect=0', '-dnsseed=0', '-listenonion=0', '-txindex=0',
            '-blockfilterindex=0', '-fallbackfee=0.0002', '-printtoconsole=0',
            '-rpcbind=127.0.0.1', f'-rpcport={self.port}',
        ], stdout=subprocess.DEVNULL)

    def rpc(self, method, *params, wallet=None):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        headers = {'Content-Type': 'application/json', 'Authorization': 'Basic ' + base64.b64encode(cookie).decode()}
        path = '/' if wallet is None else '/wallet/' + quote(wallet, safe='')
        connection = http.client.HTTPConnection('127.0.0.1', self.port, timeout=45)
        try:
            connection.request('POST', path, json.dumps({'id': 1, 'method': method, 'params': params}), headers)
            reply = json.loads(connection.getresponse().read())
        finally:
            connection.close()
        if reply.get('error'):
            raise RpcError(method, reply['error'])
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            if self.process.poll() is not None:
                raise RuntimeError(f'bitcoind exited during startup: {self.process.returncode}')
            try:
                return self.rpc('getblockchaininfo')
            except RpcError as error:
                if error.code != -28:
                    raise
            except OSError:
                pass
            time.sleep(0.1)
        raise TimeoutError('bitcoind did not answer')

    def close(self):
        if self.process.poll() is None:
            try:
                self.rpc('stop')
                self.process.wait(timeout=15)
            finally:
                if self.process.poll() is None:
                    self.process.kill()
                    self.process.wait()


def wallet_tx(node, wallet, txid):
    try:
        return node.rpc('gettransaction', txid, True, wallet=wallet)
    except RpcError as error:
        if error.code != -5:
            raise
        return None


def restore(node, name, addresses, timestamp):
    node.rpc('createwallet', name, True, True, '', False, True)
    check(not node.rpc('getwalletinfo', wallet=name)['private_keys_enabled'], 'restore wallet has private keys')
    requests = []
    for address in addresses:
        desc = node.rpc('getdescriptorinfo', f'addr({address})')['descriptor']
        requests.append({'desc': desc, 'timestamp': timestamp})
    result = node.rpc('importdescriptors', requests, wallet=name)
    check(len(result) == len(requests) and all(row['success'] for row in result), f'descriptor import failed: {result}')


def approval_message(wtxid):
    return hashlib.sha256(b'Sitoshi/descriptor-restore-fixture/v1\x00' + bytes.fromhex(wtxid)).digest()


def signed_pair(node, funding, vout, recipient, first_mode, signer, public_key):
    raw = node.rpc('createrawtransaction', [{'txid': funding, 'vout': vout}], [{recipient: '0.99994000'}])
    signed = {}
    for mode in ('DEFAULT', 'ALL'):
        answer = node.rpc('signrawtransactionwithwallet', raw, [], mode, wallet='owner')
        check(answer['complete'], f'incomplete {mode} signature')
        wire = answer['hex']
        decoded = node.rpc('decoderawtransaction', wire)
        check(node.rpc('testmempoolaccept', [wire])[0]['allowed'], f'{mode} failed independent preflight')
        signed[mode] = (wire, decoded['txid'], decoded['hash'])
    alternate = 'ALL' if first_mode == 'DEFAULT' else 'DEFAULT'
    first, txid, first_id = signed[first_mode]
    mined, alternate_txid, mined_id = signed[alternate]
    check(txid == alternate_txid and first_id != mined_id, 'fixture needs two witnesses for one txid')
    approval = signer.sign(approval_message(first_id))
    check(signer.verify(approval_message(first_id), approval, public_key), 'archive control failed')
    check(not signer.verify(approval_message(mined_id), approval, public_key), 'approval accepted alternate witness')
    return {'txid': txid, 'vout': vout, 'first_mode': first_mode, 'first': first, 'first_id': first_id,
            'mined': mined, 'mined_id': mined_id, 'approval': approval}


def observe(node, name, pair, blockhash, signer, public_key):
    entry = wallet_tx(node, name, pair['txid'])
    if entry is None:
        return {'found': False, 'wallet_rpc_code': -5}
    check(entry['blockhash'] == blockhash and entry['confirmations'] > 0, 'wallet returned wrong confirmation')
    wire = entry['hex']
    decoded = node.rpc('decoderawtransaction', wire)
    check(decoded['txid'] == pair['txid'], 'wrong payment')
    matches_block = wire == pair['mined']
    matches_archive = wire == pair['first']
    check(matches_block != matches_archive, 'retrieved bytes outside fixture')
    verified = signer.verify(approval_message(decoded['hash']), pair['approval'], public_key)
    check(verified == matches_archive, 'approval result inconsistent with retrieved bytes')
    return {'found': True, 'wtxid': decoded['hash'], 'raw_bytes': len(bytes.fromhex(wire)),
            'matches_block': matches_block, 'matches_archived_bytes': matches_archive, 'approval_verified': verified}


def experiment(node, signer):
    rpc = node.rpc
    info = rpc('getnetworkinfo')
    check(info['version'] // 10000 == 28, 'this replay targets Core 28')
    check('txindex' not in rpc('getindexinfo'), 'txindex unexpectedly enabled')
    for name in ('miner', 'owner'):
        rpc('createwallet', name)
    mining_address = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 101, mining_address)
    deposits = [rpc('getnewaddress', '', 'bech32m', wallet='owner') for _ in range(2)]
    recipients = [rpc('getnewaddress', '', 'bech32m', wallet='miner') for _ in range(2)]
    funding = rpc('sendmany', '', {address: 1 for address in deposits}, wallet='miner')
    fund_hash = rpc('generatetoaddress', 1, mining_address)[0]
    fund_header = rpc('getblockheader', fund_hash)
    outputs = rpc('getrawtransaction', funding, True, fund_hash)['vout']
    public_key = signer.generate_keypair()
    pairs = []
    for deposit, recipient, mode in zip(deposits, recipients, ('DEFAULT', 'ALL')):
        selected = [out for out in outputs if out['scriptPubKey'].get('address') == deposit]
        check(len(selected) == 1 and selected[0]['value'] == 1, 'funding output mismatch')
        pairs.append(signed_pair(node, funding, selected[0]['n'], recipient, mode, signer, public_key))
    for pair in pairs:
        check(rpc('sendrawtransaction', pair['first']) == pair['txid'], 'broadcast mismatch')
        entry = wallet_tx(node, 'owner', pair['txid'])
        check(entry is not None and entry['hex'] == pair['first'], 'owner did not record first witness')

    # A three-hour block-time gap puts the deposit outside the spend-time
    # import's two-hour timestamp lookback. Read the actual headers to check it.
    rpc('setmocktime', fund_header['time'] + 10800)
    spend_hash = rpc('generateblock', mining_address, [pair['mined'] for pair in pairs])['hash']
    spend_header = rpc('getblockheader', spend_hash)
    check(spend_header['height'] == fund_header['height'] + 1, 'blocks must be adjacent')
    prior = fund_header
    while prior['time'] < spend_header['time'] - 7200 and 'previousblockhash' in prior:
        prior = rpc('getblockheader', prior['previousblockhash'])
    check(prior['time'] < spend_header['time'] - 7200, 'an earlier block overlaps the late import window')
    check(not rpc('getrawmempool'), 'restores require an empty mempool')
    for pair in pairs:
        wire = rpc('getrawtransaction', pair['txid'], False, spend_hash)
        check(wire == pair['mined'], 'block failed to commit the alternate witness')
        check(rpc('gettxout', funding, pair['vout']) is None, 'deposit remains unspent')

    views = {}
    for name, addresses, timestamp in (
        ('deposit_from_funding', deposits, fund_header['time']),
        ('deposit_from_spend', deposits, spend_header['time']),
        ('recipient_from_spend', recipients, spend_header['time']),
    ):
        restore(node, name, addresses, timestamp)
        has_funding = wallet_tx(node, name, funding) is not None
        check(has_funding == (name == 'deposit_from_funding'), f'unexpected funding visibility in {name}')
        observations = [observe(node, name, pair, spend_hash, signer, public_key) for pair in pairs]
        if name != 'deposit_from_spend':
            check(all(row['found'] and row['matches_block'] for row in observations), f'positive control failed: {name}')
        views[name] = {'import_timestamp': timestamp, 'funding_found': has_funding, 'payments': observations,
                       'payments_found': sum(row['found'] for row in observations)}
    return {'result': 'PASS', 'core': info['subversion'], 'verify_cmd': VERIFY, 'txindex': False,
            'funding_txid': funding, 'funding_block': fund_hash, 'spending_block': spend_hash,
            'funding_height': fund_header['height'], 'spending_height': spend_header['height'],
            'block_time_gap_seconds': spend_header['time'] - fund_header['time'], 'restores': views,
            'payments': [{'txid': p['txid'], 'funding_vout': p['vout'], 'first_mode': p['first_mode'],
                          'approved_wtxid': p['first_id'], 'mined_wtxid': p['mined_id'],
                          'approval_bytes': len(p['approval'])} for p in pairs],
            'scope': 'Core 28 private regtest, unpruned blocks, public address descriptors. Each deposit-only wallet watches neither recipient. The detached approval authenticates a wtxid using an independently held ML-DSA-44 key.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-restore-scan-') as directory:
        node = Node(directory)
        try:
            check(node.ready()['chain'] == 'regtest', 'unexpected chain')
            with oqs.Signature('ML-DSA-44') as signer:
                report = experiment(node, signer)
        finally:
            node.close()
    target = Path(__file__).resolve().parents[2] / DATASET
    target.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=target.parent, delete=False) as handle:
        pending = Path(handle.name)
    try:
        pending.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n', encoding='utf-8')
        check(json.loads(pending.read_text(encoding='utf-8')) == report, 'dataset round trip failed')
        os.replace(pending, target)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'dataset': DATASET, **report}, sort_keys=True))


if __name__ == '__main__':
    main()
