"""Recover a sweep change allowance across actual Core block-file pruning."""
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
from decimal import Decimal


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_pruned_change_restore.json'
SATS = Decimal(100_000_000)
CAP = 10_280
PARENT_FEE = 2_000


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def sats(amount):
    value = Decimal(str(amount)) * SATS
    assert value == value.to_integral_value()
    return int(value)


def btc(value):
    return format(Decimal(value) / SATS, '.8f')


class RpcError(Exception):
    def __init__(self, error):
        super().__init__(error['message'])
        self.code = error['code']


class Node:
    def __init__(self, directory):
        self.directory = directory
        self.process = None
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]

    def rpc(self, method, *params):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        auth = 'Basic ' + base64.b64encode(cookie).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params})
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=60)
        try:
            conn.request('POST', '/', body, {'Authorization': auth, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read(), parse_float=Decimal)
        finally:
            conn.close()
        if reply['error'] is not None:
            raise RpcError(reply['error'])
        return reply['result']

    def start(self, walletless=False):
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        if not binary:
            raise RuntimeError('Set BITCOIND to the Core regtest executable')
        args = [binary, '-regtest', '-server', '-listen=0', '-connect=0', '-dnsseed=0',
                '-prune=1', '-fastprune=1', '-txindex=0', '-persistmempool=0',
                '-fallbackfee=0.0002', '-printtoconsole=0', f'-datadir={self.directory}',
                '-rpcbind=127.0.0.1', f'-rpcport={self.port}']
        if walletless:
            args.append('-disablewallet=1')
        self.process = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            if self.process.poll() is not None:
                raise RuntimeError(f'bitcoind exited with {self.process.returncode}')
            try:
                self.rpc('getblockcount')
                return
            except (OSError, RpcError, http.client.HTTPException):
                time.sleep(0.1)
        raise RuntimeError('regtest RPC startup timed out')

    def stop(self):
        if self.process is None or self.process.poll() is not None:
            return
        try:
            self.rpc('stop')
            self.process.wait(timeout=15)
        finally:
            if self.process.poll() is None:
                self.process.terminate()
                try:
                    self.process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    self.process.kill()
                    self.process.wait()


def signed(node, raw):
    result = node.rpc('signrawtransactionwithwallet', raw)
    assert result['complete'], result.get('errors')
    return result['hex']


def outpoint(vin):
    return vin['txid'], vin['vout']


class Refusal(ValueError):
    pass


def review(node, manifest, pin, receipt, child):
    if digest(canonical(manifest)) != pin:
        raise Refusal('enrollment pin')
    if receipt is None:
        raise Refusal('missing parent receipt')
    parent = node.rpc('decoderawtransaction', receipt, False)
    if parent['txid'] != manifest['parent_txid']:
        raise Refusal('parent txid')
    roots = {outpoint(row): row for row in manifest['deposits']}
    inputs = [outpoint(vin) for vin in parent['vin']]
    if len(inputs) != len(set(inputs)) or set(inputs) != set(roots):
        raise Refusal('parent inputs')
    parent_fee = sum(x['amount_sat'] for x in roots.values()) - sum(sats(o['value']) for o in parent['vout'])
    allowance = sum(x['allowance_sat'] for x in roots.values())
    if not 0 <= parent_fee <= allowance:
        raise Refusal('parent fee')
    index = manifest['change_vout']
    change = parent['vout'][index]
    if change['scriptPubKey']['hex'] != manifest['change_script']:
        raise Refusal('change script')
    if [outpoint(i) for i in child['vin']] != [(parent['txid'], index)]:
        raise Refusal('child input')
    if [o['scriptPubKey']['hex'] for o in child['vout']] != [manifest['child_destination']]:
        raise Refusal('child destination')
    fee = sats(change['value']) - sats(child['vout'][0]['value'])
    if not 0 <= fee <= allowance - parent_fee:
        raise Refusal('child fee outside carry')
    return {'parent_fee_sat': parent_fee, 'carry_sat': allowance - parent_fee, 'child_fee_sat': fee}


def refusal(reason, *args):
    try:
        review(*args)
    except Refusal as exc:
        assert str(exc) == reason, (reason, str(exc))
        return reason
    raise AssertionError(f'expected refusal: {reason}')


def run(node):
    node.start()
    rpc = node.rpc
    version = rpc('getnetworkinfo')['version']
    rpc('createwallet', 'fixture')
    def address():
        return rpc('getnewaddress', '', 'bech32m')
    miner = address()
    rpc('generatetoaddress', 101, miner)
    deposits = [address() for _ in range(8)]
    funding_id = rpc('sendmany', '', {a: btc(100_000) for a in deposits})
    funding = rpc('getrawtransaction', funding_id, True)
    rpc('generatetoaddress', 1, miner)
    roots = [{'txid': funding_id, 'vout': o['n'], 'amount_sat': sats(o['value']),
              'allowance_sat': CAP // 8} for o in funding['vout']
             if o['scriptPubKey'].get('address') in deposits]
    assert len(roots) == 8 and sum(r['allowance_sat'] for r in roots) == CAP
    assert all(r['amount_sat'] == 100_000 for r in roots)
    parent_inputs = [{'txid': r['txid'], 'vout': r['vout']} for r in roots]
    payee, change_address, final_address = address(), address(), address()
    receipt = rpc('createrawtransaction', parent_inputs, [{payee: btc(400_000)}, {change_address: btc(398_000)}])
    wire = signed(node, receipt)
    parent_id = rpc('sendrawtransaction', wire)
    block = rpc('generatetoaddress', 1, miner)[0]
    height = rpc('getblockheader', block)['height']
    before = rpc('getrawtransaction', parent_id, True, block)
    assert before['hex'] == wire and rpc('decoderawtransaction', receipt, False)['txid'] == parent_id
    parent_stats = rpc('getblockstats', height, ['blockhash', 'totalfee'])
    assert parent_stats == {'blockhash': block, 'totalfee': PARENT_FEE}
    change = before['vout'][1]
    assert change['scriptPubKey']['address'] == change_address and sats(change['value']) == 398_000
    child_input = [{'txid': parent_id, 'vout': 1}]
    def child_wire(fee):
        raw = rpc('createrawtransaction', child_input, {final_address: btc(398_000 - fee)})
        return signed(node, raw)
    at_cap = child_wire(CAP - PARENT_FEE)
    above_cap = child_wire(CAP - PARENT_FEE + 1)
    manifest = {'deposits': roots, 'parent_txid': parent_id, 'change_vout': 1,
                'change_script': change['scriptPubKey']['hex'],
                'child_destination': rpc('getaddressinfo', final_address)['scriptPubKey']}
    pin = digest(canonical(manifest))
    accepted_before = review(node, manifest, pin, receipt, rpc('decoderawtransaction', at_cap))
    rpc('generatetoaddress', 1200, miner)
    tip = rpc('getblockcount')
    rpc('pruneblockchain', tip - 300)
    node.stop()
    node.start(walletless=True)
    info = rpc('getblockchaininfo')
    assert info['blocks'] == tip and info['pruned'] and info['pruneheight'] > height, info
    assert rpc('getblockheader', block)['height'] == height
    try:
        rpc('getrawtransaction', parent_id, True, block)
    except RpcError as exc:
        assert 'not available' in str(exc).lower() or 'prun' in str(exc).lower(), str(exc)
        lookup_error = {'code': exc.code, 'message': str(exc)}
    else:
        raise AssertionError('old parent still retrievable from the named block')
    utxo = rpc('gettxout', parent_id, 1, False)
    assert sats(utxo['value']) == 398_000 and utxo['scriptPubKey']['hex'] == manifest['change_script']
    assert all(rpc('gettxout', r['txid'], r['vout'], False) is None for r in roots)
    child = rpc('decoderawtransaction', at_cap)
    above = rpc('decoderawtransaction', above_cap)
    accepted_after = review(node, manifest, pin, receipt, child)
    assert accepted_before == accepted_after == {'parent_fee_sat': 2000, 'carry_sat': 8280, 'child_fee_sat': 8280}
    wrong_parent = rpc('createrawtransaction', parent_inputs, [{payee: btc(399_999)}, {change_address: btc(398_000)}])
    controls = [refusal('missing parent receipt', node, manifest, pin, None, child),
                refusal('parent txid', node, manifest, pin, wrong_parent, child),
                refusal('enrollment pin', node, dict(manifest, change_vout=0), pin, receipt, child),
                refusal('child fee outside carry', node, manifest, pin, receipt, above)]
    assert rpc('sendrawtransaction', at_cap) == child['txid']
    mined = rpc('generatetoaddress', 1, miner)[0]
    assert rpc('getblock', mined, 1)['tx'][1:] == [child['txid']]
    stats = rpc('getblockstats', tip + 1, ['blockhash', 'totalfee'])
    assert stats == {'blockhash': mined, 'totalfee': accepted_after['child_fee_sat']}
    return {'schema': 'sitoshi/pruned-change-restore/1', 'core_version': version,
            'parent_txid': parent_id, 'parent_block': block, 'parent_height': height,
            'restart_tip': tip, 'pruneheight': info['pruneheight'], 'parent_lookup_after_restart': lookup_error,
            'full_parent_bytes': len(bytes.fromhex(wire)), 'stripped_parent_bytes': len(bytes.fromhex(receipt)),
            'unspent_change_sat': sats(utxo['value']), 'spent_enrolled_inputs': len(roots),
            'review_before_prune': accepted_before, 'review_after_restart': accepted_after,
            'manifest_sha256': pin, 'refusals': controls, 'child_txid': child['txid'],
            'parent_mined_fee_sat': parent_stats['totalfee'], 'child_block_stats': stats,
            'scope': 'One approved parent and one designated change output. The reviewer has an independently trusted manifest pin. Core decodes the archived bytes and mines native Taproot spends. This tests historical data availability and wallet fee review. Integrated PQ signing and seed-only enrollment recovery remain open.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-pruned-change-') as tmp:
        node = Node(Path(tmp))
        try:
            result = run(node)
        finally:
            node.stop()
    result['source_sha256'] = digest(Path(__file__).read_bytes())
    payload = json.dumps(result, sort_keys=True, indent=2).encode() + b'\n'
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as stream:
        stream.write(payload)
        staging = Path(stream.name)
    try:
        assert json.loads(staging.read_bytes()) == result
        os.replace(staging, DATASET)
    finally:
        staging.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': digest(payload), **result}, sort_keys=True))


if __name__ == '__main__':
    main()
