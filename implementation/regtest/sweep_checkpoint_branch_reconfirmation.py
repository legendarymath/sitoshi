"""Check an ML-DSA wallet fee checkpoint across replacement and reconfirmation on Core regtest."""

import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen
import base64

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_checkpoint_branch_reconfirmation.json'
CAP = 10_280
DEPOSIT = 1_000_000
CHANGE = 500_000
DOMAIN = b'Sitoshi/fee-checkpoint/branch-reconfirmation/v1\x00'


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def sats(output):
    amount = Decimal(str(output['value'])) * 100_000_000
    require(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


def btc(amount):
    return format(Decimal(amount).scaleb(-8), '.8f')


def script(output):
    return output['scriptPubKey']['hex']


def spends_only(tx, txid, index):
    return len(tx['vin']) == 1 and (tx['vin'][0].get('txid'), tx['vin'][0].get('vout')) == (txid, index)


def refused(operation, reason):
    try:
        operation()
    except ValueError as exc:
        require(str(exc) == reason, f'expected {reason}, got {exc}')
        return reason
    raise AssertionError(f'accepted control: {reason}')


class Node:
    def __init__(self, directory):
        self.directory = Path(directory)
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        self.url = f'http://127.0.0.1:{port}'
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        require(binary, 'bitcoind executable required')
        self.proc = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-printtoconsole=0', '-fallbackfee=0.0002', f'-datadir={directory}', f'-rpcport={port}'])

    def call(self, method, *params, wallet=False):
        cookie = (self.directory / 'regtest/.cookie').read_bytes().strip()
        auth = base64.b64encode(cookie).decode('ascii')
        body = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params}).encode()
        req = Request(self.url + ('/wallet/bench' if wallet else '/'), body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=30) as response:
                result = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if result['error'] is not None:
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']

    def start(self):
        for _ in range(300):
            require(self.proc.poll() is None, 'bitcoind exited during startup')
            try:
                self.call('getblockcount')
                return
            except (FileNotFoundError, URLError, RuntimeError, TimeoutError):
                time.sleep(0.1)
        raise TimeoutError('regtest RPC startup')

    def close(self):
        if self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()

    def address(self):
        return self.call('getnewaddress', '', 'bech32m', wallet=True)

    def sign(self, raw):
        result = self.call('signrawtransactionwithwallet', raw, wallet=True)
        require(result['complete'], 'incomplete native signature')
        return result['hex']

    def mine_one(self, raw, expected_txid, fee):
        block = self.call('generateblock', self.address(), [raw])['hash']
        header = self.call('getblock', block, 1)
        require(header['tx'][1:] == [expected_txid], 'unexpected block transactions')
        stats = self.call('getblockstats', header['height'], ['blockhash', 'totalfee'])
        require(stats == {'blockhash': block, 'totalfee': fee}, 'wrong active block or mined fee')
        return stats


def pin_manifest(manifest):
    encoded = json.dumps(manifest, sort_keys=True, separators=(',', ':')).encode('ascii')
    return hashlib.sha256(encoded).digest()


def checkpoint_message(pin, parent, carry):
    output = parent['vout'][0]
    program = bytes.fromhex(script(output))
    require(len(program) == 34 and program[:2] == b'\x51\x20', 'expected Taproot change')
    return DOMAIN + pin + bytes.fromhex(parent['txid']) + struct.pack('<IQQ', 0, sats(output), carry) + program


def issue(signer, manifest, parent, approved_payment):
    require(spends_only(parent, manifest['root_txid'], manifest['root_vout']), 'funding outpoint')
    require(len(parent['vout']) == 2, 'parent outputs')
    change, payment = parent['vout']
    require(script(change) == manifest['change_script'] and sats(change) == CHANGE, 'change authorization')
    require(script(payment) == manifest['payee_script'] and sats(payment) == approved_payment, 'payment authorization')
    fee = manifest['value_sat'] - sats(change) - sats(payment)
    require(0 <= fee <= manifest['cap_sat'], 'parent fee')
    carry = manifest['cap_sat'] - fee
    signature = signer.sign(checkpoint_message(pin_manifest(manifest), parent, carry))
    return struct.pack('<Q', carry) + signature


def review(manifest, trusted_pin, verifier, token, parent, child):
    require(pin_manifest(manifest) == trusted_pin, 'enrollment pin')
    require(len(token) == 8 + 2420, 'checkpoint length')
    carry = struct.unpack('<Q', token[:8])[0]
    public_key = bytes.fromhex(manifest['checkpoint_public_key'])
    require(verifier.verify(checkpoint_message(trusted_pin, parent, carry), token[8:], public_key), 'checkpoint signature')
    require(script(parent['vout'][0]) == manifest['change_script'], 'change script')
    require(spends_only(child, parent['txid'], 0), 'child outpoint')
    require(len(child['vout']) == 1 and script(child['vout'][0]) == manifest['payee_script'], 'child payment')
    fee = sats(parent['vout'][0]) - sats(child['vout'][0])
    require(0 <= fee <= carry <= manifest['cap_sat'], 'child fee outside carry')
    return fee


def experiment(node):
    rpc = node.call
    rpc('createwallet', 'bench')
    miner, deposit, change, payee = [node.address() for _ in range(4)]
    rpc('generatetoaddress', 101, miner)
    root_id = rpc('sendtoaddress', deposit, btc(DEPOSIT), wallet=True)
    root_block = rpc('generatetoaddress', 1, miner)[0]
    root = rpc('getrawtransaction', root_id, True, root_block)
    deposit_script, change_script, payee_script = [rpc('getaddressinfo', addr, wallet=True)['scriptPubKey'] for addr in (deposit, change, payee)]
    matches = [o['n'] for o in root['vout'] if script(o) == deposit_script and sats(o) == DEPOSIT]
    require(len(matches) == 1, 'funding output')
    root_index = matches[0]
    require(sats(rpc('gettxout', root_id, root_index, False)) == DEPOSIT, 'funding UTXO')
    parents, checkpoints, blocks, controls = {}, {}, {}, {}
    fees = {'A': 2000, 'B': 4000}
    with oqs.Signature('ML-DSA-44') as issuer:
        manifest = {'root_txid': root_id, 'root_vout': root_index, 'root_script': deposit_script, 'value_sat': DEPOSIT, 'cap_sat': CAP, 'change_script': change_script, 'payee_script': payee_script, 'checkpoint_public_key': issuer.generate_keypair().hex()}
        pin = pin_manifest(manifest)
        for label, fee in fees.items():
            payment = DEPOSIT - CHANGE - fee
            raw = rpc('createrawtransaction', [{'txid': root_id, 'vout': root_index}], [{change: btc(CHANGE)}, {payee: btc(payment)}])
            signed = node.sign(raw)
            parent = rpc('decoderawtransaction', signed)
            parents[label] = (signed, parent)
            checkpoints[label] = issue(issuer, manifest, parent, payment)
    raw_a, parent_a = parents['A']
    raw_b, parent_b = parents['B']
    require(parent_a['txid'] != parent_b['txid'] and parent_a['vout'][0] == parent_b['vout'][0], 'branch fixture')
    blocks['A_first'] = node.mine_one(raw_a, parent_a['txid'], fees['A'])
    require(sats(rpc('gettxout', parent_a['txid'], 0, False)) == CHANGE, 'initial change UTXO')
    rpc('invalidateblock', blocks['A_first']['blockhash'])
    require(rpc('getbestblockhash') == root_block, 'original fork point')
    children = {}
    for label, other in [('B', 'A'), ('A', 'B')]:
        raw, parent = parents[label]
        parent_stats = node.mine_one(raw, parent['txid'], fees[label])
        blocks[label + '_parent'] = parent_stats
        require(rpc('gettxout', parents[other][1]['txid'], 0, False) is None, 'disconnected change in active UTXO set')
        active = rpc('gettxout', parent['txid'], 0, False)
        require(sats(active) == CHANGE and script(active) == change_script, 'active change UTXO')
        child_input = [{'txid': parent['txid'], 'vout': 0}]
        limit = CAP - fees[label]
        child = rpc('createrawtransaction', child_input, [{payee: btc(CHANGE - limit)}])
        over = rpc('createrawtransaction', child_input, [{payee: btc(CHANGE - limit - 1)}])
        decoded, excessive = [rpc('decoderawtransaction', candidate) for candidate in (child, over)]
        with oqs.Signature('ML-DSA-44') as verifier:
            def decide(token, tx):
                return review(manifest, pin, verifier, token, parent, tx)
            exact = decide(checkpoints[label], decoded)
            require(exact == limit, 'exact fee boundary')
            controls[label] = {
                'foreign_checkpoint': refused(lambda: decide(checkpoints[other], decoded), 'checkpoint signature'),
                'one_sat_over': refused(lambda: decide(checkpoints[label], excessive), 'child fee outside carry'),
                'edited_carry': refused(lambda: decide(struct.pack('<Q', limit + 1) + checkpoints[label][8:], decoded), 'checkpoint signature')
            }
        signed_child = node.sign(child)
        final_child = rpc('decoderawtransaction', signed_child)
        require(final_child['txid'] == decoded['txid'], 'native child txid changed on signing')
        children[label] = signed_child
        blocks[label + '_child'] = node.mine_one(signed_child, final_child['txid'], exact)
        if label == 'B':
            rpc('invalidateblock', parent_stats['blockhash'])
            require(rpc('getbestblockhash') == root_block, 'replacement fork point')
    require(blocks['A_first']['blockhash'] != blocks['A_parent']['blockhash'], 'original block reused')
    totals = {label: blocks[label + '_parent']['totalfee'] + blocks[label + '_child']['totalfee'] for label in fees}
    require(all(total == CAP for total in totals.values()), 'compatible branch fee sum')
    return {'schema': 'sitoshi/sweep-checkpoint-branch-reconfirmation/1', 'core_version': rpc('getnetworkinfo')['version'], 'manifest': manifest, 'manifest_sha256': pin.hex(), 'root_block': root_block, 'blocks': blocks, 'compatible_mined_fees_sat': totals, 'refusals': controls, 'checkpoint_transport_bytes': {k: len(v) for k, v in checkpoints.items()}, 'checkpoints_hex': {k: v.hex() for k, v in checkpoints.items()}, 'signed_parents_hex': {k: v[0] for k, v in parents.items()}, 'signed_children_hex': children, 'scope': 'One trusted funding root and one authorized checkpoint issuer. Core mines native Taproot spends. Detached ML-DSA receipts authenticate wallet allowances. Active-chain UTXO checks use a connected node. The offline reviewer receives decoded transactions and an independently pinned enrollment. This fixture covers two mutually exclusive histories and does not qualify hardware or establish safe issuance across new enrollments.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-checkpoint-') as directory:
        node = Node(directory)
        try:
            node.start()
            result = experiment(node)
        finally:
            node.close()
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    payload = (json.dumps(result, sort_keys=True, indent=2) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as staged:
        staged.write(payload)
        staged_path = Path(staged.name)
    try:
        os.replace(staged_path, DATASET)
    finally:
        staged_path.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), 'core_version': result['core_version'], 'compatible_mined_fees_sat': result['compatible_mined_fees_sat'], 'checkpoint_transport_bytes': result['checkpoint_transport_bytes'], 'blocks': result['blocks'], 'refusals': result['refusals']}, sort_keys=True))


if __name__ == '__main__':
    main()
