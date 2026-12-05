"""Scan a private Core regtest chain for public migration approvals. Public test funds only."""
import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from collections import Counter
from decimal import Decimal
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

import oqs


MAGIC = b'SMT1'
KEY_DOMAIN = b'Sitoshi/Survey/PublicTicket/ML-DSA-44/v1' + bytes(1)
WALLET = 'ticket_fixture'
TICKET_SATS = 20000
REG_FEE = 500


def hash160(data):
    return hashlib.new('ripemd160', hashlib.sha256(data).digest()).digest()


def outpoint(txid, index):
    return bytes.fromhex(txid)[::-1] + struct.pack('<I', index)


def p2pkh_script(key_hash):
    return bytes.fromhex('76a914') + key_hash + bytes.fromhex('88ac')


def ticket_script(target, commitment):
    payload = MAGIC + outpoint(*target) + commitment
    assert len(payload) == 72
    return bytes([0x6a, len(payload)]) + payload


def spend(prev, outputs):
    # This fixture uses one native wallet input and short output scripts.
    assert 0 < len(outputs) < 253
    raw = bytearray(struct.pack('<i', 2) + bytes([1]) + outpoint(*prev))
    raw.extend(bytes(1) + bytes.fromhex('ffffffff') + bytes([len(outputs)]))
    for sats, script in outputs:
        assert 0 <= sats and len(script) < 253
        raw.extend(struct.pack('<Q', sats) + bytes([len(script)]) + script)
    return (raw + bytes(4)).hex()


class Node:
    def __init__(self, directory, port):
        self.cookie = Path(directory) / 'regtest' / '.cookie'
        self.base = f'http://127.0.0.1:{port}'

    def rpc(self, method, *params, wallet=False):
        endpoint = self.base + ('/wallet/' + WALLET if wallet else '/')
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        req = Request(endpoint, json.dumps({'jsonrpc': '1.0', 'id': 'survey', 'method': method, 'params': params}).encode(), {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=20) as reply:
                body = json.load(reply, parse_float=Decimal)
        except HTTPError as err:
            raise RuntimeError(f'{method}: {err.read().decode()}') from err
        if body['error']:
            raise RuntimeError(f'{method}: {body["error"]}')
        return body['result']

    def wallet(self, method, *params):
        return self.rpc(method, *params, wallet=True)

    def publish(self, prev, outputs, coverage='ALL'):
        signed = self.wallet('signrawtransactionwithwallet', spend(prev, outputs), [], coverage)
        if not signed['complete']:
            raise RuntimeError(f'incomplete fixture signature: {signed.get("errors")}')
        return self.rpc('sendrawtransaction', signed['hex'])


class Scanner:
    """Consume fully validated active-chain blocks in order, starting at genesis."""
    def __init__(self, target, cutoff):
        self.target = target
        self.cutoff = cutoff
        self.prev_scripts = {}
        self.keys = set()
        self.events = []
        self.tip = None
        self.height = -1
        self.prefix = bytes([0x6a, 72]) + MAGIC + outpoint(*target)

    def classify(self, tx, height, marker):
        if len(tx['vin']) != 1 or 'txid' not in tx['vin'][0]:
            return 'input_shape'
        vin = tx['vin'][0]
        witness = vin.get('txinwitness', [])
        if len(witness) != 2 or vin['scriptSig']['hex']:
            return 'input_shape'
        sig, pub = map(bytes.fromhex, witness)
        if len(pub) != 33 or pub[0] not in (2, 3):
            return 'key_encoding'
        key_hash = hash160(pub)
        ticket_parent = self.prev_scripts.get((vin['txid'], vin['vout']))
        if ticket_parent != bytes.fromhex('0014') + key_hash:
            return 'ticket_script'
        if self.prev_scripts.get(self.target) != p2pkh_script(key_hash):
            return 'unrelated_key'
        if not sig or sig[-1] != 1:
            return 'signature_coverage'
        if height > self.cutoff:
            return 'late'
        commitment = marker[len(self.prefix):]
        repeat = commitment in self.keys
        self.keys.add(commitment)
        return 'repeat' if repeat else 'new_key'

    def feed(self, block):
        assert block['height'] == self.height + 1 and block.get('previousblockhash') == self.tip
        self.tip, self.height = block['hash'], block['height']
        for tx in block['tx']:
            outputs = [(v['n'], bytes.fromhex(v['scriptPubKey']['hex']), v['value']) for v in tx['vout']]
            markers = [s for _, s, value in outputs if value == 0 and s.startswith(self.prefix) and len(s) == len(self.prefix) + 32]
            if markers:
                outcome = self.classify(tx, self.height, markers[0]) if len(markers) == 1 else 'ambiguous_marker'
                self.events.append({'txid': tx['txid'], 'height': self.height, 'outcome': outcome, 'vbytes': tx['vsize']})
            for index, script, _ in outputs:
                self.prev_scripts[(tx['txid'], index)] = script


def run(node):
    node.rpc('createwallet', WALLET)
    def address():
        return node.wallet('getnewaddress', '', 'bech32')
    def info(addr):
        return node.wallet('getaddressinfo', addr)
    mining = address()
    def mine(count=1):
        return node.rpc('generatetoaddress', count, mining)[-1]
    def block(blockhash):
        return node.rpc('getblock', blockhash, 2)

    mine(104)
    owner, other, change = [info(address()) for _ in range(3)]
    owner_pub = bytes.fromhex(owner['pubkey'])
    owner_pkh = p2pkh_script(hash160(owner_pub))
    owner_wpkh, other_wpkh, change_spk = [bytes.fromhex(i['scriptPubKey']) for i in (owner, other, change)]
    assert owner_wpkh == bytes.fromhex('0014') + hash160(owner_pub) and other_wpkh != owner_wpkh
    descriptor = node.rpc('getdescriptorinfo', 'pkh(' + owner_pub.hex() + ')')['descriptor']
    legacy_address, = node.rpc('deriveaddresses', descriptor)
    deposit_id = node.wallet('sendtoaddress', legacy_address, 0.125)
    deposit_block = block(mine())
    deposit, = [t for t in deposit_block['tx'] if t['txid'] == deposit_id]
    target_index, = [v['n'] for v in deposit['vout'] if v['scriptPubKey']['hex'] == owner_pkh.hex()]
    target = (deposit_id, target_index)

    with oqs.Signature('ML-DSA-44') as signer:
        pubs = [signer.generate_keypair() for _ in range(3)]
    commits = [hashlib.sha256(KEY_DOMAIN + p).digest() for p in pubs]
    assert len(set(commits)) == 3 and all(len(p) == 1312 for p in pubs)
    coin = next(u for u in node.wallet('listunspent', 1) if u['spendable'] and u['amount'] >= 1 and u['scriptPubKey'].startswith('0014'))
    sats = int(coin['amount'] * 100000000)
    scripts = [owner_wpkh, owner_wpkh, other_wpkh, owner_wpkh, owner_wpkh, owner_wpkh]
    funding_outputs = [(TICKET_SATS, script) for script in scripts]
    funding_outputs.append((sats - len(scripts) * TICKET_SATS - 2000, change_spk))
    funding_id = node.publish((coin['txid'], coin['vout']), funding_outputs)
    funding_block = block(mine())
    funding, = [t for t in funding_block['tx'] if t['txid'] == funding_id]
    assert [v['scriptPubKey']['hex'] for v in funding['vout'][:-1]] == [s.hex() for s in scripts]
    cutoff = funding_block['height'] + 2
    scanner = Scanner(target, cutoff)
    for height in range(funding_block['height'] + 1):
        scanner.feed(block(node.rpc('getblockhash', height)))
    assert not scanner.events

    def register(index, key_index, coverage='ALL'):
        return node.publish((funding_id, index), [(0, ticket_script(target, commits[key_index])), (TICKET_SATS - REG_FEE, change_spk)], coverage)
    def observe():
        scanner.feed(block(mine()))
        utxo = node.rpc('gettxout', *target, False)
        assert utxo and utxo['scriptPubKey']['hex'] == owner_pkh.hex() and utxo['value'] == Decimal('0.125')
        return len(scanner.keys)

    repeat_pair = {register(0, 0), register(1, 0)}
    outsider = register(2, 1)
    weak = register(3, 1, 'NONE')
    first = observe()
    assert scanner.keys == {commits[0]}
    rival = register(4, 1)
    second = observe()
    assert scanner.height == cutoff and scanner.keys == set(commits[:2])
    late = register(5, 2)
    third = observe()
    assert scanner.keys == set(commits[:2]) and [first, second, third] == [1, 2, 2]
    outcomes = {e['txid']: e['outcome'] for e in scanner.events}
    assert len(outcomes) == len(scanner.events) == 6
    assert sorted(outcomes[t] for t in repeat_pair) == ['new_key', 'repeat']
    assert [outcomes[t] for t in (outsider, weak, rival, late)] == ['unrelated_key', 'signature_coverage', 'new_key', 'late']
    print(json.dumps({'core': node.rpc('getnetworkinfo')['subversion'], 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'deposit_vbytes': deposit['vsize'], 'six_ticket_funding_vbytes_including_change': funding['vsize'], 'registration_vbytes_and_outcomes': scanner.events, 'outcome_counts': dict(Counter(outcomes.values())), 'cutoff_height_inclusive': cutoff, 'distinct_timely_commitments_by_tip': [first, second, third], 'deposit_unspent_at_all_three_tips': True, 'scope': 'One active regtest chain, compressed-key P2PKH deposit, separate native P2WPKH tickets, exact SIGHASH_ALL. Core validates signatures. The wallet indexes confirmed commitments. Public evidence identifies conflicting approvals; determining the rightful owner and proving possession of an unopened ML-DSA key require additional evidence.'}, indent=2))
    print('PASS public conflict visible at cutoff, duplicate and coverage controls, late exclusion and deposit preservation')


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('bitcoind must be on PATH or named by BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-public-ticket-') as directory:
        with socket.socket() as listener:
            listener.bind(('127.0.0.1', 0))
            port = listener.getsockname()[1]
        node = Node(directory, port)
        args = [binary, '-regtest', '-server=1', '-listen=0', '-networkactive=0', '-dnsseed=0', '-printtoconsole=0', '-fallbackfee=0.00002000', f'-rpcport={port}', f'-datadir={directory}']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        try:
            deadline = time.monotonic() + 35
            while True:
                if proc.poll() is not None:
                    raise RuntimeError(f'fixture node exited during startup: {proc.returncode}')
                try:
                    node.rpc('getblockchaininfo')
                    break
                except (OSError, URLError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            print('Fixture node ready', flush=True)
            run(node)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


if __name__ == '__main__':
    main()
