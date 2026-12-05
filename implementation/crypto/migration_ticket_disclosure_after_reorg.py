"""Measure same-key ticket disclosure across a private Bitcoin Core regtest reorg.

The observer receives public transaction data and deposit scripts. Wallet RPC
is used by the fixture builder only. The receipt encoding is local to this
experiment. Bitcoin Core validates the ticket as an ordinary P2WPKH spend.
"""
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
from pathlib import Path

import oqs


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sha256(data):
    return hashlib.sha256(data).digest()


def hash160(data):
    return hashlib.new('ripemd160', sha256(data)).digest()


def legacy_address(pubkey):
    # Regtest P2PKH starts with a nonzero version byte, so no leading-zero case.
    payload = b'\x6f' + hash160(pubkey)
    number = int.from_bytes(payload + sha256(sha256(payload))[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    digits = []
    while number:
        number, digit = divmod(number, 58)
        digits.append(alphabet[digit])
    return ''.join(reversed(digits))


def rpc_arg(value):
    return value if isinstance(value, str) else json.dumps(value, separators=(',', ':'))


def output_at_address(tx, address):
    matches = [out for out in tx['vout'] if out['scriptPubKey'].get('address') == address]
    check(len(matches) == 1, 'funding output missing or ambiguous')
    return matches[0]


class Observer:
    def __init__(self, deposits):
        self.deposits = {name: bytes.fromhex(out['scriptPubKey']['hex']) for name, out in deposits.items()}
        self.seen_keys = set()

    def inspect(self, transactions):
        # The registration input uses native P2WPKH. Inspect its public witness
        # shape, without consulting the signing wallet or a known pubkey list.
        for tx in transactions:
            for txin in tx['vin']:
                witness = txin.get('txinwitness', [])
                if len(witness) == 2:
                    key = bytes.fromhex(witness[1])
                    if len(key) == 33 and key[0] in (2, 3):
                        self.seen_keys.add(key)

    def matched_deposits(self):
        scripts = {b'\x76\xa9\x14' + hash160(key) + b'\x88\xac' for key in self.seen_keys}
        return sorted(name for name, script in self.deposits.items() if script in scripts)


def exercise(rpc):
    rpc('createwallet', 'sponsor')
    rpc('createwallet', 'enroller')

    def sponsor(method, *args):
        return rpc(method, *args, wallet='sponsor')

    def enroller(method, *args):
        return rpc(method, *args, wallet='enroller')

    mine_to = sponsor('getnewaddress', '', 'bech32')
    rpc('generatetoaddress', 101, mine_to)
    ticket_address = enroller('getnewaddress', '', 'bech32')
    control_address = enroller('getnewaddress', '', 'bech32')

    def paired_legacy(address):
        return legacy_address(bytes.fromhex(enroller('getaddressinfo', address)['pubkey']))

    target = paired_legacy(ticket_address)
    control = paired_legacy(control_address)
    check(target != control, 'control must have an independent key')
    funding_id = sponsor('sendmany', '', {target: 0.1, control: 0.1, ticket_address: 0.02})
    funding_hash = rpc('generatetoaddress', 1, mine_to)[0]
    funding_block = rpc('getblock', funding_hash, 2)
    check(len(funding_block['tx']) == 2, 'unexpected transaction in funding block')
    funding = next(tx for tx in funding_block['tx'] if tx['txid'] == funding_id)
    deposits = {'same_key': output_at_address(funding, target), 'independent_key': output_at_address(funding, control)}
    ticket = output_at_address(funding, ticket_address)
    target_script = bytes.fromhex(deposits['same_key']['scriptPubKey']['hex'])
    check(target_script[:3] == b'\x76\xa9\x14' and target_script[-2:] == b'\x88\xac' and len(target_script) == 25, 'expected P2PKH')
    check(bytes.fromhex(ticket['scriptPubKey']['hex']) == b'\x00\x14' + target_script[3:23], 'ticket and target hashes differ')

    with oqs.Signature('ML-DSA-44') as signer:
        pq_public = signer.generate_keypair()
    outpoint = bytes.fromhex(funding_id)[::-1] + deposits['same_key']['n'].to_bytes(4, 'little')
    payload = b'STK1' + outpoint + sha256(pq_public)
    change = enroller('getnewaddress', '', 'bech32')
    unsigned = rpc('createrawtransaction', [{'txid': funding_id, 'vout': ticket['n']}], [{'data': payload.hex()}, {change: 0.01999}])
    signed = enroller('signrawtransactionwithwallet', unsigned, [], 'ALL')
    check(signed['complete'], 'ticket signing incomplete')
    receipt = rpc('decoderawtransaction', signed['hex'])
    receipt_id = receipt['txid']
    check(len(receipt['vin']) == 1 and receipt['vin'][0]['txinwitness'][0].endswith('01'), 'expected SIGHASH_ALL ticket')
    expected_script = (b'\x6a' + bytes([len(payload)]) + payload).hex()
    check(sum(out['scriptPubKey']['hex'] == expected_script for out in receipt['vout']) == 1, 'receipt payload mismatch')

    observer = Observer(deposits)
    observer.inspect(funding_block['tx'])
    states = []

    def snapshot(stage):
        # Query the active-chain UTXO view even if Core keeps a disconnected
        # transaction in its mempool. The funding block must stay on-chain.
        check(rpc('getblockhash', funding_block['height']) == funding_hash, 'funding left active chain')
        for name, output in deposits.items():
            check(rpc('gettxout', funding_id, output['n'], False) is not None, name + ' deposit spent')
        confirmed = []
        for height in range(funding_block['height'] + 1, rpc('getblockcount') + 1):
            confirmed.extend(rpc('getblock', rpc('getblockhash', height), 1)['tx'])
        states.append({'stage': stage, 'confirmed_registration': receipt_id in confirmed,
                       'deposits_with_observed_key': observer.matched_deposits(), 'both_deposits_unspent': True})

    snapshot('funded')
    check(rpc('sendrawtransaction', signed['hex']) == receipt_id, 'broadcast txid changed')
    rpc('getmempoolentry', receipt_id)
    observer.inspect([rpc('getrawtransaction', receipt_id, True)])
    snapshot('observed_in_mempool')
    first = rpc('generatetoaddress', 1, mine_to)[0]
    first_block = rpc('getblock', first, 2)
    observer.inspect(first_block['tx'])
    snapshot('confirmed')
    rpc('invalidateblock', first)
    replacement = rpc('generateblock', mine_to, [])['hash']
    replacement_block = rpc('getblock', replacement, 2)
    check(replacement_block['height'] == first_block['height'] and replacement_block['previousblockhash'] == funding_hash, 'wrong replacement branch')
    check(rpc('getblockheader', first)['confirmations'] == -1, 'old block still active')
    check(len(replacement_block['tx']) == 1, 'replacement should contain only coinbase')
    observer.inspect(replacement_block['tx'])
    snapshot('replaced')

    fresh = Observer(deposits)
    fresh.inspect(funding_block['tx'] + replacement_block['tx'])
    check(fresh.matched_deposits() == [], 'active suffix unexpectedly reveals a deposit key')
    check([s['confirmed_registration'] for s in states] == [False, False, True, False], 'wrong chain enrollment history')
    check([s['deposits_with_observed_key'] for s in states] == [[], ['same_key'], ['same_key'], ['same_key']], 'wrong disclosure history')
    return {'bitcoin_core': rpc('getnetworkinfo')['subversion'], 'ml_dsa_public_key_bytes': len(pq_public),
            'ticket_payload_bytes': len(payload), 'registration_vbytes': receipt['vsize'], 'observations': states,
            'active_suffix_only_observer_matches': fresh.matched_deposits(),
            'scope': 'Fresh regtest keys. Funding scripts already link the ticket and target by HASH160. The new disclosure measured here is the full compressed public key. Retention describes a peer that received and saved the witness. The fixture measures neither propagation nor key recovery.'}


def main():
    daemon = shutil.which('bitcoind')
    cli = shutil.which('bitcoin-cli') or (str(Path(daemon).with_name('bitcoin-cli')) if daemon else None)
    check(daemon and cli and os.path.isfile(cli), 'bitcoind and bitcoin-cli are required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-ticket-disclosure-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        process = subprocess.Popen([daemon, *common, '-server=1', '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-fallbackfee=0.0001', '-printtoconsole=0'])

        def rpc(method, *args, wallet=None):
            flags = ['-rpcwallet=' + wallet] if wallet else []
            result = subprocess.run([cli, *common, '-rpcwait', '-rpcwaittimeout=30', *flags, method, *map(rpc_arg, args)], capture_output=True, text=True, timeout=90)
            if result.returncode:
                raise RuntimeError(method + ' failed: ' + result.stderr.strip())
            raw = result.stdout.strip()
            if not raw:
                return None
            try:
                return json.loads(raw)
            except ValueError:
                return raw

        try:
            result = exercise(rpc)
            print(json.dumps(result, indent=2))
            print('PASS active-chain enrollment and retained witness disclosure checked independently')
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


if __name__ == '__main__':
    main()
