import argparse
import hashlib
import json
import os
import platform
import secrets
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path


SOURCE = Path(__file__).resolve()
REL = 'implementation/regtest/dormant_commit_funding_source.py'
DATASET = 'benchmarks/dormant_commit_funding_source.json'
VERIFY = f'python3 {REL} --output {DATASET}'
SAT = Decimal(100_000_000)
FORMATS = [('p2pkh', 'legacy'), ('p2wpkh', 'bech32'), ('p2sh_p2wpkh', 'p2sh-segwit')]


def check(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def satoshis(value):
    scaled = Decimal(str(value)) * SAT
    check(scaled == scaled.to_integral_value(), 'fractional satoshi')
    return int(scaled)


def arg(value):
    if isinstance(value, str):
        return value
    return json.dumps(value, separators=(',', ':'))


class RpcFailure(Exception):
    pass


class Node:
    def __init__(self, datadir):
        daemon = shutil.which('bitcoind')
        cli = shutil.which('bitcoin-cli')
        check(daemon and cli, 'bitcoind and bitcoin-cli must be on PATH')
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        self.cli = [cli, *common, '-rpcconnect=127.0.0.1', '-rpcwait', '-rpcwaittimeout=20']
        self.process = subprocess.Popen([daemon, *common, '-listen=0', '-connect=0', '-discover=0', '-server=1', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def call(self, method, *params, wallet=None):
        select = [f'-rpcwallet={wallet}'] if wallet else []
        result = subprocess.run([*self.cli, *select, method, *map(arg, params)], capture_output=True, text=True, timeout=45)
        if result.returncode:
            raise RpcFailure(f'{method}: {result.stderr.strip()}')
        raw = result.stdout.strip()
        if not raw or raw == 'null':
            return None
        if raw[0] in '[{' or raw in ('true', 'false'):
            return json.loads(raw, parse_float=Decimal)
        return raw

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=30)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def outpoint(txin):
    return {'txid': txin['txid'], 'vout': txin['vout']}


def reveals_key(decoded, pubkey):
    # These fixtures have standard single-key satisfactions. Match entire stack items.
    return any(pubkey in vin.get('txinwitness', []) or pubkey in vin['scriptSig']['asm'].split() for vin in decoded['vin'])


def checked_signature(node, wallet, raw):
    signed = node.call('signrawtransactionwithwallet', raw, wallet=wallet)
    check(signed['complete'], f'{wallet}: incomplete signature')
    acceptance, = node.call('testmempoolaccept', [signed['hex']])
    check(acceptance['allowed'], f'{wallet}: {acceptance}')
    return signed['hex'], node.call('decoderawtransaction', signed['hex'])


def commitment_candidate(node, wallet, template, marker_script, target, pubkey):
    funded = node.call('fundrawtransaction', template, {'fee_rate': 2, 'change_type': 'bech32'}, wallet=wallet)
    raw, tx = checked_signature(node, wallet, funded['hex'])
    check(sum(v['scriptPubKey']['hex'] == marker_script for v in tx['vout']) == 1, 'commitment missing or duplicated')
    inputs = [outpoint(v) for v in tx['vin']]
    input_sat = sum(satoshis(node.call('gettxout', p['txid'], p['vout'])['value']) for p in inputs)
    fee_sat = input_sat - sum(satoshis(v['value']) for v in tx['vout'])
    check(fee_sat == satoshis(funded['fee']) and fee_sat > 0, 'fee disagreement')
    return raw, {'txid': tx['txid'], 'inputs': inputs, 'uses_dormant_coin': target in inputs, 'owner_pubkey_in_unlocking_data': reveals_key(tx, pubkey), 'weight_wu': tx['weight'], 'vsize': tx['vsize'], 'fee_sat': fee_sat}


def confirm(node, raw, mining_address):
    txid = node.call('sendrawtransaction', raw)
    block, = node.call('generatetoaddress', 1, mining_address)
    tx = node.call('getrawtransaction', txid, True, block)
    check(tx['hex'] == raw and tx['blockhash'] == block, 'mined bytes or block mismatch')
    return block, tx


def fixture(node, wallet, address, miner_address):
    coins = node.call('listunspent', 1, wallet=wallet)
    check(len(coins) == 1 and coins[0]['address'] == address and coins[0]['spendable'], 'owner must have exactly one mature spendable coin')
    coin = coins[0]
    target = outpoint(coin)
    info = node.call('getaddressinfo', address, wallet=wallet)
    pubkey = info.get('pubkey') or info.get('embedded', {}).get('pubkey')
    check(pubkey and len(bytes.fromhex(pubkey)) == 33, 'expected a compressed owner public key')
    funding = node.call('gettxout', target['txid'], target['vout'])
    check(funding['coinbase'] and funding['confirmations'] > 100, 'immature funding fixture')
    check(funding['scriptPubKey']['hex'] == info['scriptPubKey'], 'funded script mismatch')
    keyhash = hashlib.new('ripemd160', hashlib.sha256(bytes.fromhex(pubkey)).digest()).hexdigest()
    redeem = '0014' + keyhash
    redeem_hash = hashlib.new('ripemd160', hashlib.sha256(bytes.fromhex(redeem)).digest()).hexdigest()
    scripts = {'p2pkh': '76a914' + keyhash + '88ac', 'p2wpkh': redeem, 'p2sh_p2wpkh': 'a914' + redeem_hash + '87'}
    check(info['scriptPubKey'] == scripts[wallet], 'script type or public key mismatch')

    destination = node.call('getnewaddress', '', 'bech32m', wallet=wallet)
    payment = format((Decimal(coin['amount']) * SAT - 2000) / SAT, '.8f')
    unsigned = node.call('createrawtransaction', [target], [{destination: payment}])
    transfer, decoded = checked_signature(node, wallet, unsigned)
    check(reveals_key(decoded, pubkey), 'positive control failed to find owner public key')
    nonce = secrets.token_bytes(32)
    marker = hashlib.sha256(b'Sitoshi/regtest/dormant-funding/v1\x00' + nonce + bytes.fromhex(transfer)).hexdigest()
    template = node.call('createrawtransaction', [], [{'data': marker}])
    marker_script = '6a20' + marker

    check(node.call('lockunspent', False, [target], wallet=wallet), 'owner coin lock failed')
    try:
        check(node.call('listlockunspent', wallet=wallet) == [target], 'locked outpoint mismatch')
        try:
            node.call('fundrawtransaction', template, {'fee_rate': 2, 'change_type': 'bech32'}, wallet=wallet)
        except RpcFailure as exc:
            funding_error = str(exc)
            check('insufficient funds' in funding_error.lower() or 'not enough' in funding_error.lower(), funding_error)
        else:
            raise RuntimeError('owner funded the commitment with its only coin excluded')
    finally:
        check(node.call('lockunspent', True, [target], wallet=wallet), 'owner coin unlock failed')

    _, owner = commitment_candidate(node, wallet, template, marker_script, target, pubkey)
    sponsored_raw, sponsor = commitment_candidate(node, 'sponsor', template, marker_script, target, pubkey)
    check(owner['inputs'] == [target] and owner['owner_pubkey_in_unlocking_data'], 'owner funding control failed')
    check(not sponsor['uses_dormant_coin'] and not sponsor['owner_pubkey_in_unlocking_data'], 'sponsored commitment used owner material')
    commit_block, mined_commit = confirm(node, sponsored_raw, miner_address)
    check(mined_commit['txid'] == sponsor['txid'] and not reveals_key(mined_commit, pubkey), 'sponsor inclusion mismatch')
    surviving = node.call('gettxout', target['txid'], target['vout'])
    check(surviving and surviving['scriptPubKey'] == funding['scriptPubKey'] and surviving['value'] == funding['value'], 'original coin changed')
    transfer_block, mined_transfer = confirm(node, transfer, miner_address)
    commit_header = node.call('getblockheader', commit_block)
    transfer_header = node.call('getblockheader', transfer_block)
    check(transfer_header['previousblockhash'] == commit_block and reveals_key(mined_transfer, pubkey), 'transfer ordering or public key mismatch')
    check(node.call('gettxout', target['txid'], target['vout']) is None, 'original coin still unspent')
    reopened = hashlib.sha256(b'Sitoshi/regtest/dormant-funding/v1\x00' + nonce + bytes.fromhex(mined_transfer['hex'])).hexdigest()
    check(any(v['scriptPubKey']['hex'] == '6a20' + reopened for v in mined_commit['vout']), 'mined bytes do not open marker')
    return {'script_type': wallet, 'dormant_outpoint': target, 'funding_script_hex': scripts[wallet], 'owner_pubkey_hex': pubkey, 'locked_owner_funding_error': funding_error, 'owner_funded_candidate': owner, 'sponsor_funded_mined': sponsor, 'commitment_digest_hex': marker, 'opening_nonce_hex': nonce.hex(), 'commitment_block': commit_block, 'commitment_height': commit_header['height'], 'transfer_block': transfer_block, 'transfer_height': transfer_header['height'], 'transfer_txid': mined_transfer['txid'], 'transfer_wtxid': mined_transfer['hash'], 'transfer_weight_wu': mined_transfer['weight'], 'dormant_coin_unspent_after_commit': True, 'mined_transfer_opens_commitment': True}


def run():
    with tempfile.TemporaryDirectory(prefix='sitoshi-dormant-funding-') as datadir:
        node = Node(datadir)
        try:
            check(node.call('getblockchaininfo')['chain'] == 'regtest', 'wrong chain')
            core = node.call('getnetworkinfo')['subversion']
            node.call('createwallet', 'sponsor')
            miner_address = node.call('getnewaddress', '', 'bech32', wallet='sponsor')
            owners = []
            for name, address_type in FORMATS:
                node.call('createwallet', name)
                address = node.call('getnewaddress', '', address_type, wallet=name)
                owners.append((name, address))
                node.call('generatetoaddress', 1, address)
            node.call('generatetoaddress', 110, miner_address)
            rows = [fixture(node, name, address, miner_address) for name, address in owners]
        finally:
            node.close()
    return {'schema': 'sitoshi/dormant-commit-funding-source/1', 'result': 'PASS', 'core': core, 'machine': platform.machine(), 'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(), 'verify_cmd': VERIFY, 'cases': rows, 'scope': 'Ordinary Core wallet coin selection and public-key disclosure on fresh regtest addresses. The OP_RETURN digest commits to a salted, signed fixture transfer. The owner-funded comparison passes mempool admission without broadcast. The sponsored path mines both transactions. CR-R4 consensus enforcement, sponsor availability, historical address exposure and quantum-era reveal safety require separate evidence.'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    result = run()
    payload = json.dumps(result, sort_keys=True, indent=2) + '\n'
    if args.output:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as tmp:
            tmp.write(payload)
        os.replace(tmp.name, args.output)
    print(payload, end='')


if __name__ == '__main__':
    main()
