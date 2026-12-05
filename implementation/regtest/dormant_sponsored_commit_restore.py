"""Measure wallet discovery and receipt recovery for two sponsored commitments."""
import argparse
from contextlib import contextmanager
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import platform
import secrets
import socket
import subprocess
import tempfile


VERIFY = 'python3 implementation/regtest/dormant_sponsored_commit_restore.py --output benchmarks/dormant_sponsored_commit_restore.json'
MARKER_SAT = 1000
SAT = Decimal(100_000_000)
LABEL = b'Sitoshi/dormant-sponsored-restore/fixture/v1\x00'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def btc(satoshis):
    return format(Decimal(satoshis) / SAT, '.8f')


def sats(value):
    amount = Decimal(str(value)) * SAT
    check(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def opening(nonce, signed_transfer):
    return sha(LABEL + nonce + bytes.fromhex(signed_transfer))


class RpcError(RuntimeError):
    pass


class Core:
    def __init__(self, datadir, port):
        self.common = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']

    def rpc(self, method, *params, wallet=None, wait=False):
        args = ['bitcoin-cli', *self.common]
        if wait:
            args.extend(['-rpcwait', '-rpcwaittimeout=60'])
        if wallet is not None:
            args.append(f'-rpcwallet={wallet}')
        args.append(method)
        args.extend(x if isinstance(x, str) else json.dumps(x) for x in params)
        p = subprocess.run(args, capture_output=True, text=True, timeout=120)
        if p.returncode:
            raise RpcError(f'{method}: {p.stderr.strip()}')
        raw = p.stdout.strip()
        if not raw:
            return None
        try:
            return json.loads(raw)
        except json.JSONDecodeError:
            return raw


@contextmanager
def regtest(directory):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    node = Core(directory, port)
    with (directory / 'process.log').open('w') as log:
        proc = subprocess.Popen(['bitcoind', *node.common, '-server=1', '-listen=0', '-networkactive=0', '-txindex=0', '-printtoconsole=1'], stdout=log, stderr=subprocess.STDOUT)
        try:
            info = node.rpc('getblockchaininfo', wait=True)
            check(info['chain'] == 'regtest' and info['blocks'] == 0, 'fresh regtest required')
            yield node
        finally:
            if proc.poll() is None:
                try:
                    node.rpc('stop')
                finally:
                    try:
                        proc.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def prevout(txid, vout):
    return {'txid': txid, 'vout': vout}


def signed(node, wallet, raw):
    result = node.rpc('signrawtransactionwithwallet', raw, wallet=wallet)
    check(result['complete'], f'incomplete signature from {wallet}')
    return result['hex']


def mine_commit(node, source, sponsor_address, digest, marker):
    outputs = [{'data': digest}]
    if marker is not None:
        outputs.append({marker: btc(MARKER_SAT)})
    coin = prevout(source['txid'], source['vout'])
    skeleton = node.rpc('createrawtransaction', [coin], outputs)
    options = {'add_inputs': False, 'fee_rate': 2, 'change_type': 'bech32m'}
    funded = node.rpc('fundrawtransaction', skeleton, options, wallet='sponsor')
    raw = signed(node, 'sponsor', funded['hex'])
    txid = node.rpc('sendrawtransaction', raw)
    block = node.rpc('generatetoaddress', 1, sponsor_address)[0]
    mined = node.rpc('getrawtransaction', txid, True, block)
    check(mined['hex'] == raw, 'mined transaction differs from signed bytes')
    check([prevout(i['txid'], i['vout']) for i in mined['vin']] == [coin], 'unexpected sponsor input')
    spks = [v['scriptPubKey'] for v in mined['vout']]
    check(sum(s['hex'] == '6a20' + digest for s in spks) == 1, 'wrong commitment output')
    check(len(spks) == len(outputs) + 1, 'expected exactly one change output')
    change = spks[funded['changepos']]
    check(change['type'] == 'witness_v1_taproot' and node.rpc('getaddressinfo', change['address'], wallet='sponsor')['ismine'], 'unexpected change script or owner')
    fee = sats(source['amount']) - sum(sats(v['value']) for v in mined['vout'])
    check(fee == sats(funded['fee']) and fee > 0, 'fee mismatch')
    proof = node.rpc('gettxoutproof', [txid], block)
    return {'txid': txid, 'block': block, 'raw': raw, 'proof': proof, 'weight_wu': mined['weight'], 'vsize': mined['vsize'], 'fee_sat': fee, 'transaction_bytes': len(bytes.fromhex(raw)), 'inclusion_proof_bytes': len(bytes.fromhex(proof))}


def receipt_matches(node, raw, proof, nonce, transfer):
    tx = node.rpc('decoderawtransaction', raw)
    if node.rpc('verifytxoutproof', proof) != [tx['txid']]:
        return False
    target = '6a20' + opening(nonce, transfer)
    return sum(v['scriptPubKey']['hex'] == target for v in tx['vout']) == 1


def wallet_lookup(node, txid):
    try:
        return node.rpc('gettransaction', txid, wallet='restored')
    except RpcError as e:
        if 'error code: -5\n' in str(e) and 'Invalid or non-wallet transaction id' in str(e):
            return None
        raise


def experiment(node, backup):
    rpc = node.rpc
    for wallet in ('owner', 'sponsor'):
        rpc('createwallet', wallet)
    dormant = rpc('getnewaddress', '', 'bech32', wallet='owner')
    marker = rpc('getnewaddress', '', 'bech32', wallet='owner')
    check(dormant != marker, 'marker address reused')
    miner = rpc('getnewaddress', '', 'bech32m', wallet='sponsor')
    destination = rpc('getnewaddress', '', 'bech32m', wallet='owner')
    rpc('backupwallet', str(backup), wallet='owner')
    first = rpc('generatetoaddress', 1, dormant)[0]
    rpc('generatetoaddress', 103, miner)
    coinbase = rpc('getblock', first, 2)['tx'][0]
    owner_output, = [v for v in coinbase['vout'] if v['scriptPubKey'].get('address') == dormant]
    owner_coin = prevout(coinbase['txid'], owner_output['n'])
    unsigned = rpc('createrawtransaction', [owner_coin], [{destination: btc(sats(owner_output['value']) - 1000)}])
    transfer = signed(node, 'owner', unsigned)
    rpc('unloadwallet', 'owner')
    sponsor_coins = sorted(rpc('listunspent', 101, 9999999, [miner], wallet='sponsor'), key=lambda c: (c['txid'], c['vout']))
    check(len(sponsor_coins) >= 2 and sponsor_coins[0]['amount'] == sponsor_coins[1]['amount'], 'need equal mature sponsor coins')
    nonce = secrets.token_bytes(32)
    digest = opening(nonce, transfer)
    plain = mine_commit(node, sponsor_coins[0], miner, digest, None)
    marked = mine_commit(node, sponsor_coins[1], miner, digest, marker)
    rpc('restorewallet', 'restored', str(backup))
    restored_coin = rpc('gettransaction', owner_coin['txid'], wallet='restored')
    check(restored_coin['blockhash'] == first, 'backup failed to rediscover the original coin')
    check(wallet_lookup(node, plain['txid']) is None, 'plain commitment unexpectedly in restored wallet history')
    recovered = wallet_lookup(node, marked['txid'])
    check(recovered is not None and recovered['blockhash'] == marked['block'] and recovered['hex'] == marked['raw'], 'marked commitment missing from restored wallet')
    received = [d for d in recovered['details'] if d['category'] == 'receive' and d.get('address') == marker]
    check(len(received) == 1 and sats(received[0]['amount']) == MARKER_SAT, 'unexpected recovered marker payment')
    marker_utxo = rpc('gettxout', marked['txid'], received[0]['vout'])
    check(marker_utxo and sats(marker_utxo['value']) == MARKER_SAT, 'missing unspent marker')
    live_coin = rpc('gettxout', owner_coin['txid'], owner_coin['vout'])
    check(live_coin and sats(live_coin['value']) == sats(owner_output['value']), 'dormant coin changed')
    check(rpc('testmempoolaccept', [transfer])[0]['allowed'], 'original signed transfer no longer admissible')
    bad_nonce = bytes([nonce[0] ^ 1]) + nonce[1:]
    rows = {}
    for name, record, other in [('plain', plain, marked), ('marked', marked, plain)]:
        accepted = receipt_matches(node, record['raw'], record['proof'], nonce, transfer)
        exchanged = receipt_matches(node, record['raw'], other['proof'], nonce, transfer)
        changed = receipt_matches(node, record['raw'], record['proof'], bad_nonce, transfer)
        check(accepted and not exchanged and not changed, f'{name} receipt controls failed')
        rows[name] = {k: v for k, v in record.items() if k not in ('raw', 'proof')}
        rows[name].update(wallet_discovered=wallet_lookup(node, record['txid']) is not None, receipt_verified=accepted, exchanged_proof_accepted=exchanged, changed_nonce_accepted=changed)
    delta = {k: marked[k] - plain[k] for k in ('weight_wu', 'vsize', 'fee_sat', 'transaction_bytes')}
    marker_script = bytes.fromhex(marker_utxo['scriptPubKey']['hex'])
    check(len(marker_script) == 22, 'expected native P2WPKH marker')
    check(delta['weight_wu'] == 4 * (8 + 1 + len(marker_script)), 'weight difference exceeds or omits the marker output')
    return {'schema': 'sitoshi/dormant-sponsored-commit-restore/1', 'result': 'PASS', 'core': rpc('getnetworkinfo')['subversion'], 'machine': platform.machine(), 'source_sha256': sha(Path(__file__).read_bytes()), 'verify_cmd': VERIFY, 'transactions': rows, 'marked_minus_plain': delta, 'marker_value_sat': MARKER_SAT, 'signed_transfer_bytes': len(bytes.fromhex(transfer)), 'opening_nonce_bytes': len(nonce), 'commitment_digest': digest, 'dormant_coin_unspent': True, 'original_transfer_mempool_eligible': True, 'scope': 'One full-history descriptor-wallet restore on fresh regtest. Both transactions commit to the same salted signed transfer and use separate equal-value Taproot sponsor inputs. The marker requires a fresh owner address, adds a spendable UTXO and links that address to the commitment. Receipt verification uses Bitcoin Core active-chain membership, the saved sponsor transaction, nonce and signed transfer. The test covers wallet discovery and inclusion only. CR-R4 priority, historical key exposure and quantum-era authorization remain open for never-enrolled wallets.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-dormant-restore-') as tmp:
        directory = Path(tmp) / 'node'
        directory.mkdir()
        with regtest(directory) as node:
            result = experiment(node, Path(tmp) / 'owner-before-funding.dat')
    data = json.dumps(result, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=args.output.parent, delete=False) as f:
            f.write(data)
            name = f.name
        os.replace(name, args.output)
    print(data, end='')


if __name__ == '__main__':
    main()
