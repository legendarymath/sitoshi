"""Measure grouped R5 funding receipts and verify a partial cohort spend on regtest."""
import hashlib
import json
import os
from pathlib import Path
import re
import socket
import subprocess
import tempfile
from decimal import Decimal


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_cohort_funding_proofs.json'
COIN = Decimal(100_000_000)
CAP = 10_280
SELECTED = (0, 2, 6)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sats(value):
    amount = Decimal(value) * COIN
    check(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


class RpcError(RuntimeError):
    def __init__(self, message):
        super().__init__(message.strip())
        match = re.search(r'error code:\s*(-?\d+)', message)
        self.code = int(match.group(1)) if match else None


class Node:
    def __init__(self, directory):
        with socket.socket() as port:
            port.bind(('127.0.0.1', 0))
            number = port.getsockname()[1]
        options = ['-regtest', f'-datadir={directory}', f'-rpcport={number}']
        self.cli = [os.environ.get('BITCOIN_CLI', 'bitcoin-cli'), *options, '-rpcclienttimeout=60']
        self.process = subprocess.Popen([
            os.environ.get('BITCOIND', 'bitcoind'), *options, '-server', '-listen=0',
            '-connect=0', '-dnsseed=0', '-discover=0', '-fallbackfee=0.0002',
            '-printtoconsole=0', '-daemon=0',
        ], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)

    def rpc(self, method, *args, wallet=None, wait=False):
        flags = ['-rpcwait', '-rpcwaittimeout=45'] if wait else []
        if wallet:
            flags.append(f'-rpcwallet={wallet}')
        params = [v if isinstance(v, str) else json.dumps(v) for v in args]
        result = subprocess.run([*self.cli, *flags, method, *params], capture_output=True,
                                text=True, timeout=90)
        if result.returncode:
            raise RpcError(result.stderr)
        raw = result.stdout.strip()
        if not raw:
            return None
        try:
            return json.loads(raw, parse_float=Decimal)
        except json.JSONDecodeError:
            return raw

    def close(self):
        if self.process.poll() is None:
            try:
                self.rpc('stop')
                self.process.wait(timeout=30)
            finally:
                if self.process.poll() is None:
                    self.process.kill()
                    self.process.wait()


def funding_block(node, mining_address, first):
    pending = []
    for index in range(first, first + 4):
        address = node.rpc('getnewaddress', '', 'bech32m', wallet='cohort')
        script = node.rpc('getaddressinfo', address, wallet='cohort')['scriptPubKey']
        txid = node.rpc('sendtoaddress', address, '0.01000000', wallet='miner')
        pending.append((index, txid, script))
    block = node.rpc('generatetoaddress', 1, mining_address)[0]
    roots = []
    for index, txid, script in pending:
        tx = node.rpc('getrawtransaction', txid, 1, block)
        matches = [v for v in tx['vout'] if v['scriptPubKey']['hex'] == script]
        check(len(matches) == 1, 'funding output ambiguous')
        out = matches[0]
        check(sats(out['value']) == 1_000_000, 'unexpected deposit amount')
        roots.append(dict(index=index, block=block, txid=txid, vout=out['n'],
                          script=script, amount_sat=sats(out['value'])))
    return block, roots


def funding_proof(node, roots):
    ids = [r['txid'] for r in roots]
    block = roots[0]['block']
    check(all(r['block'] == block for r in roots), 'proof crosses blocks')
    wire = node.rpc('gettxoutproof', ids, block)
    check(sorted(node.rpc('verifytxoutproof', wire)) == sorted(ids), 'proof membership')
    return {'block': block, 'txids': ids, 'bytes': len(bytes.fromhex(wire)), 'hex': wire}


def snapshot(node, roots, include_mempool=False):
    tip = node.rpc('getbestblockhash')
    live = []
    for r in roots:
        coin = node.rpc('gettxout', r['txid'], r['vout'], include_mempool)
        if coin is None:
            continue
        check(coin['bestblock'] == tip, 'mixed snapshot tips')
        check(sats(coin['value']) == r['amount_sat'], 'coin amount mismatch')
        check(coin['scriptPubKey']['hex'] == r['script'], 'coin script mismatch')
        live.append(r['index'])
    check(node.rpc('getbestblockhash') == tip, 'tip moved during snapshot')
    return {'tip': tip, 'live_indexes': live, 'include_mempool': include_mempool}


def run(node):
    network = node.rpc('getnetworkinfo', wait=True)
    check(node.rpc('getblockchaininfo')['chain'] == 'regtest', 'expected isolated regtest')
    for wallet in ('miner', 'cohort'):
        node.rpc('createwallet', wallet)
    miner = node.rpc('getnewaddress', '', 'bech32m', wallet='miner')
    node.rpc('generatetoaddress', 110, miner)
    block_a, first = funding_block(node, miner, 0)
    block_b, second = funding_block(node, miner, 4)
    roots = first + second
    check(len({r['txid'] for r in roots}) == 8, 'expected distinct funding transactions')
    grouped = [funding_proof(node, group) for group in (first, second)]
    singles = [funding_proof(node, [r]) for r in roots]
    views = {'enrolled': snapshot(node, roots)}
    check(views['enrolled']['live_indexes'] == list(range(8)), 'funded cohort incomplete')

    chosen = [roots[i] for i in SELECTED]
    untouched = [r['index'] for r in roots if r['index'] not in SELECTED]
    share, remainder = divmod(CAP, len(roots))
    check(remainder == 0, 'fixture requires equal root shares')
    fee = len(chosen) * share
    destination = node.rpc('getnewaddress', '', 'bech32m', wallet='miner')
    value = sum(r['amount_sat'] for r in chosen) - fee
    inputs = [{'txid': r['txid'], 'vout': r['vout']} for r in chosen]
    raw = node.rpc('createrawtransaction', inputs, [{destination: format(Decimal(value) / COIN, '.8f')}])
    signed = node.rpc('signrawtransactionwithwallet', raw, wallet='cohort')
    check(signed['complete'], 'Taproot funding signatures incomplete')
    admission = node.rpc('testmempoolaccept', [signed['hex']])[0]
    check(admission['allowed'], f'admission failed: {admission}')
    txid = node.rpc('sendrawtransaction', signed['hex'])
    views['pending_chain_only'] = snapshot(node, roots)
    views['pending_with_mempool'] = snapshot(node, roots, True)
    check(views['pending_chain_only']['live_indexes'] == list(range(8)), 'unexpected chain spend')
    check(views['pending_with_mempool']['live_indexes'] == untouched, 'mempool spend mismatch')

    spend_block = node.rpc('generatetoaddress', 1, miner)[0]
    tx = next(t for t in node.rpc('getblock', spend_block, 3)['tx'] if t['txid'] == txid)
    check(len(tx['vin']) == len(chosen) and len(tx['vout']) == 1, 'confirmed transaction shape')
    spent = []
    for vin, r in zip(tx['vin'], chosen):
        prev = vin['prevout']
        check((vin['txid'], vin['vout']) == (r['txid'], r['vout']), 'confirmed outpoint mismatch')
        check(prev['scriptPubKey']['hex'] == r['script'], 'confirmed prevout script mismatch')
        amount = sats(prev['value'])
        check(amount == r['amount_sat'], 'confirmed prevout amount mismatch')
        spent.append(amount)
    actual_fee = sum(spent) - sum(sats(v['value']) for v in tx['vout'])
    check(actual_fee == sats(tx['fee']) == fee, 'fee differs from reviewed subset allowance')
    views['settled'] = snapshot(node, roots)
    check(views['settled']['live_indexes'] == untouched, 'settled subset mismatch')
    for p in grouped:
        check(sorted(node.rpc('verifytxoutproof', p['hex'])) == sorted(p['txids']),
              'funding proof changed after a spend')

    node.rpc('invalidateblock', block_b)
    views['disconnected'] = snapshot(node, roots)
    check(views['disconnected']['tip'] == block_a, 'unexpected rollback tip')
    check(views['disconnected']['live_indexes'] == list(range(4)), 'wrong deposits after rollback')
    check(sorted(node.rpc('verifytxoutproof', grouped[0]['hex'])) == sorted(grouped[0]['txids']),
          'first funding block lost membership')
    try:
        node.rpc('verifytxoutproof', grouped[1]['hex'])
    except RpcError as error:
        check(error.code == -5 and 'not found in chain' in str(error).lower(), 'unexpected proof error')
        inactive_error = str(error)
    else:
        raise ValueError('Core accepted the disconnected funding proof')
    node.rpc('reconsiderblock', block_b)
    views['reconnected'] = snapshot(node, roots)
    check(views['reconnected'] == views['settled'], 'reconnected view differs from settled view')
    check(sorted(node.rpc('verifytxoutproof', grouped[1]['hex'])) == sorted(grouped[1]['txids']),
          'reconnected funding proof failed')

    individual_bytes = sum(p['bytes'] for p in singles)
    grouped_bytes = sum(p['bytes'] for p in grouped)
    return {'schema': 'sitoshi/cohort-funding-proofs/1', 'core_version': network['version'],
            'core_subversion': network['subversion'], 'roots': roots, 'views': views,
            'grouped_proofs': grouped, 'individual_proof_bytes': [p['bytes'] for p in singles],
            'individual_bytes': individual_bytes, 'grouped_bytes': grouped_bytes,
            'proof_bytes_saved': individual_bytes - grouped_bytes, 'inactive_proof_error': inactive_error,
            'selected_indexes': list(SELECTED), 'cap_sat': CAP, 'confirmed_fee_sat': actual_fee,
            'untouched_share_sat': len(untouched) * share, 'spend_txid': txid,
            'spend_block': spend_block, 'spend_weight_wu': tx['weight'], 'spend_vsize': tx['vsize'],
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope': 'Unmodified Core Taproot spend and node-reported UTXO views. Proof sizes cover serialized Merkle proofs alone. The equal-share fixture exercises Core input authentication. R5 device enrollment, ML-DSA signing, and independent offline verification of chain state remain separate.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-cohort-proofs-') as directory:
        node = Node(directory)
        try:
            result = run(node)
        finally:
            node.close()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        json.dump(result, out, sort_keys=True, indent=2)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)),
                      'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(),
                      **{k: result[k] for k in ('core_version', 'individual_bytes', 'grouped_bytes',
                                                'proof_bytes_saved', 'confirmed_fee_sat', 'spend_weight_wu',
                                                'untouched_share_sat', 'views')}}))


if __name__ == '__main__':
    main()
