"""Measure RBF and sender-change CPFP for two opt-in funding outputs on isolated Core regtest."""
import hashlib
import hmac
import json
import os
from pathlib import Path
import secrets
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'pq_funding_fee_bump_rediscovery.json'
COIN = 100_000_000
PAYMENT = 1_000_000
CHILD_FEE = 4_000


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sats(amount):
    scaled = Decimal(str(amount)) * COIN
    check(scaled == scaled.to_integral_value(), 'fractional satoshi in Core response')
    return int(scaled)


def btc(amount):
    return format(Decimal(amount) / COIN, '.8f')


def sha(data):
    return hashlib.sha256(data).digest()


def arg(value):
    return value if isinstance(value, str) else json.dumps(value, separators=(',', ':'))


class Node:
    def __init__(self, directory):
        self.directory = directory
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        self.common = ['-regtest', f'-datadir={directory}', f'-rpcport={self.port}']
        self.process = None

    def start(self, walletless=False):
        cmd = ['bitcoind', *self.common, '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-persistmempool=0', '-printtoconsole=0']
        if walletless:
            cmd.append('-disablewallet=1')
        self.process = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        info = self.rpc('getblockchaininfo')
        check(info['chain'] == 'regtest', 'expected private regtest chain')

    def rpc(self, method, *params, wallet=None, named=None):
        cmd = ['bitcoin-cli', *self.common, '-rpcwait', '-rpcwaittimeout=30', '-rpcclienttimeout=60']
        if wallet:
            cmd.append(f'-rpcwallet={wallet}')
        if named is not None:
            check(not params, 'mixed argument styles')
            cmd.extend(['-named', method, *[f'{key}={arg(value)}' for key, value in named.items()]])
        else:
            cmd.extend([method, *map(arg, params)])
        result = subprocess.run(cmd, capture_output=True, text=True, timeout=95)
        if result.returncode:
            raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
        reply = result.stdout.strip()
        try:
            return json.loads(reply, parse_float=Decimal)
        except json.JSONDecodeError:
            return reply

    def stop(self):
        if self.process is None:
            return
        try:
            if self.process.poll() is None:
                self.rpc('stop')
                self.process.wait(timeout=45)
        finally:
            if self.process.poll() is None:
                self.process.kill()
                self.process.wait()
            self.process = None


def policy_script(policy, opening_hash, public_key):
    digest = bytes.fromhex(opening_hash)
    key = bytes.fromhex(public_key)
    check(len(digest) == 32 and len(key) == 33 and key[0] in (2, 3), 'bad public policy record')
    hashlock = b'\xa8\x20' + digest + b'\x88'
    if policy == 'p2wsh':
        return hashlock + b'\x21' + key + b'\xac'
    check(policy == 'p2mr', 'unknown policy')
    return b'\x7e' + hashlock + b'\x20' + key[1:] + b'\xac'


def funding_script(record):
    script = policy_script(**record)
    if record['policy'] == 'p2wsh':
        return (b'\x00\x20' + sha(script)).hex()
    check(len(script) < 253, 'fixture needs a longer CompactSize')
    tag = sha(b'TapLeaf')
    leaf = sha(tag + tag + b'\xc0' + bytes([len(script)]) + script)
    return (b'\x52\x20' + leaf).hex()


def make_record(node, coin, policy, backup):
    address = node.rpc('getnewaddress', '', 'bech32', wallet='receiver')
    key = node.rpc('getaddressinfo', address, wallet='receiver')['pubkey']
    origin = bytes.fromhex(coin['txid'])[::-1] + coin['vout'].to_bytes(4, 'little')
    opening = hmac.digest(backup, b'Sitoshi/funding-fixture/v1\x00' + origin, 'sha256')
    return {'policy': policy, 'opening_hash': sha(opening).hex(), 'public_key': key}


def payment_and_change(tx, spk):
    matches = [out for out in tx['vout'] if out['scriptPubKey']['hex'] == spk]
    check(len(matches) == 1 and sats(matches[0]['value']) == PAYMENT, 'receiver output changed')
    other = [out for out in tx['vout'] if out['n'] != matches[0]['n']]
    check(len(other) == 1, 'expected one sender change output')
    return matches[0]['n'], other[0]


def receipt(node, txid):
    raw = node.rpc('getrawtransaction', txid)
    tx = node.rpc('decoderawtransaction', raw)
    entry = node.rpc('getmempoolentry', txid)
    check(tx['txid'] == txid and tx['vsize'] == entry['vsize'], 'mempool receipt mismatch')
    return tx, {'txid': txid, 'raw_hex': raw, 'weight_wu': tx['weight'], 'vsize': tx['vsize'], 'fee_sat': sats(entry['fees']['base'])}


def selected_input(tx, coin):
    check([(i['txid'], i['vout']) for i in tx['vin']] == [(coin['txid'], coin['vout'])], 'funding origin changed')


def run_case(node, coin, policy, method, backup, miner):
    record = make_record(node, coin, policy, backup)
    spk = funding_script(record)
    destination = node.rpc('decodescript', spk)['address']
    check(node.rpc('validateaddress', destination)['scriptPubKey'] == spk, 'funding address round trip failed')
    source = {'txid': coin['txid'], 'vout': coin['vout']}
    options = {'add_inputs': False, 'replaceable': True, 'fee_rate': 2, 'changePosition': 1}
    psbt = node.rpc('walletcreatefundedpsbt', [source], [{destination: btc(PAYMENT)}], 0, options, wallet='sender')['psbt']
    signed = node.rpc('walletprocesspsbt', psbt, wallet='sender')
    final = node.rpc('finalizepsbt', signed['psbt'])
    check(final['complete'], 'funding PSBT incomplete')
    parent_id = node.rpc('sendrawtransaction', final['hex'])
    original, parent = receipt(node, parent_id)
    selected_input(original, coin)
    pay_index, change = payment_and_change(original, spk)
    check(node.rpc('getaddressinfo', change['scriptPubKey']['address'], wallet='sender')['ismine'], 'unexpected change owner')
    check(sats(coin['amount']) == PAYMENT + sats(change['value']) + parent['fee_sat'], 'funding value mismatch')
    if method == 'rbf':
        bumped = node.rpc('bumpfee', parent_id, {'fee_rate': 12}, wallet='sender')
        new_id = bumped['txid']
        replacement, next_receipt = receipt(node, new_id)
        selected_input(replacement, coin)
        new_index, new_change = payment_and_change(replacement, spk)
        check(new_id != parent_id and parent_id not in node.rpc('getrawmempool'), 'original funding tx still live')
        check(next_receipt['fee_sat'] > parent['fee_sat'], 'replacement fee did not rise')
        check(sats(change['value']) - sats(new_change['value']) == next_receipt['fee_sat'] - parent['fee_sat'], 'fee delta did not come from change')
        expected_block_txs = [new_id]
        confirmed = [new_id, new_index]
        package = [next_receipt]
    else:
        spendable = sats(change['value']) - CHILD_FEE
        check(spendable > 0, 'insufficient change for child')
        child_dest = node.rpc('getnewaddress', '', 'bech32', wallet='sender')
        child = node.rpc('createrawtransaction', [{'txid': parent_id, 'vout': change['n']}], [{child_dest: btc(spendable)}])
        signed_child = node.rpc('signrawtransactionwithwallet', child, wallet='sender')
        check(signed_child['complete'], 'sender could not sign change spend')
        child_id = node.rpc('sendrawtransaction', signed_child['hex'])
        child_tx, next_receipt = receipt(node, child_id)
        selected_input(child_tx, {'txid': parent_id, 'vout': change['n']})
        check(node.rpc('getmempoolancestors', child_id) == [parent_id], 'child lacks expected parent')
        check(next_receipt['fee_sat'] == CHILD_FEE, 'child fee mismatch')
        expected_block_txs = [parent_id, child_id]
        confirmed = [parent_id, pay_index]
        package = [parent, next_receipt]
    check(set(node.rpc('getrawmempool')) == set(expected_block_txs), 'unexpected mempool contents')
    block_hash = node.rpc('generatetoaddress', 1, miner)[0]
    block = node.rpc('getblock', block_hash, 1)
    check(block['tx'][1:] == expected_block_txs, 'confirmation mismatch')
    return {'policy_record': record, 'policy_script_hex': policy_script(**record).hex(), 'funding_script_hex': spk,
            'fee_method': method, 'origin': source, 'original_payment': [parent_id, pay_index], 'confirmed_payment': confirmed,
            'original': parent, 'replacement_or_child': next_receipt, 'block_hash': block_hash,
            'mined_fee_sat': sum(item['fee_sat'] for item in package), 'mined_vsize': sum(item['vsize'] for item in package)}


def rediscover(node, public_records):
    # Only the public policies enter the scan. Expected txids are checked by the caller afterwards.
    descriptors = [node.rpc('getdescriptorinfo', f'raw({funding_script(record)})')['descriptor'] for record in public_records]
    scan = node.rpc('scantxoutset', 'start', descriptors)
    check(scan['success'], 'chainstate scan failed')
    hits = {}
    for output in scan['unspents']:
        script = output['scriptPubKey']
        check(script not in hits and sats(output['amount']) == PAYMENT, 'ambiguous or wrong-value payment')
        hits[script] = [output['txid'], output['vout']]
    return hits


def main():
    for executable in ('bitcoind', 'bitcoin-cli'):
        check(shutil.which(executable), f'missing {executable}')
    with tempfile.TemporaryDirectory(prefix='sitoshi-funding-') as directory:
        node = Node(directory)
        try:
            node.start()
            version = node.rpc('getnetworkinfo')['subversion']
            for wallet in ('sender', 'receiver'):
                node.rpc('createwallet', wallet)
            miner = node.rpc('getnewaddress', '', 'bech32', wallet='sender')
            node.rpc('generatetoaddress', 110, miner)
            coins = sorted(node.rpc('listunspent', 101, wallet='sender'), key=lambda c: (c['txid'], c['vout']))
            cases = [(p, m) for p in ('p2mr', 'p2wsh') for m in ('rbf', 'cpfp')]
            check(len(coins) >= len(cases), 'too few mature independent inputs')
            backup = secrets.token_bytes(32)
            rows = [run_case(node, coins[i], p, m, backup, miner) for i, (p, m) in enumerate(cases)]
            public_records = json.dumps([row['policy_record'] for row in rows])
            node.stop()
            node.start(walletless=True)
            hits = rediscover(node, json.loads(public_records))
            check(len(hits) == len(rows), 'missing recovered payment')
            for row in rows:
                recovered = hits[row['funding_script_hex']]
                check(recovered == row['confirmed_payment'], 'recovered wrong outpoint')
                check((recovered != row['original_payment']) == (row['fee_method'] == 'rbf'), 'unexpected outpoint continuity')
                row['walletless_scan_outpoint'] = recovered
        finally:
            node.stop()
    report = {'core': version, 'chain': 'regtest', 'payment_sat': PAYMENT, 'rows': rows,
              'scope': 'Funding, fee payment and confirmed UTXO rediscovery. P2MR uses a single 0xc0 CAT/hashlock/CHECKSIG leaf. P2WSH uses the T2779 payout script form with a fixture-specific opening derivation. Neither recipient output is spent. RBF targets 12 sat/vB and CPFP uses a fixed child fee; the methods do not target equal package rates.'}
    encoded = (json.dumps(report, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as tmp:
        tmp.write(encoded)
        name = tmp.name
    os.replace(name, DATASET)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': sha(encoded).hex(), 'core': version,
                      'cases': [{'policy': r['policy_record']['policy'], 'method': r['fee_method'], 'mined_fee_sat': r['mined_fee_sat'], 'mined_vsize': r['mined_vsize'], 'outpoint_preserved': r['original_payment'] == r['walletless_scan_outpoint']} for r in rows]}))


if __name__ == '__main__':
    main()
