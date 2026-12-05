"""Measure local Core 28 package admission and mining for an offline recovery owner."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal


COIN = 100_000_000
PRINCIPAL = 1_000_000
TARGET = 6
VERIFY = 'python3 implementation/regtest/dormant_recovery_package_fee_floor.py --output benchmarks/dormant_recovery_package_fee_floor.json'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def btc(sats):
    return f'{Decimal(sats) / COIN:.8f}'


def sats(value):
    units = Decimal(str(value)) * COIN
    check(units == units.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(units)


def binary(env_name, name):
    path = os.environ.get(env_name) or shutil.which(name)
    if not path:
        raise RuntimeError(f'{name} missing from PATH, set {env_name}')
    return path


class Node:
    def __init__(self, directory):
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        common = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        self.cli = [binary('BITCOIN_CLI', 'bitcoin-cli'), *common, '-rpcclienttimeout=90']
        self.proc = subprocess.Popen([
            binary('BITCOIND', 'bitcoind'), *common, '-server=1', '-listen=0',
            '-networkactive=0', '-printtoconsole=0', '-daemon=0',
            '-minrelaytxfee=0.00001000', '-blockmintxfee=0.00005000',
            '-fallbackfee=0.00008000',
        ])

    def rpc(self, method, *args, wallet=None, wait=False):
        cmd = self.cli.copy()
        if wait:
            cmd.extend(['-rpcwait', '-rpcwaittimeout=45'])
        if wallet:
            cmd.append(f'-rpcwallet={wallet}')
        cmd.append(method)
        cmd.extend(arg if isinstance(arg, str) else json.dumps(arg) for arg in args)
        result = subprocess.run(cmd, capture_output=True, text=True, timeout=105)
        check(result.returncode == 0, f'{method} failed: {result.stderr.strip()}')
        output = result.stdout.strip()
        try:
            return json.loads(output)
        except ValueError:
            return output

    def close(self):
        try:
            if self.proc.poll() is None:
                self.proc.terminate()
            self.proc.wait(timeout=30)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()


def address(node, wallet):
    return node.rpc('getnewaddress', '', 'bech32m', wallet=wallet)


def signed_payment(node, wallet, coin, destination, fee, version):
    spend = {'txid': coin['txid'], 'vout': coin['vout'], 'sequence': 4294967293}
    raw = node.rpc('createrawtransaction', [spend], [{destination: btc(coin['sat'] - fee)}])
    raw = version.to_bytes(4, 'little').hex() + raw[8:]
    prev = {'txid': coin['txid'], 'vout': coin['vout'], 'scriptPubKey': coin['script'], 'amount': btc(coin['sat'])}
    signed = node.rpc('signrawtransactionwithwallet', raw, [prev], wallet=wallet)
    check(signed['complete'], f'{wallet} failed to sign: {signed.get("errors")}')
    tx = node.rpc('decoderawtransaction', signed['hex'])
    check(tx['version'] == version and len(tx['vin']) == len(tx['vout']) == 1, 'payment shape changed')
    vin, out = tx['vin'][0], tx['vout'][0]
    check((vin['txid'], vin['vout']) == (coin['txid'], coin['vout']), 'incorrect prevout')
    check(len(vin['txinwitness']) == 1 and len(bytes.fromhex(vin['txinwitness'][0])) == 64, 'expected default Taproot key-path signature')
    check(out['scriptPubKey']['address'] == destination and out['scriptPubKey']['type'] == 'witness_v1_taproot', 'destination mismatch')
    paid = coin['sat'] - sats(out['value'])
    check(paid == fee, 'decoded transaction fee mismatch')
    return signed['hex'], tx, paid


def output_coin(tx, out):
    return {'txid': tx['txid'], 'vout': out['n'], 'script': out['scriptPubKey']['hex'], 'sat': sats(out['value'])}


def run(node):
    net = node.rpc('getnetworkinfo', wait=True)
    chain = node.rpc('getblockchaininfo')
    check(chain['chain'] == 'regtest' and net['version'] // 10000 == 28, 'requires Bitcoin Core 28 regtest')
    pool = node.rpc('getmempoolinfo')
    check(sats(pool['minrelaytxfee']) == sats(pool['mempoolminfee']) == 1000, 'requires a fresh 1 sat/vB relay floor')
    for wallet in ('miner', 'owner', 'recipient'):
        node.rpc('createwallet', wallet)
    mining_address = address(node, 'miner')
    node.rpc('generatetoaddress', 101, mining_address)
    fixtures = [(v, f, address(node, 'owner')) for v in (2, 3) for f in (0, 200)]
    funding = node.rpc('sendmany', '', {a: btc(PRINCIPAL) for _, _, a in fixtures}, wallet='miner')
    funding_block = node.rpc('generatetoaddress', 1, mining_address)[0]
    funded = node.rpc('getrawtransaction', funding, True, funding_block)
    parents = []
    for version, fee, source in fixtures:
        script = node.rpc('getaddressinfo', source, wallet='owner')['scriptPubKey']
        matches = [o for o in funded['vout'] if o['scriptPubKey']['hex'] == script and sats(o['value']) == PRINCIPAL]
        check(len(matches) == 1, f'missing unique funding output for v{version}, fee {fee}')
        coin = output_coin(funded, matches[0])
        utxo = node.rpc('gettxout', funding, coin['vout'])
        check(utxo and utxo['scriptPubKey']['hex'] == script and sats(utxo['value']) == PRINCIPAL, 'funding UTXO mismatch')
        raw, tx, paid = signed_payment(node, 'owner', coin, address(node, 'recipient'), fee, version)
        parents.append((version, paid, raw, tx))
    node.rpc('unloadwallet', 'owner')
    check('owner' not in node.rpc('listwallets') and not node.rpc('getrawmempool'), 'offline fixture setup failed')

    rows = []
    for version, parent_fee, raw_parent, parent in parents:
        coin = output_coin(parent, parent['vout'][0])
        destination = address(node, 'recipient')
        _, sizing_child, _ = signed_payment(node, 'recipient', coin, destination, 0, version)
        required = TARGET * (parent['vsize'] + sizing_child['vsize']) - parent_fee
        child_hex, child, child_fee = signed_payment(node, 'recipient', coin, destination, required, version)
        size = parent['vsize'] + child['vsize']
        check(parent_fee + child_fee == TARGET * size, 'final signed package missed fee target')
        standalone = node.rpc('testmempoolaccept', [raw_parent])[0]
        check(standalone['allowed'] == (parent_fee == 200), f'unexpected standalone result: {standalone}')
        if not standalone['allowed']:
            check('fee' in str(standalone.get('reject-reason', '')).lower(), f'non-fee standalone refusal: {standalone}')
        before = set(node.rpc('getrawmempool'))
        submission = node.rpc('submitpackage', [raw_parent, child_hex])
        added = set(node.rpc('getrawmempool')) - before
        pair = {parent['txid'], child['txid']}
        admitted = submission['package_msg'] == 'success'
        check(added == (pair if admitted else set()), f'inconsistent or partial admission: {submission}')
        if parent_fee == 200:
            check(admitted, f'positive control failed: {submission}')
        if not admitted:
            check('fee' in json.dumps(submission).lower().replace('feerate', 'rate') or any('fee' in str(r.get('error', '')).lower() for r in submission.get('tx-results', {}).values()), f'unexplained package refusal: {submission}')
        rows.append({'version': version, 'parent_txid': parent['txid'], 'child_txid': child['txid'],
                     'parent_fee_sat': parent_fee, 'child_fee_sat': child_fee, 'package_fee_sat': parent_fee + child_fee,
                     'parent_vsize': parent['vsize'], 'child_vsize': child['vsize'], 'recipient_final_output_sat': sats(child['vout'][0]['value']),
                     'parent_alone': standalone, 'submitpackage': submission, 'pair_entered_mempool': admitted})

    block_hash = node.rpc('generatetoaddress', 1, mining_address)[0]
    block = node.rpc('getblock', block_hash, 1)
    expected = []
    for row in rows:
        parent, child = row['parent_txid'], row['child_txid']
        positions = [block['tx'].index(t) if t in block['tx'] else None for t in (parent, child)]
        if row['pair_entered_mempool']:
            check(None not in positions and positions[0] < positions[1], 'admitted package missing or misordered in block')
            final_coin = node.rpc('gettxout', child, 0)
            check(final_coin and sats(final_coin['value']) == row['recipient_final_output_sat'], 'recipient final UTXO mismatch')
            expected.extend([parent, child])
        else:
            check(positions == [None, None], 'refused package appeared in block')
        row['mined_positions_parent_child'] = positions
    check(set(block['tx'][1:]) == set(expected) and not node.rpc('getrawmempool'), 'unexpected final block or mempool contents')
    return {'schema': 'sitoshi/recovery-package-fee-floor/1', 'result': 'PASS', 'core': net['subversion'],
            'core_version': net['version'], 'owner_unloaded_before_child_signing': True,
            'relay_floor_sat_kvB': sats(pool['minrelaytxfee']), 'mining_floor_sat_kvB': 5000, 'target_sat_vB': TARGET,
            'funding_txid': funding, 'funding_block': funding_block, 'mined_block': block_hash, 'mined_height': block['height'],
            'zero_fee_parent_versions_mined': [r['version'] for r in rows if r['parent_fee_sat'] == 0 and r['pair_entered_mempool']],
            'rows': rows, 'scope': 'Local submitpackage and block assembly on a fresh Core 28 regtest node. Each parent and its child use the same version and spend standard Taproot key-path outputs. Peer propagation, PQ recipient signing and CR-F opening authorization require separate evidence.',
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-package-floor-') as directory:
        node = Node(directory)
        try:
            report = run(node)
        finally:
            node.close()
    data = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as tmp:
            temp_path = Path(tmp.name)
        try:
            temp_path.write_text(data, encoding='utf-8')
            temp_path.replace(args.output)
        finally:
            temp_path.unlink(missing_ok=True)
    print(data, end='')


if __name__ == '__main__':
    main()
