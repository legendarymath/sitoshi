"""Measure confirmed compressed-key disclosures in a private Bitcoin Core regtest fixture.

The denominator is a fixed cohort of P2PKH and native P2WPKH outpoints. The
observer uses confirmed transaction data. Wallet descriptors are used only to
build the fixture. The two supported disclosure encodings are the ordinary
compressed-key spends produced by Bitcoin Core's wallet for these templates.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile
from decimal import Decimal


COIN = 100_000_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def key_hash(script):
    if len(script) == 25 and script[:3] == bytes.fromhex('76a914') and script[-2:] == bytes.fromhex('88ac'):
        return script[3:-2]
    if len(script) == 22 and script[:2] == bytes.fromhex('0014'):
        return script[2:]
    return None


def disclosed_hash(txin, prev_script):
    script_sig = bytes.fromhex(txin['scriptSig']['hex'])
    witness = txin.get('txinwitness', [])
    if prev_script[0] == 0:
        require(not script_sig and len(witness) == 2, 'unexpected native witness')
        pub = bytes.fromhex(witness[1])
    else:
        require(not witness and bool(script_sig), 'missing legacy scriptSig')
        offset = 1 + script_sig[0]
        require(1 < offset <= 76 and script_sig[offset:offset + 1] == b'\x21', 'unexpected legacy key push')
        pub = script_sig[offset + 1:]
    require(len(pub) == 33 and pub[0] in (2, 3), 'expected a compressed public key')
    digest = hashlib.new('ripemd160', hashlib.sha256(pub).digest()).digest()
    require(digest == key_hash(prev_script), 'disclosed key does not match the spent output')
    return digest


class Observer:
    def __init__(self, scripts):
        self.scripts = set(scripts)
        self.live = {}
        self.reveals = {}

    def block(self, block):
        for tx in block['tx']:
            for vin, txin in enumerate(tx['vin']):
                if 'coinbase' in txin:
                    continue
                prev = (txin['txid'], txin['vout'])
                script = self.live.pop(prev, None)
                if script is not None:
                    digest = disclosed_hash(txin, script)
                    self.reveals.setdefault(digest, {
                        'height': block['height'], 'block_hash': block['hash'],
                        'txid': tx['txid'], 'vin': vin, 'spent_txid': prev[0],
                        'spent_vout': prev[1], 'carrier': 'witness' if script[0] == 0 else 'scriptSig',
                    })
            for out in tx['vout']:
                script = bytes.fromhex(out['scriptPubKey']['hex'])
                if script in self.scripts:
                    self.live[tx['txid'], out['n']] = script


def run_fixture(rpc):
    require(rpc('getblockchaininfo')['chain'] == 'regtest', 'private regtest required')
    require(rpc('getblockcount') == 0, 'fixture requires a new chain')
    for wallet in ('miner', 'signer'):
        rpc('createwallet', wallet)
    mine_to = rpc('getnewaddress', '', 'bech32', wallet='miner')
    addresses, scripts, origins = {}, {}, {}
    for role, origin_type in [('legacy', 'legacy'), ('native', 'bech32'), ('control', 'legacy')]:
        origin = rpc('getnewaddress', '', origin_type, wallet='signer')
        pub = rpc('getaddressinfo', origin, wallet='signer')['pubkey']
        origins[role] = origin
        for template in ('pkh', 'wpkh'):
            label = f'{role}/{template}'
            descriptor = rpc('getdescriptorinfo', f'{template}({pub})')['descriptor']
            addr, = rpc('deriveaddresses', descriptor)
            addresses[label] = addr
            script = bytes.fromhex(rpc('validateaddress', addr)['scriptPubKey'])
            require(key_hash(script) is not None, 'unexpected cohort script')
            scripts[label] = script
        require(origin in (addresses[f'{role}/pkh'], addresses[f'{role}/wpkh']), 'origin address mismatch')
    require(len(set(scripts.values())) == 6, 'expected six distinct cohort scripts')
    observer = Observer(scripts.values())
    observer.block(rpc('getblock', rpc('getblockhash', 0), 2))

    def mine(n=1):
        for block_hash in rpc('generatetoaddress', n, mine_to):
            block = rpc('getblock', block_hash, 2)
            observer.block(block)
        return block

    def pay(amounts):
        txid = rpc('sendmany', '', amounts, wallet='miner')
        block = mine()
        tx, = [t for t in block['tx'] if t['txid'] == txid]
        return {bytes.fromhex(o['scriptPubKey']['hex']): (txid, o['n']) for o in tx['vout']}

    mine(101)
    funding = pay({addr: 1 for addr in addresses.values()})
    probes = {label: funding[script] for label, script in scripts.items()}
    siblings = pay({addr: 1 for addr in origins.values()})
    source_labels = {'legacy': 'legacy/pkh', 'native': 'native/wpkh', 'control': 'control/pkh'}
    for label in source_labels.values():
        require(siblings[scripts[label]] != probes[label], 'repeat receipt must have a distinct outpoint')
    snapshots = []

    def snapshot(stage, expected):
        tip = rpc('getbestblockhash')
        exposed = []
        total = 0
        exposed_value = 0
        for label, point in probes.items():
            utxo = rpc('gettxout', *point, False)
            script = scripts[label]
            require(utxo and utxo['bestblock'] == tip, f'{label} missing at checkpoint')
            require(bytes.fromhex(utxo['scriptPubKey']['hex']) == observer.live[point] == script,
                    f'Core and replay disagree on {label}')
            sats = utxo['value'] * COIN
            require(sats == COIN, f'{label} value changed')
            total += int(sats)
            if key_hash(script) in observer.reveals:
                exposed.append(label)
                exposed_value += int(sats)
        require(set(exposed) == expected, f'{stage}: unexpected exposure set {exposed}')
        snapshots.append({'stage': stage, 'height': rpc('getblockcount'), 'block_hash': tip,
                          'unspent_count': len(probes), 'unspent_sat': total,
                          'disclosed_key_count_in_cohort': len(observer.reveals),
                          'exposed_outpoint_count': len(exposed), 'exposed_sat': exposed_value,
                          'exposed_labels': sorted(exposed)})

    expected = set()
    snapshot('after_repeat_receipts', expected)
    for role, carrier in [('legacy', 'scriptSig'), ('native', 'witness')]:
        source = scripts[source_labels[role]]
        txid, vout = siblings[source]
        dest = rpc('getnewaddress', '', 'bech32', wallet='miner')
        raw = rpc('createrawtransaction', [{'txid': txid, 'vout': vout}], {dest: 0.9999})
        signed = rpc('signrawtransactionwithwallet', raw, wallet='signer')
        require(signed['complete'], 'fixture wallet could not sign the selected output')
        spend = rpc('sendrawtransaction', signed['hex'])
        mine()
        event = observer.reveals[key_hash(source)]
        require((event['txid'], event['carrier']) == (spend, carrier), 'wrong disclosure evidence')
        expected.update((f'{role}/pkh', f'{role}/wpkh'))
        snapshot(f'after_{role}_spend', expected)
    require(siblings[scripts['control/pkh']] in observer.live, 'control receipt was spent')
    return {'schema_version': 1, 'network': 'regtest', 'core': rpc('getnetworkinfo')['subversion'],
            'scope': 'Fixed fixture outpoints. Confirmed compressed keys in P2PKH and native P2WPKH spends only.',
            'cohort': {label: {'txid': point[0], 'vout': point[1], 'script_pubkey': scripts[label].hex()}
                       for label, point in probes.items()},
            'first_disclosures_by_hash160': {h.hex(): event for h, event in observer.reveals.items()},
            'snapshots': snapshots}


def measure():
    with tempfile.TemporaryDirectory(prefix='sitoshi-exposure-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        cli = ['bitcoin-cli', *flags]
        node = subprocess.Popen(['bitcoind', *flags, '-listen=0', '-connect=0', '-dnsseed=0',
                                 '-printtoconsole=0', '-fallbackfee=0.0002'])
        try:
            subprocess.run([*cli, '-rpcwait', '-rpcwaittimeout=30', 'getblockcount'],
                           check=True, stdout=subprocess.DEVNULL, timeout=40)

            def rpc(method, *args, wallet=None):
                opts = [f'-rpcwallet={wallet}'] if wallet else []
                params = [arg if isinstance(arg, str) else json.dumps(arg) for arg in args]
                output = subprocess.check_output([*cli, *opts, method, *params], text=True, timeout=60).strip()
                if output.startswith(('{', '[')) or method == 'getblockcount':
                    return json.loads(output, parse_float=Decimal)
                return output

            return run_fixture(rpc)
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    path = parser.parse_args().output
    report = measure()
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=path.parent, delete=False) as out:
        tmp = Path(out.name)
        try:
            json.dump(report, out, indent=2, sort_keys=True)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps(report['snapshots'], indent=2))


if __name__ == '__main__':
    main()
