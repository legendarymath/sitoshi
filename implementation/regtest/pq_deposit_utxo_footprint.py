"""Measure unspent deposit footprints on matched branches of a private Core regtest."""
import hashlib
import json
import os
import socket
import struct
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
REPORT = ROOT / 'benchmarks' / 'pq_deposit_utxo_footprint.json'
COUNTS = (1, 32, 256)
PROFILES = ('wpkh_distinct', 'bip360_root_distinct', 'pq_commitment_repeated', 'pq_commitment_salted')


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    raise ValueError('Fixture length outside supported range')


def deposit_scripts(profile, count, pk):
    scripts = []
    for index in range(count):
        serial = struct.pack('<I', index)
        if profile == 'wpkh_distinct':
            script = b'\x00\x14' + sha(b'wpkh fixture' + serial)[:20]
        elif profile == 'bip360_root_distinct':
            # Opaque roots suffice when measuring the funded output alone.
            script = b'\x52\x20' + sha(b'tree root fixture' + serial)
        else:
            opening = b'common' if profile == 'pq_commitment_repeated' else b'deposit' + serial
            salt = sha(opening)
            # Private version-16 shape and fixture hash, with no deployment assignment.
            script = b'\x60\x20' + sha(b'Sitoshi footprint fixture' + salt + pk)
        scripts.append(script)
    expected_unique = 1 if profile == 'pq_commitment_repeated' else count
    require(len(set(scripts)) == expected_unique, 'Unexpected commitment reuse')
    return scripts


def unsigned_funding(txid, vout, value_sat, scripts):
    each, remainder = divmod(value_sat, len(scripts))
    require(each > 0, 'Each deposit needs a positive amount')
    vin = bytes.fromhex(txid)[::-1] + struct.pack('<I', vout) + b'\x00' + b'\xff' * 4
    outputs = []
    for index, script in enumerate(scripts):
        value = each + int(index < remainder)
        outputs.append(struct.pack('<Q', value) + compact(len(script)) + script)
    return (struct.pack('<I', 2) + b'\x01' + vin + compact(len(outputs)) + b''.join(outputs) + bytes(4)).hex()


class Core:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', '-datadir=' + str(datadir), '-rpcport=' + str(port)]
        self.cli = ['bitcoin-cli', *args]
        self.process = subprocess.Popen(['bitcoind', *args, '-daemon=0', '-server=1', '-listen=0', '-networkactive=0', '-printtoconsole=0'])

    def text(self, method, *args, wallet=False, wait=False):
        flags = ['-rpcwallet=footprint'] if wallet else []
        if wait:
            flags += ['-rpcwait', '-rpcwaittimeout=45']
        cmd = [*self.cli, *flags, method, *(str(arg) for arg in args)]
        return subprocess.check_output(cmd, text=True, timeout=90).strip()

    def data(self, method, *args, **options):
        return json.loads(self.text(method, *args, **options), parse_float=Decimal)

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
        try:
            self.process.wait(timeout=20)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()


def snapshot(core, directory, name):
    stats = core.data('gettxoutsetinfo', 'none')
    path = directory / (name + '.dat')
    dump = core.data('dumptxoutset', path)
    require(dump['base_hash'] == stats['bestblock'], 'Snapshot tip differs from statistics tip')
    require(dump['coins_written'] == stats['txouts'], 'Snapshot coin count differs from statistics')
    size = path.stat().st_size
    require(size > 0, 'Empty snapshot file')
    path.unlink()
    return {'tip': stats['bestblock'], 'height': stats['height'], 'utxos': stats['txouts'], 'bogosize': stats['bogosize'], 'snapshot_bytes': size}


def measure(core, directory):
    core.text('getblockcount', wait=True)
    core.text('createwallet', 'footprint')
    address = core.text('getnewaddress', '', 'bech32m', wallet=True)
    reward_script = core.data('getaddressinfo', address, wallet=True)['scriptPubKey']
    blocks = core.data('generatetoaddress', 101, address)
    first_coinbase = core.data('getblock', blocks[0], 2)['tx'][0]
    reward, = [out for out in first_coinbase['vout'] if out['scriptPubKey']['hex'] == reward_script]
    satoshis = Decimal(reward['value']) * 100000000
    require(satoshis == int(satoshis), 'Fractional satoshi in funding coin')
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
    require(len(pk) == 1312, 'Unexpected ML-DSA-44 public key length')
    base = snapshot(core, directory, 'baseline')
    rows = []
    comparisons = []
    for count in COUNTS:
        cohort = {}
        for profile in PROFILES:
            require(core.text('getbestblockhash') == base['tip'], 'Branch did not start at common tip')
            scripts = deposit_scripts(profile, count, pk)
            raw = unsigned_funding(first_coinbase['txid'], reward['n'], int(satoshis), scripts)
            signed = core.data('signrawtransactionwithwallet', raw, wallet=True)
            require(signed['complete'], 'Funding signature incomplete')
            # Mine an explicit transaction list so relay policy cannot select the cohort.
            child = core.data('generateblock', address, json.dumps([signed['hex']]))['hash']
            block = core.data('getblock', child, 2)
            require(block['previousblockhash'] == base['tip'] and len(block['tx']) == 2, 'Unexpected branch contents')
            mined = block['tx'][1]
            require([v['scriptPubKey']['hex'] for v in mined['vout']] == [s.hex() for s in scripts], 'Mined scripts differ')
            expected_values = [int(satoshis) // count + int(i < int(satoshis) % count) for i in range(count)]
            require([Decimal(v['value']) * 100000000 for v in mined['vout']] == expected_values, 'Deposit values differ')
            after = snapshot(core, directory, profile + str(count))
            require(after['tip'] == child and after['utxos'] == base['utxos'] + count, 'Unexpected UTXO count after funding')
            row = {'profile': profile, 'deposits': count, 'distinct_scripts': len(set(scripts)), 'funding_txid': mined['txid'], 'after': after}
            for field in ('utxos', 'bogosize', 'snapshot_bytes'):
                row['delta_' + field] = after[field] - base[field]
            cohort[profile] = row
            rows.append(row)
            core.text('invalidateblock', child)
            require(core.text('getbestblockhash') == base['tip'], 'Failed to restore private baseline')
        for left, right in [('pq_commitment_salted', 'pq_commitment_repeated'), ('pq_commitment_salted', 'bip360_root_distinct'), ('bip360_root_distinct', 'wpkh_distinct')]:
            diff = {'deposits': count, 'left': left, 'right': right}
            for field in ('utxos', 'bogosize', 'snapshot_bytes'):
                diff['left_minus_right_' + field] = cohort[left]['after'][field] - cohort[right]['after'][field]
            comparisons.append(diff)
    require(snapshot(core, directory, 'restored') == base, 'Restored baseline differs from initial snapshot statistics')
    return {'bitcoin_core': core.data('getnetworkinfo')['subversion'], 'chain': core.data('getblockchaininfo')['chain'], 'funding_outpoint': [first_coinbase['txid'], reward['n']], 'baseline': base, 'branches': rows, 'paired_differences': comparisons, 'scope': 'Funding only. The v2 outputs model the BIP-360 wire shape. Version 16 and the salt hash are fixture choices for 32-byte direct commitments. Every branch replaces one mature coin and creates one coinbase plus its deposits. Paired differences cancel the common coinbase and funding input. Snapshot bytes measure Core dumptxoutset serialization. LevelDB disk allocation, wallet indexes, relay and spend validation require separate measurements.'}


def main():
    require(compact(252).hex() == 'fc' and compact(256).hex() == 'fd0001', 'CompactSize boundary failed')
    with tempfile.TemporaryDirectory(prefix='sitoshi-deposits-') as temp:
        directory = Path(temp).resolve()
        core = Core(directory)
        try:
            result = measure(core, directory)
            require(result['chain'] == 'regtest', 'Unexpected chain')
        finally:
            core.close()
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=REPORT.parent, delete=False) as out:
        staged = Path(out.name)
        json.dump(result, out, indent=2)
        out.write('\n')
    try:
        require(json.loads(staged.read_text(encoding='utf-8')) == result, 'Dataset round trip failed')
        os.replace(staged, REPORT)
    finally:
        staged.unlink(missing_ok=True)
    for comparison in result['paired_differences']:
        print(json.dumps(comparison))
    print('PASS', REPORT)


if __name__ == '__main__':
    main()
