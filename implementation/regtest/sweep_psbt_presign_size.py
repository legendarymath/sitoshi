"""Compare Core 28's unsigned PSBT estimate to two finalized Taproot spends."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_psbt_presign_size.json'
COIN = 100_000_000
INPUT_COUNT = 13
MODES = ('DEFAULT', 'ALL')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sat(amount):
    value = Decimal(str(amount)) * COIN
    require(value == value.to_integral_value(), 'fractional satoshi in Core response')
    return int(value)


def btc(amount_sat):
    return format(Decimal(amount_sat) / COIN, '.8f')


def executable(name):
    found = shutil.which(name)
    if found:
        return found
    for directory in (Path('/opt'), Path('/root'), Path('/usr/local')):
        for candidate in sorted(directory.glob('bitcoin*/bin/' + name)):
            if os.access(candidate, os.X_OK):
                return str(candidate)
    raise FileNotFoundError(name)


class Node:
    def __init__(self, datadir):
        with socket.socket() as reservation:
            reservation.bind(('127.0.0.1', 0))
            port = reservation.getsockname()[1]
        options = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        self.cli = [executable('bitcoin-cli'), *options, '-rpcclienttimeout=30']
        self.process = subprocess.Popen([executable('bitcoind'), *options, '-server=1',
            '-listen=0', '-connect=0', '-dnsseed=0', '-printtoconsole=0',
            '-minrelaytxfee=0.00005000', '-fallbackfee=0.00010000'])

    def rpc(self, method, *args, wallet=False, wait=False):
        command = self.cli.copy()
        if wait:
            command.extend(['-rpcwait', '-rpcwaittimeout=30'])
        if wallet:
            command.append('-rpcwallet=sizing')
        params = [arg if isinstance(arg, str) else json.dumps(arg) for arg in args]
        call = subprocess.run([*command, method, *params], capture_output=True,
                              text=True, timeout=45)
        if call.returncode:
            raise RuntimeError(f'{method} failed: {call.stderr.strip()}')
        value = call.stdout.strip()
        try:
            return json.loads(value)
        except json.JSONDecodeError:
            return value

    def close(self):
        if self.process.poll() is None:
            try:
                self.rpc('stop')
            finally:
                try:
                    self.process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    self.process.kill()
                    self.process.wait()


def fund(node):
    node.rpc('createwallet', 'sizing')
    def address():
        return node.rpc('getnewaddress', '', 'bech32m', wallet=True)
    miner = address()
    node.rpc('generatetoaddress', 101, miner)
    deposits = {address(): '0.01000000' for _ in range(INPUT_COUNT)}
    funding_id = node.rpc('sendmany', '', deposits, wallet=True)
    node.rpc('generatetoaddress', 1, miner)
    raw = node.rpc('gettransaction', funding_id, wallet=True)['hex']
    outputs = node.rpc('decoderawtransaction', raw)['vout']
    selected = [out for out in outputs if out['scriptPubKey'].get('address') in deposits]
    require({out['scriptPubKey']['address'] for out in selected} == set(deposits)
            and len(selected) == INPUT_COUNT, 'funding outputs differ from requested deposits')
    inputs = []
    total = 0
    for out in selected:
        coin = node.rpc('gettxout', funding_id, out['n'])
        require(coin['confirmations'] >= 1 and coin['scriptPubKey']['type'] == 'witness_v1_taproot'
                and sat(coin['value']) == sat(out['value']) == 1_000_000, 'unexpected prevout')
        inputs.append({'txid': funding_id, 'vout': out['n'], 'sequence': 4294967293})
        total += sat(coin['value'])
    return inputs, total, address(), raw


def sign_pair(node, inputs, total, destination, fee):
    blank = node.rpc('createpsbt', inputs, [{destination: btc(total - fee)}])
    unsigned = node.rpc('walletprocesspsbt', blank, False, 'DEFAULT', True, False,
                        wallet=True)['psbt']
    decoded = node.rpc('decodepsbt', unsigned)
    require(sat(decoded['fee']) == fee and len(decoded['inputs']) == INPUT_COUNT,
            'unsigned PSBT fee or input count mismatch')
    analysis = node.rpc('analyzepsbt', unsigned)
    require('error' not in analysis, f'Core could not analyze funded PSBT: {analysis}')
    estimate = analysis.get('estimated_vsize')
    if estimate is not None:
        require(type(estimate) is int and estimate > 0, 'invalid Core size estimate')
    rows = {}
    for mode in MODES:
        signed = node.rpc('walletprocesspsbt', unsigned, True, mode, True, False, wallet=True)
        final = node.rpc('finalizepsbt', signed['psbt'])
        require(final['complete'], f'{mode} PSBT did not finalize')
        tx = node.rpc('decoderawtransaction', final['hex'])
        witnesses = [vin['txinwitness'] for vin in tx['vin']]
        require(len(witnesses) == INPUT_COUNT and all(len(w) == 1 for w in witnesses),
                f'{mode} did not produce key-path witnesses')
        signatures = [bytes.fromhex(w[0]) for w in witnesses]
        width = 64 if mode == 'DEFAULT' else 65
        require(all(len(sig) == width for sig in signatures), f'{mode} signature width')
        if mode == 'ALL':
            require(all(sig[-1] == 1 for sig in signatures), 'incorrect explicit sighash byte')
        require(tx['txid'] == decoded['tx']['txid'], 'signing changed the unsigned txid')
        require(total - sum(sat(out['value']) for out in tx['vout']) == fee, 'signed fee changed')
        require(tx['vsize'] == (tx['weight'] + 3) // 4, 'weight and vsize disagree')
        rows[mode] = {'txid': tx['txid'], 'wtxid': tx['hash'], 'hex': final['hex'],
                      'signature_bytes_per_input': width, 'fee_sat': fee,
                      'weight_wu': tx['weight'], 'vsize': tx['vsize'],
                      'actual_minus_estimate_vb': None if estimate is None else tx['vsize'] - estimate}
    require(rows['ALL']['wtxid'] != rows['DEFAULT']['wtxid'], 'signed witness IDs coincide')
    require(rows['ALL']['weight_wu'] - rows['DEFAULT']['weight_wu'] == INPUT_COUNT,
            'serialized witness delta disagrees with decoded signature widths')
    return unsigned, analysis, rows


def run(node):
    info = node.rpc('getnetworkinfo', wait=True)
    require(280000 <= info['version'] < 290000, 'fixture requires Bitcoin Core 28')
    require(node.rpc('getblockchaininfo')['chain'] == 'regtest', 'regtest required')
    inputs, total, destination, funding_hex = fund(node)
    policy = node.rpc('getmempoolinfo')
    floor = sat(policy['mempoolminfee'])
    require(floor == sat(policy['minrelaytxfee']) == 5000, 'unexpected relay policy')
    _, _, calibration = sign_pair(node, inputs, total, destination, 20_000)
    fee = calibration['DEFAULT']['vsize'] * (floor // 1000)
    unsigned, analysis, rows = sign_pair(node, inputs, total, destination, fee)
    tip = node.rpc('getbestblockhash')
    for mode, row in rows.items():
        require(row['vsize'] == calibration[mode]['vsize'], 'size changed after fee selection')
        require(node.rpc('getrawmempool') == [], 'policy probe needs an empty mempool')
        attempt, = node.rpc('testmempoolaccept', [row['hex']])
        require(attempt['txid'] == row['txid'] and attempt['wtxid'] == row['wtxid'],
                'Core probed a different signed variant')
        row['relay_floor_sat'] = row['vsize'] * (floor // 1000)
        row['policy_probe'] = attempt
        require(attempt['allowed'] == (mode == 'DEFAULT'), f'{mode} policy outcome: {attempt}')
        if attempt['allowed']:
            require(sat(attempt['fees']['base']) == fee and attempt['vsize'] == row['vsize'],
                    'mempool fee or size differs from finalized transaction')
        else:
            require('min relay fee not met' in attempt.get('reject-reason', ''),
                    f'unexpected refusal: {attempt}')
    require(node.rpc('getrawmempool') == [] and node.rpc('getbestblockhash') == tip,
            'chain or mempool changed between probes')
    return {'schema': 'sitoshi/taproot-presign-size/1', 'core': info['subversion'],
            'scope': 'Core 28 Taproot key-path wallet fixture for R5.5 fee display sizing',
            'input_count': len(inputs), 'regtest_tip': tip, 'mempool_entries_before_and_after': 0,
            'funding_tx_hex': funding_hex, 'unsigned_psbt': unsigned,
            'presign_analysis': analysis, 'estimated_vsize': analysis.get('estimated_vsize'),
            'minrelay_sat_per_kvb': sat(policy['minrelaytxfee']), 'mempool_floor_sat_per_kvb': floor,
            'signed': rows, 'verify_cmd': 'python3 implementation/regtest/sweep_psbt_presign_size.py'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-presign-') as datadir:
        node = Node(datadir)
        try:
            result = run(node)
        finally:
            node.close()
    payload = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        staged = Path(out.name)
        try:
            out.write(payload)
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        staged.replace(DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'core': result['core'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'sha256': hashlib.sha256(payload).hexdigest(), 'unsigned_estimate_vb': result['estimated_vsize'],
                      'variants': {mode: {'actual_vb': row['vsize'], 'fee_sat': row['fee_sat'],
                                          'required_sat': row['relay_floor_sat'],
                                          'allowed': row['policy_probe']['allowed']}
                                   for mode, row in result['signed'].items()}}))


if __name__ == '__main__':
    main()
