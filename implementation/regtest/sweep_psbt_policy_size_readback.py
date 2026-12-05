"""Measure when Core 28 can report the policy size of a Taproot sweep PSBT."""
import hashlib
import http.client
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from base64 import b64encode
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sweep_psbt_policy_size_readback.json'
VERIFY = 'python3 implementation/regtest/sweep_psbt_policy_size_readback.py'
COIN = 100_000_000
DEPOSIT = 1_000_000
FEE = 10_000
BYTES_PER_SIGOP = 20


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def hash256(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()[::-1].hex()


class Node:
    def __init__(self, directory, port):
        self.directory = Path(directory)
        self.port = port

    def call(self, method, *args, wallet=False):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        auth = 'Basic ' + b64encode(cookie).decode('ascii')
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=30)
        try:
            payload = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': args})
            conn.request('POST', '/wallet/bench' if wallet else '/', payload,
                         {'Authorization': auth, 'Content-Type': 'application/json'})
            reply = json.loads(conn.getresponse().read(), parse_float=Decimal)
        finally:
            conn.close()
        if reply['error'] is not None:
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    def wallet(self, method, *args):
        return self.call(method, *args, wallet=True)


@contextmanager
def regtest():
    daemon = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not daemon:
        daemon = next((str(p) for p in (Path('/opt/bitcoin/bin/bitcoind'),
                      Path('/workspace/sitoshi/bitcoin-28.0/bin/bitcoind')) if p.is_file()), None)
    require(daemon, 'Set BITCOIND to the Bitcoin Core 28 executable')
    with tempfile.TemporaryDirectory(prefix='sitoshi-psbt-size-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        node = Node(directory, port)
        flags = ['-regtest', '-server', '-listen=0', '-dnsseed=0', '-connect=0', '-printtoconsole=0',
                 '-fallbackfee=0.0002', '-acceptnonstdtxn=0', f'-bytespersigop={BYTES_PER_SIGOP}',
                 f'-datadir={directory}', f'-rpcport={port}', '-rpcbind=127.0.0.1']
        proc = subprocess.Popen([daemon, *flags])
        try:
            deadline = time.monotonic() + 45
            while True:
                try:
                    info = node.call('getnetworkinfo')
                    break
                except (OSError, RuntimeError) as exc:
                    if proc.poll() is not None or time.monotonic() >= deadline:
                        raise RuntimeError('Core startup failed') from exc
                    time.sleep(0.1)
            require(280000 <= info['version'] < 290000, f'Expected Core 28, got {info["subversion"]}')
            require(node.call('getblockchaininfo')['chain'] == 'regtest', 'Expected regtest')
            yield node, info['subversion']
        finally:
            if proc.poll() is None:
                try:
                    node.call('stop')
                except (OSError, RuntimeError):
                    proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def fund(node):
    node.call('createwallet', 'bench')
    miner = node.wallet('getnewaddress', '', 'bech32')
    node.call('generatetoaddress', 101, miner)
    addresses = [node.wallet('getnewaddress', '', 'bech32m') for _ in range(8)]
    txid = node.wallet('sendmany', '', {a: '0.01000000' for a in addresses})
    node.call('generatetoaddress', 1, miner)
    parent = node.call('decoderawtransaction', node.wallet('gettransaction', txid)['hex'])
    outputs = {out['scriptPubKey'].get('address'): out for out in parent['vout']}
    coins = []
    for address in addresses:
        out = outputs[address]
        require(out['value'] * COIN == DEPOSIT and out['scriptPubKey']['type'] == 'witness_v1_taproot', 'Funding mismatch')
        coins.append((txid, out['n']))
    return coins


def payees(node):
    address = node.wallet('getnewaddress', '', 'bech32m')
    taproot = node.wallet('getaddressinfo', address)['scriptPubKey']
    owner = node.wallet('getnewaddress', '', 'legacy')
    key = node.wallet('getaddressinfo', owner)['pubkey']
    bare = node.call('createmultisig', 1, [key], 'legacy')['redeemScript']
    require(node.call('decodescript', bare)['type'] == 'multisig', 'Wrong bare payee script')
    return {'p2tr': bytes.fromhex(taproot), 'bare_1_of_1': bytes.fromhex(bare)}


def unsigned_tx(coins, script):
    # All vector lengths in these fixtures use single-byte CompactSize encodings.
    require(0 < len(coins) < 253 and 0 < len(script) < 253, 'Fixture length outside encoder')
    raw = bytearray(struct.pack('<iB', 2, len(coins)))
    for txid, index in coins:
        raw.extend(bytes.fromhex(txid)[::-1] + struct.pack('<IBI', index, 0, 0xfffffffd))
    raw.extend(struct.pack('<BQB', 1, DEPOSIT * len(coins) - FEE, len(script)))
    return bytes(raw) + script + bytes(4)


def analyze(node, stage, psbt):
    report = node.call('analyzepsbt', psbt)
    require('error' not in report, f'{stage}: {report.get("error")}')
    if 'fee' in report:
        require(report['fee'] * COIN == FEE, f'{stage}: wrong fee')
    estimate = report.get('estimated_vsize')
    require(estimate is None or type(estimate) is int and estimate > 0, f'{stage}: invalid estimate')
    return {'stage': stage, 'next_role': report['next'], 'estimated_vb': estimate,
            'inputs_with_utxo': sum(item['has_utxo'] for item in report['inputs']),
            'psbt_sha256': hashlib.sha256(__import__('base64').b64decode(psbt, validate=True)).hexdigest()}


def measure(node, coins, output_type, script):
    raw = unsigned_tx(coins, script)
    bare_psbt = node.call('converttopsbt', raw.hex())
    utxo_psbt = node.call('utxoupdatepsbt', bare_psbt)
    wallet_psbt = node.wallet('walletprocesspsbt', utxo_psbt, False, 'DEFAULT', True, False)['psbt']
    before = [analyze(node, name, psbt) for name, psbt in
              [('unsigned_only', bare_psbt), ('utxo_update', utxo_psbt), ('wallet_metadata', wallet_psbt)]]
    require(before[0]['inputs_with_utxo'] == 0 and before[-1]['inputs_with_utxo'] == len(coins), 'UTXO stage mismatch')
    rows = []
    for mode, sig_bytes in [('DEFAULT', 64), ('ALL', 65)]:
        signed = node.wallet('walletprocesspsbt', wallet_psbt, True, mode, True, False)['psbt']
        final = node.call('finalizepsbt', signed, False)
        require(final['complete'], 'PSBT failed to finalize')
        extracted = node.call('finalizepsbt', final['psbt'], True)
        require(extracted['complete'], 'Transaction extraction failed')
        wire = bytes.fromhex(extracted['hex'])
        tx = node.call('decoderawtransaction', wire.hex())
        require(tx['txid'] == hash256(raw) and tx['hash'] == hash256(wire), 'Transaction identity mismatch')
        for vin in tx['vin']:
            stack = vin['txinwitness']
            require(len(stack) == 1 and len(bytes.fromhex(stack[0])) == sig_bytes, 'Wrong signature width')
            if mode == 'ALL':
                require(stack[0].endswith('01'), 'Wrong explicit sighash byte')
        admission = node.call('testmempoolaccept', [wire.hex()])[0]
        require(admission.get('allowed') is True, f'Admission failed: {admission}')
        require(admission['fees']['base'] * COIN == FEE, 'Admission fee mismatch')
        weight = 3 * len(raw) + len(wire)
        require(tx['weight'] == weight and tx['vsize'] == (weight + 3) // 4, 'Weight readback mismatch')
        # Core charges legacy output sigops even when every input spends a Taproot key path.
        sigop_cost = 80 if output_type == 'bare_1_of_1' else 0
        expected = (max(weight, BYTES_PER_SIGOP * sigop_cost) + 3) // 4
        policy_vb = admission['vsize']
        require(policy_vb == expected, f'Admission size {policy_vb} differs from independent count {expected}')
        stages = [*before, analyze(node, 'signed_unfinalized', signed), analyze(node, 'finalized', final['psbt'])]
        readings = []
        for stage in stages:
            estimate = stage['estimated_vb']
            readings.append({**stage, 'estimate_minus_admission_vb': None if estimate is None else estimate - policy_vb})
        rows.append({'inputs': len(coins), 'output': output_type, 'sighash': mode, 'txid': tx['txid'],
                     'wtxid': tx['hash'], 'weight_wu': weight, 'decoded_vb': tx['vsize'],
                     'admission_vb': policy_vb, 'fee_sat': FEE, 'stages': readings})
    require(rows[1]['weight_wu'] - rows[0]['weight_wu'] == len(coins), 'Paired weight delta mismatch')
    return rows


def main():
    with regtest() as (node, version):
        coins = fund(node)
        scripts = payees(node)
        rows = []
        for count in (1, 8):
            for kind, script in scripts.items():
                rows.extend(measure(node, coins[:count], kind, script))
        require(node.call('getrawmempool') == [], 'Preflight unexpectedly changed the mempool')
    summary = {}
    for name in [r['stage'] for r in rows[0]['stages']]:
        deltas = [s['estimate_minus_admission_vb'] for row in rows for s in row['stages'] if s['stage'] == name]
        require(len(deltas) == 8, 'Incomplete stage comparison')
        present = [v for v in deltas if v is not None]
        summary[name] = {'available': len(present), 'missing': len(deltas) - len(present),
                         'exact': present.count(0), 'min_error_vb': min(present, default=None),
                         'max_error_vb': max(present, default=None)}
    data = {'schema': 'sitoshi/sweep-psbt-policy-size-readback/1', 'result': 'PASS', 'verify_cmd': VERIFY,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'core': version,
            'bytes_per_sigop': BYTES_PER_SIGOP, 'summary': summary, 'cases': rows,
            'scope': 'Core 28 regtest, standalone funded payments and an empty mempool. Mode pairs reuse the same pre-signing PSBT. Fee replacement, descendants and PQ signature execution are outside this fixture.'}
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
        tmp = Path(out.name)
        json.dump(data, out, indent=2, allow_nan=False)
        out.write('\n')
    try:
        require(json.loads(tmp.read_text(encoding='utf-8')) == data, 'Dataset round trip failed')
        os.replace(tmp, DATA)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'core': version, 'dataset': str(DATA.relative_to(ROOT)), 'stages': summary}))


if __name__ == '__main__':
    main()
