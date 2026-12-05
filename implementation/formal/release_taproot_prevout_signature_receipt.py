"""Rebuild two BIP341 key-path digests from Core's UTXO view and verify BIP340.

Run without arguments for a disposable regtest. --archive additionally checks
that the private Typst draft compiles before atomically updating its source.
"""
import argparse
import hashlib
import json
import os
from decimal import Decimal
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
FIELD = 2**256 - 2**32 - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
FEE = 8280


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % FIELD == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, FIELD) % FIELD
    else:
        slope = (v - y) * pow((u - x) % FIELD, -1, FIELD) % FIELD
    result_x = (slope * slope - x - u) % FIELD
    return result_x, (slope * (x - result_x) - y) % FIELD


def multiply(k, point):
    result = None
    while k:
        if k & 1:
            result = add(result, point)
        point = add(point, point)
        k >>= 1
    return result


def schnorr_valid(key, message, sig):
    if len(key) != 32 or len(sig) != 64 or len(message) != 32:
        return False
    x = int.from_bytes(key, 'big')
    r = int.from_bytes(sig[:32], 'big')
    s = int.from_bytes(sig[32:], 'big')
    if x >= FIELD or r >= FIELD or s >= ORDER:
        return False
    square = (x**3 + 7) % FIELD
    y = pow(square, (FIELD + 1) // 4, FIELD)
    if y * y % FIELD != square:
        return False
    even_y = FIELD - y if y & 1 else y
    e = int.from_bytes(tagged('BIP0340/challenge', sig[:32] + key + message), 'big') % ORDER
    point = add(multiply(s, G), multiply((-e) % ORDER, (x, even_y)))
    return point is not None and point[1] % 2 == 0 and point[0] == r


def sats(amount):
    value = Decimal(str(amount)) * 100000000
    require(value == value.to_integral_value() and 0 <= value <= 2100000000000000, 'invalid BTC amount')
    return int(value)


def le(value, width):
    return value.to_bytes(width, 'little')


def script_bytes(item):
    script = bytes.fromhex(item['scriptPubKey']['hex'])
    require(len(script) == 34 and script[:2] == b'\x51\x20', 'expected a P2TR script')
    return script


def framed_script(item):
    script = script_bytes(item)
    return bytes([len(script)]) + script


def signing_digests(tx, coins):
    inputs = tx['vin']
    require(len(inputs) == len(coins) == 2 and len(tx['vout']) == 1, 'unexpected transaction shape')
    outpoints = b''.join(bytes.fromhex(i['txid'])[::-1] + le(i['vout'], 4) for i in inputs)
    amounts = b''.join(le(sats(c['value']), 8) for c in coins)
    scripts = b''.join(framed_script(c) for c in coins)
    sequences = b''.join(le(i['sequence'], 4) for i in inputs)
    outputs = b''.join(le(sats(o['value']), 8) + framed_script(o) for o in tx['vout'])
    # Epoch 0, SIGHASH_DEFAULT, key-path spend, no annex. The input index is LE32.
    header = b'\x00\x00' + tx['version'].to_bytes(4, 'little', signed=True) + le(tx['locktime'], 4)
    common = header + b''.join(map(sha, (outpoints, amounts, scripts, sequences, outputs))) + b'\x00'
    return [tagged('TapSighash', common + le(index, 4)) for index in range(len(inputs))]


def check_fixture(rpc):
    version = rpc('getnetworkinfo')['version']
    rpc('createwallet', 'receipt')

    def wallet(method, *args):
        return rpc(method, *args, wallet_name='receipt')

    miner = wallet('getnewaddress', '', 'bech32m')
    rpc('generatetoaddress', 101, miner)
    addresses = [wallet('getnewaddress', '', 'bech32m') for _ in range(2)]
    funding = wallet('sendmany', '', dict(zip(addresses, ['0.01000000', '0.02000000'])))
    parent = rpc('getrawtransaction', funding, True)
    rpc('generatetoaddress', 1, miner)
    indexes = {o['scriptPubKey'].get('address'): o['n'] for o in parent['vout']}
    requested = [{'txid': funding, 'vout': indexes[a]} for a in addresses]
    destination = wallet('getnewaddress', '', 'bech32m')
    unsigned = rpc('createrawtransaction', requested, [{destination: '0.02991720'}])
    signed = wallet('signrawtransactionwithwallet', unsigned, [], 'DEFAULT')
    require(signed['complete'], 'wallet did not complete the transaction')
    tx = rpc('decoderawtransaction', signed['hex'])
    actual_order = [{'txid': i['txid'], 'vout': i['vout']} for i in tx['vin']]
    require(actual_order == requested, 'signed outpoints differ from the request')
    coins = [rpc('gettxout', i['txid'], i['vout'], False) for i in tx['vin']]
    require(all(c and c['confirmations'] >= 1 for c in coins), 'missing confirmed input')
    values = [sats(c['value']) for c in coins]
    require(values == [1000000, 2000000], 'unexpected ordered input amounts')
    fee = sum(values) - sum(sats(o['value']) for o in tx['vout'])
    require(fee == FEE, 'reconstructed fee mismatch')
    digests = signing_digests(tx, coins)
    require(digests[0] != digests[1], 'distinct input indexes produced equal digests')
    keys = [script_bytes(c)[2:] for c in coins]
    require(keys[0] != keys[1], 'expected distinct Taproot output keys')
    for index, txin in enumerate(tx['vin']):
        witness = txin['txinwitness']
        require(len(witness) == 1 and len(witness[0]) == 128, 'expected a 64-byte default key-path signature')
        sig = bytes.fromhex(witness[0])
        require(schnorr_valid(keys[index], digests[index], sig), f'independent signature check failed for input {index}')
        require(not schnorr_valid(keys[index], digests[1-index], sig), 'wrong input digest passed verification')
    admission, = rpc('testmempoolaccept', [signed['hex']])
    require(admission['allowed'] and admission['txid'] == tx['txid'], 'Core admission failed')
    require(sats(admission['fees']['base']) == fee, 'Core and independent fee differ')
    require((tx['weight'], admission['vsize']) == (674, 169), 'wire metrics differ from the expected shape')
    return {'core_version': version, 'confirmed_input_sat': values, 'output_sat': sum(values) - fee,
            'reconstructed_fee_sat': fee, 'core_base_fee_sat': sats(admission['fees']['base']),
            'independently_verified_signatures': 2, 'wrong_index_refusals': 2, 'weight_wu': tx['weight'],
            'vsize': admission['vsize'], 'txid': tx['txid'], 'input_digest_hex': [d.hex() for d in digests]}


def regtest():
    with tempfile.TemporaryDirectory(prefix='release-prevout-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        cli = [os.environ.get('BITCOIN_CLI', 'bitcoin-cli'), *flags, '-rpcconnect=127.0.0.1']
        daemon = [os.environ.get('BITCOIND', 'bitcoind'), *flags, '-server=1', '-listen=0', '-connect=0',
                  '-fallbackfee=0.0002', '-printtoconsole=0']
        node = subprocess.Popen(daemon)
        try:
            def rpc(method, *args, wallet_name=None):
                route = ['-rpcwallet=' + wallet_name] if wallet_name else []
                argv = [a if isinstance(a, str) else json.dumps(a) for a in args]
                call = subprocess.run([*cli, *route, method, *argv], capture_output=True, text=True, timeout=90)
                if call.returncode:
                    raise RuntimeError(f'{method} failed: {call.stderr.strip()}')
                value = call.stdout.strip()
                try:
                    return json.loads(value, parse_float=Decimal)
                except json.JSONDecodeError:
                    return value
            subprocess.run([*cli, '-rpcwait', '-rpcwaittimeout=45', 'getblockchaininfo'],
                           check=True, stdout=subprocess.DEVNULL, timeout=55)
            return check_fixture(rpc)
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def replay_models():
    models = {'release_stark_proof_size_frontier_z3.py': 'b0a9a6ba65ea45d139eaa3a8cf67d499d0eb8c04a16f8d0168e1b4abceed8c46',
              'release_0103_replacement_fee_z3.py': '52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff'}
    receipts = []
    for name, expected in models.items():
        model = Path(__file__).with_name(name)
        require(sha(model.read_bytes()).hex() == expected, f'source hash changed for {name}')
        checked = subprocess.run([sys.executable, str(model)], cwd=ROOT, stdout=subprocess.PIPE, check=True, timeout=180)
        receipts.append({'file': name, 'source_sha256': expected, 'stdout_sha256': sha(checked.stdout).hex()})
    return receipts


def archive(result):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    marker = '// release-taproot-prevout-signature-receipt-v1'
    paragraph = (f'{marker}\n== Taproot fee approval on two confirmed inputs\n'
                 f'Bitcoin Core signed a regtest spend of 1,000,000 sat and 2,000,000 sat to one output of '
                 f'{result["output_sat"]:,} sat. An independent verifier read both confirmed outputs from the node, '
                 f'rebuilt each BIP341 key-path digest and verified both 64-byte Schnorr signatures. Each signature '
                 f'failed against the other input index. Core admitted the transaction at {result["weight_wu"]} WU '
                 f'and reported the same {result["core_base_fee_sat"]:,}-sat fee. This fixture used one software wallet '
                 f'and two distinct output keys. Turn 448 separately tested two wallet wrappers with a detached ML-DSA '
                 f'approval. The sweep proposals still require evidence that the PQ spend signer authenticates the '
                 f'reviewed amounts under the frozen rules.\n')
    source = original.decode('utf-8')
    require(marker not in source or (source.count(marker) == 1 and paragraph in source), 'existing receipt differs')
    candidate = original if marker in source else original + b'\n' + paragraph.encode('utf-8')
    with tempfile.TemporaryDirectory(dir=draft.parent) as scratch:
        path = Path(scratch) / 'candidate.typ'
        pdf = Path(scratch) / 'private.pdf'
        # Compile alongside the real draft to preserve relative include paths.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
            staged = Path(handle.name)
        try:
            path.write_bytes(candidate)
            shutil.copyfile(path, staged)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], check=True, timeout=120)
            data = pdf.read_bytes()
            require(data.startswith(b'%PDF-') and b'%%EOF' in data[-1024:], 'incomplete private render')
            require(draft.read_bytes() == original, 'draft changed during compilation')
            if candidate != original:
                shutil.copymode(draft, staged)
                os.replace(staged, draft)
            return {'draft_sha256': sha(candidate).hex(), 'private_render_sha256': sha(data).hex(),
                    'draft_updated': candidate != original}
        finally:
            staged.unlink(missing_ok=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    models = replay_models()
    result = regtest()
    record = {'schema': 'sitoshi/release/taproot-prevout-signatures/1', 'regtest': result,
              'formal_replays': models, 'public_release_requested': False}
    if args.archive:
        record['archive'] = archive(result)
    print(json.dumps(record, sort_keys=True))
