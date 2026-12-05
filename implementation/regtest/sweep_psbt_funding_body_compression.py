"""Measure complete BIP-174 prevout transport against a single-copy funding-body bundle.

The bundle is an experimental transport fixture for the R9.1 accounting question.
Both encodings deliver exactly the same PSBT to the signer. Confirmation is checked
against the local regtest node. Neither wire size includes a block inclusion proof.
"""
import base64
import gzip
import hashlib
import io
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
import zlib
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


VERIFY = 'python3 implementation/regtest/sweep_psbt_funding_body_compression.py'
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks/sweep_psbt_funding_body_compression.json'
COIN = 100_000_000
PAYMENT = 1_000_000
FEE = 10_000
MAGIC = b'SFB1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('length exceeds CompactSize')


def take(stream, n):
    data = stream.read(n)
    require(len(data) == n, 'truncated field')
    return data


def read_size(stream):
    first = take(stream, 1)[0]
    if first < 253:
        return first
    encoded = bytes([first]) + take(stream, {253: 2, 254: 4, 255: 8}[first])
    value = int.from_bytes(encoded[1:], 'little')
    require(compact(value) == encoded, 'noncanonical size')
    return value


def field(data):
    return compact(len(data)) + data


def read_field(stream):
    return take(stream, read_size(stream))


def txid(body):
    return hashlib.sha256(hashlib.sha256(body).digest()).digest()[::-1].hex()


def b64(data):
    return base64.b64encode(data).decode('ascii')


def attach(base, parents, input_ids, outputs):
    stream = io.BytesIO(base)
    require(take(stream, 5) == b'psbt\xff', 'PSBT magic')
    while read_field(stream):
        read_field(stream)
    prefix = base[:stream.tell()]
    require(stream.read() == bytes(len(input_ids) + outputs), 'expected empty Core input and output maps')
    # Each input map has one PSBT_IN_NON_WITNESS_UTXO entry and a map terminator.
    inputs = b''.join(field(b'\x00') + field(parents[key]) + b'\x00' for key in input_ids)
    return prefix + inputs + bytes(outputs)


def bundle(base, bodies):
    return MAGIC + field(base) + compact(len(bodies)) + b''.join(field(body) for body in bodies)


def restore(raw, rpc):
    stream = io.BytesIO(raw)
    require(take(stream, len(MAGIC)) == MAGIC, 'bundle magic')
    base = read_field(stream)
    unsigned = rpc('decodepsbt', b64(base))['tx']
    input_ids = [vin['txid'] for vin in unsigned['vin']]
    count = read_size(stream)
    require(count == len(set(input_ids)), 'funding body count')
    parents = {}
    for _ in range(count):
        body = read_field(stream)
        parents[txid(body)] = body
    require(not stream.read(1), 'trailing bundle bytes')
    require(set(parents) == set(input_ids), 'funding body identity')
    return attach(base, parents, input_ids, len(unsigned['vout']))


def start_node(directory):
    binary = shutil.which('bitcoind')
    if not binary:
        candidates = sorted(Path('/opt').glob('bitcoin*/bin/bitcoind'))
        require(bool(candidates), 'bitcoind executable missing')
        binary = str(candidates[0])
    with socket.socket() as probe:
        probe.bind(('127.0.0.1', 0))
        port = probe.getsockname()[1]
    cookie = directory / 'regtest/.cookie'
    log = directory / 'startup.log'
    with log.open('wb') as output:
        process = subprocess.Popen([binary, '-regtest', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-server', '-daemon=0', '-printtoconsole=1', f'-datadir={directory}', f'-rpcport={port}'], stdout=output, stderr=subprocess.STDOUT)

    def rpc(method, *params, wallet=None):
        path = '/wallet/' + wallet if wallet else '/'
        payload = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params}).encode()
        request = Request(f'http://127.0.0.1:{port}{path}', data=payload, headers={'Authorization': 'Basic ' + b64(cookie.read_bytes().strip()), 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=60) as reply:
                result = json.load(reply)
        except HTTPError as error:
            raise RuntimeError(f'{method}: {error.read().decode(errors="replace")}') from error
        if result.get('error'):
            raise RuntimeError(f'{method}: {result["error"]}')
        return result['result']

    try:
        deadline = time.monotonic() + 60
        while process.poll() is None and time.monotonic() < deadline:
            try:
                rpc('getblockcount')
                return process, rpc
            except (FileNotFoundError, URLError, RuntimeError):
                time.sleep(0.2)
        raise RuntimeError('Core startup failed: ' + log.read_text(errors='replace')[-1500:])
    except BaseException:
        stop_node(process)
        raise


def stop_node(process):
    if process.poll() is None:
        process.terminate()
        try:
            process.wait(timeout=20)
        except subprocess.TimeoutExpired:
            process.kill()
            process.wait()


def btc(sats):
    return f'{Decimal(sats) / COIN:.8f}'


def make_parents(rpc, coins, addresses, change, count):
    width = len(addresses) // count
    parents = {}
    deposits = []
    for index in range(count):
        coin = next(coins)
        outputs = [{address: btc(PAYMENT)} for address in addresses[index * width:(index + 1) * width]]
        available = int(Decimal(str(coin['amount'])) * COIN)
        outputs.append({change: btc(available - width * PAYMENT - FEE)})
        spending = [{'txid': coin['txid'], 'vout': coin['vout']}]
        unsigned = rpc('createrawtransaction', spending, outputs)
        signed = rpc('signrawtransactionwithwallet', unsigned, wallet='fund')
        require(signed['complete'], 'funding signature')
        body = bytes.fromhex(signed['hex'])
        key = rpc('sendrawtransaction', signed['hex'])
        # Funding spends a legacy coinbase, making its full serialization equal to its stripped body.
        require(key == txid(body), 'expected stripped funding body')
        parents[key] = body
        deposits.append([{'txid': key, 'vout': i} for i in range(width)])
    return parents, deposits


def measure(rpc, parents, inputs, order, destination):
    psbt = rpc('createpsbt', inputs, [{destination: btc(len(inputs) * PAYMENT - FEE)}])
    base = base64.b64decode(psbt, validate=True)
    ids = [entry['txid'] for entry in inputs]
    bodies = [parents[key] for key in dict.fromkeys(ids)]
    full = attach(base, parents, ids, 1)
    packed = bundle(base, bodies)
    full_gz = gzip.compress(full, compresslevel=6, mtime=0)
    packed_gz = gzip.compress(packed, compresslevel=6, mtime=0)
    require(gzip.decompress(full_gz) == full, 'gzip PSBT round trip')
    recovered = restore(gzip.decompress(packed_gz), rpc)
    require(recovered == full, 'single-copy PSBT round trip')
    for changed, reason in ((bundle(base, bodies[:-1]), 'funding body count'), (packed[:-1], 'truncated field'), (packed + b'!', 'trailing bundle bytes')):
        try:
            restore(changed, rpc)
        except ValueError as error:
            require(str(error) == reason, f'unexpected rejection: {error}')
        else:
            raise ValueError('incomplete or trailing transport accepted')
    decoded = rpc('decodepsbt', b64(recovered))
    require([entry['non_witness_utxo']['txid'] for entry in decoded['inputs']] == ids, 'Core decoded different parents')
    require(Decimal(str(decoded['fee'])) * COIN == FEE, 'Core prevout fee mismatch')
    processed = rpc('walletprocesspsbt', b64(recovered), wallet='signer')
    final = rpc('finalizepsbt', processed['psbt'])
    require(final['complete'], 'sweep signing incomplete')
    admission = rpc('testmempoolaccept', [final['hex']])[0]
    require(admission.get('allowed') is True and admission['txid'] == decoded['tx']['txid'], f'sweep admission: {admission}')
    return {'parents': len(parents), 'inputs': len(inputs), 'input_order': order, 'distinct_funding_body_bytes': sum(map(len, bodies)), 'input_weighted_funding_body_bytes': sum(len(parents[key]) for key in ids), 'unsigned_psbt_bytes': len(base), 'full_psbt_bytes': len(full), 'full_psbt_gzip_bytes': len(full_gz), 'single_copy_bundle_bytes': len(packed), 'single_copy_bundle_gzip_bytes': len(packed_gz), 'gzip_savings_from_sharing_bytes': len(full_gz) - len(packed_gz), 'psbt_sha256': hashlib.sha256(full).hexdigest(), 'sweep_txid': admission['txid'], 'admitted_vsize': admission['vsize'], 'fee_sat': FEE}


def experiment(rpc):
    core = rpc('getnetworkinfo')['subversion']
    rpc('createwallet', 'fund')
    rpc('createwallet', 'signer')
    change = rpc('getnewaddress', '', 'legacy', wallet='fund')
    rpc('generatetoaddress', 180, change)
    coins = iter(sorted(rpc('listunspent', 101, wallet='fund'), key=lambda item: (item['txid'], item['vout'])))
    addresses = [rpc('getnewaddress', '', 'bech32m', wallet='signer') for _ in range(64)]
    destination = rpc('getnewaddress', '', 'bech32m', wallet='signer')
    rows = []
    for count in (1, 8, 64):
        parents, deposits = make_parents(rpc, coins, addresses, change, count)
        block = rpc('generatetoaddress', 1, change)[0]
        require(set(parents) <= set(rpc('getblock', block, 1)['tx']), 'funding confirmation')
        rows.append(measure(rpc, parents, [item for group in deposits for item in group], 'grouped', destination))
        if count == 8:
            rows.append(measure(rpc, parents, [item for group in zip(*deposits) for item in group], 'interleaved', destination))
    return {'schema': 'sitoshi/sweep-psbt-funding-body-compression/1', 'result': 'PASS', 'core': core, 'verify_cmd': VERIFY, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'compression': {'format': 'gzip', 'level': 6, 'mtime': 0, 'zlib_runtime': zlib.ZLIB_RUNTIME_VERSION}, 'scope': 'Binary transport including framing. Fresh regtest keys and transactions on each run. Block proofs, base64 RPC overhead, signing time and device RAM are outside the byte counts.', 'cases': rows}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-psbt-body-') as temp:
        process, rpc = start_node(Path(temp))
        try:
            result = experiment(rpc)
        finally:
            stop_node(process)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=DATASET.parent, delete=False) as output:
        staged = Path(output.name)
        try:
            json.dump(result, output, indent=2)
            output.write('\n')
            output.flush()
            os.fsync(output.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        os.replace(staged, DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps({'result': result['result'], 'core': result['core'], 'dataset': 'benchmarks/' + DATASET.name, 'cases': result['cases']}))


if __name__ == '__main__':
    main()
