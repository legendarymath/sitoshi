"""Measure local and external receipt storage for two conflicting Taproot sweeps.

The current local manifest is assumed authentic and rollback-protected. Its bytes
are counted here. Physical storage overhead and counter endurance are unmeasured.
Core validates the Taproot spends. ML-DSA authenticates a detached wallet receipt.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sit_bip_0103_external_receipt_recovery.json'
ALG = 'ML-DSA-44'
INPUTS = 32
FEES = (4000, 10280)
CAP = 10280
SLOT = 8192
SAT = Decimal(100000000)
PK_BYTES = 1312
SIG_BYTES = 2420
# The shared header commits to the budget, reservation, key and full prevouts.
PREFIX = struct.Struct('<4sQQH')
PREVOUT = struct.Struct('<32sIQ34s')
REFERENCE = struct.Struct('<Q32s')
INLINE = struct.Struct('<QI')
U32 = struct.Struct('<I')
DOMAIN = b'Sitoshi/0103/archived-wallet-receipt/v1\x00'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def sats(value):
    amount = Decimal(str(value)) * SAT
    require(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


def message(header, fee, tx):
    return DOMAIN + digest(header) + struct.pack('<Q', fee) + digest(tx)


def unpack_receipt(blob):
    require(len(blob) >= U32.size, 'short receipt')
    size, = U32.unpack_from(blob)
    require(size > 0 and len(blob) == U32.size + size + SIG_BYTES, 'receipt framing')
    return blob[U32.size:U32.size + size], blob[U32.size + size:]


def recover(manifest_path, archive):
    manifest = manifest_path.read_bytes()
    magic, cap, reserved, count = PREFIX.unpack_from(manifest)
    require(magic == b'SER1' and count == INPUTS and reserved <= cap, 'manifest header')
    end = PREFIX.size + PK_BYTES + count * PREVOUT.size
    require(len(manifest) == end + 2 * REFERENCE.size, 'manifest framing')
    header = manifest[:end]
    pk = header[PREFIX.size:PREFIX.size + PK_BYTES]
    entries = list(REFERENCE.iter_unpack(manifest[end:]))
    require(max(fee for fee, _ in entries) == reserved, 'reservation mismatch')
    records = []
    with oqs.Signature(ALG) as verifier:
        for fee, identity in entries:
            path = archive / identity.hex()
            try:
                with path.open('rb') as stream:
                    blob = stream.read(65537)
            except FileNotFoundError:
                records.append({'status': 'missing'})
                continue
            if len(blob) > 65536 or digest(blob) != identity:
                records.append({'status': 'integrity'})
                continue
            tx, signature = unpack_receipt(blob)
            require(verifier.verify(message(header, fee, tx), signature, pk), 'detached signature')
            records.append({'status': 'available', 'receipt_hex': blob.hex()})
    return {'reserved_sat': reserved, 'records': records}


def reopen(manifest, archive):
    result = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--recover', str(manifest), str(archive)], capture_output=True, text=True, timeout=30)
    require(result.returncode == 0, result.stderr[-2000:])
    # liboqs-python may print a startup notice on stdout.
    return json.loads(result.stdout.strip().splitlines()[-1])


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for base in (Path('/workspace/sitoshi'), Path('/opt')):
        for pattern in ('bitcoin*/bin', 'tools/bitcoin*/bin', 'bin'):
            for directory in sorted(base.glob(pattern)):
                candidate = directory / name
                if candidate.is_file() and os.access(candidate, os.X_OK):
                    return str(candidate)
    raise FileNotFoundError(name)


@contextmanager
def node(directory):
    directory.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    args = ['-regtest', '-datadir=' + str(directory), '-rpcport=' + str(port)]
    cli = binary('bitcoin-cli')
    with (directory / 'startup.log').open('wb') as log:
        process = subprocess.Popen([binary('bitcoind'), *args, '-listen=0', '-connect=0', '-discover=0', '-fallbackfee=0.00020000'], stdout=log, stderr=subprocess.STDOUT)
        def rpc(method, *params, wallet=False):
            scope = ['-rpcwallet=receipts'] if wallet else []
            argv = [p if isinstance(p, str) else json.dumps(p) for p in params]
            run = subprocess.run([cli, *args, *scope, method, *argv], capture_output=True, text=True, timeout=30)
            if run.returncode:
                raise RuntimeError(method + ' ' + run.stderr[-1500:])
            value = run.stdout.strip()
            try:
                return json.loads(value, parse_float=Decimal)
            except json.JSONDecodeError:
                return value
        try:
            deadline = time.monotonic() + 40
            while True:
                if process.poll() is not None:
                    raise RuntimeError('regtest startup failed: ' + (directory / 'startup.log').read_text(errors='replace')[-1500:])
                try:
                    info = rpc('getblockchaininfo')
                    break
                except RuntimeError:
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            require(info['chain'] == 'regtest', 'unexpected chain')
            yield rpc
        finally:
            if process.poll() is None:
                try:
                    rpc('stop')
                    process.wait(timeout=15)
                except (RuntimeError, subprocess.TimeoutExpired):
                    process.kill()
                    process.wait()


def deposits(rpc):
    rpc('createwallet', 'receipts')
    def address():
        return rpc('getnewaddress', '', 'bech32m', wallet=True)
    miner = address()
    rpc('generatetoaddress', 101, miner)
    targets = {address(): '0.00100000' for _ in range(INPUTS)}
    funding = rpc('sendmany', '', targets, wallet=True)
    rpc('generatetoaddress', 1, miner)
    coins = sorted((c for c in rpc('listunspent', 1, wallet=True) if c['txid'] == funding and c.get('address') in targets), key=lambda c: c['vout'])
    require(len(coins) == INPUTS and len({c['address'] for c in coins}) == INPUTS, 'deposit coverage')
    return miner, address(), coins


def encode_coin(coin):
    script = bytes.fromhex(coin['scriptPubKey'])
    require(len(script) == 34 and script[:2] == b'\x51\x20', 'expected Taproot deposit')
    return PREVOUT.pack(bytes.fromhex(coin['txid'])[::-1], coin['vout'], sats(coin['amount']), script)


def issue(rpc, coins, destination):
    prevouts = b''.join(encode_coin(c) for c in coins)
    inputs = [{'txid': c['txid'], 'vout': c['vout'], 'sequence': 4294967293} for c in coins]
    total_sat = sum(sats(c['amount']) for c in coins)
    blobs, weights = [], []
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        require(len(pk) == PK_BYTES, 'provider key size')
        header = PREFIX.pack(b'SER1', CAP, max(FEES), len(inputs)) + pk + prevouts
        for fee in FEES:
            amount = format(Decimal(total_sat - fee) / SAT, '.8f')
            unsigned = rpc('createrawtransaction', inputs, [{destination: amount}])
            signed = rpc('signrawtransactionwithwallet', unsigned, wallet=True)
            require(signed['complete'], 'incomplete Taproot signatures')
            tx_hex = signed['hex']
            decoded = rpc('decoderawtransaction', tx_hex)
            require([(v['txid'], v['vout']) for v in decoded['vin']] == [(c['txid'], c['vout']) for c in coins], 'alternative input mismatch')
            require(all(len(v['txinwitness']) == 1 and len(bytes.fromhex(v['txinwitness'][0])) == 64 for v in decoded['vin']), 'expected default Taproot key spends')
            require(len(decoded['vout']) == 1 and decoded['vout'][0]['scriptPubKey']['address'] == destination, 'destination mismatch')
            admission, = rpc('testmempoolaccept', [tx_hex])
            require(admission.get('allowed') and sats(admission['fees']['base']) == fee <= CAP, 'Core admission or fee mismatch')
            tx = bytes.fromhex(tx_hex)
            signature = signer.sign(message(header, fee, tx))
            require(len(signature) == SIG_BYTES, 'provider signature size')
            blobs.append(U32.pack(len(tx)) + tx + signature)
            weights.append(decoded['weight'])
    return header, blobs, weights


def exercise(rpc, work):
    miner, destination, coins = deposits(rpc)
    header, blobs, weights = issue(rpc, coins, destination)
    archive = work / 'archive'
    archive.mkdir()
    paths = [archive / digest(blob).hex() for blob in blobs]
    for path, blob in zip(paths, blobs, strict=True):
        path.write_bytes(blob)
    manifest = work / 'current.manifest'
    manifest.write_bytes(header + b''.join(REFERENCE.pack(fee, digest(blob)) for fee, blob in zip(FEES, blobs, strict=True)))
    local_bytes = manifest.stat().st_size
    inline = header + b''.join(INLINE.pack(fee, len(blob)) + blob for fee, blob in zip(FEES, blobs, strict=True))
    require(local_bytes <= SLOT < len(inline), '8 KiB comparison failed')
    controls = {}
    for label, replacement, status in [('missing', None, 'missing'), ('truncated', blobs[1][:-1], 'integrity'), ('swapped', blobs[0], 'integrity')]:
        if replacement is None:
            paths[1].unlink()
        else:
            paths[1].write_bytes(replacement)
        state = reopen(manifest, archive)
        left, right = state['records']
        require(left['status'] == 'available' and bytes.fromhex(left['receipt_hex']) == blobs[0], 'intact sibling did not recover')
        require(right == {'status': status} and state['reserved_sat'] == CAP, 'unavailable receipt released bytes or budget')
        controls[label] = {'intact_receipts_recovered': 1, 'other_receipt': status, 'reserved_sat': state['reserved_sat']}
    paths[1].write_bytes(blobs[1])
    state = reopen(manifest, archive)
    require(state['reserved_sat'] == CAP, 'reservation on healthy reopen')
    recovered = [bytes.fromhex(r['receipt_hex']) for r in state['records']]
    require(recovered == blobs, 'exact receipt recovery failed')
    tx, _ = unpack_receipt(recovered[1])
    txid = rpc('sendrawtransaction', tx.hex())
    block_hash, = rpc('generatetoaddress', 1, miner)
    block = rpc('getblock', block_hash)
    stats = rpc('getblockstats', block['height'], ['blockhash', 'totalfee', 'txs'])
    require(stats['blockhash'] == block_hash and stats['txs'] == 2 and block['tx'][1:] == [txid], 'mined transaction identity')
    require(stats['totalfee'] == FEES[1], 'mined fee mismatch')
    return {'schema': 'sitoshi/0103/external-receipt-recovery/1', 'core_version': rpc('getnetworkinfo')['version'], 'inputs_per_alternative': len(coins), 'alternatives': len(blobs), 'fees_sat': list(FEES), 'weights_wu': weights, 'slot_bytes': SLOT, 'inline_local_bytes': len(inline), 'external_layout_local_bytes': local_bytes, 'shared_header_bytes': len(header), 'external_receipt_bytes': [p.stat().st_size for p in paths], 'local_headroom_bytes': SLOT - local_bytes, 'exact_receipts_after_reopen': len(recovered), 'controls': controls, 'mined_fee_sat': stats['totalfee'], 'mined_txid': txid, 'mined_blockhash': block_hash, 'scope': 'One fully conflicting pair, authenticated current local manifest assumed. Sizes are serialized payloads. Archive availability, physical rollback protection and on-chain ML-DSA enforcement are outside this measurement.'}


def main():
    if len(sys.argv) == 4 and sys.argv[1] == '--recover':
        print(json.dumps(recover(Path(sys.argv[2]), Path(sys.argv[3]))))
        return
    require(len(sys.argv) == 1, 'unexpected arguments')
    with tempfile.TemporaryDirectory(prefix='sitoshi-external-receipts-') as tmp:
        work = Path(tmp)
        with node(work / 'node') as rpc:
            result = exercise(rpc, work)
    result['source_sha256'] = digest(Path(__file__).read_bytes()).hex()
    payload = (json.dumps(result, sort_keys=True, indent=2) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as stream:
        staging = Path(stream.name)
    try:
        staging.write_bytes(payload)
        require(json.loads(staging.read_bytes()) == result, 'dataset round trip')
        os.replace(staging, DATASET)
    finally:
        staging.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': digest(payload).hex(), **result}, sort_keys=True))


if __name__ == '__main__':
    main()
