"""Measure lossless delivery of a mined Taproot sweep with detached UOV approvals.

Run from the repository root. The packed format is scoped to one P2TR output,
empty scriptSigs, a common sequence and one 64-byte witness per input. The
receiver needs the enrolled UOV keys for all three delivery formats. Decoding
the Bitcoin transaction itself requires no funding-key or outpoint dictionary.
"""
import base64
import hashlib
import io
import json
import os
import platform
import shutil
import socket
import statistics
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
import zlib
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path

import oqs


OWNERS = 256
LIMIT = 50_000
SUITE = 'OV-Is-pkc'
DATASET = Path('benchmarks/uov_signed_sweep_lossless_delivery.json')
FRAME = b'SWP1'
APPROVALS = b'UOV1'
SAT = 100_000_000


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def le(value, width):
    return value.to_bytes(width, 'little')


def compact(value):
    check(0 <= value < 2**64, 'CompactSize out of range')
    if value < 253:
        return bytes([value])
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if value < 1 << (8 * width):
            return bytes([tag]) + le(value, width)


def take(reader, n):
    data = reader.read(n)
    check(len(data) == n, 'truncated field')
    return data


def read_compact(reader):
    tag = take(reader, 1)[0]
    if tag < 253:
        return tag
    width = {253: 2, 254: 4, 255: 8}[tag]
    data = take(reader, width)
    value = int.from_bytes(data, 'little')
    check(compact(value) == bytes([tag]) + data, 'noncanonical CompactSize')
    return value


def pack_tx(tx):
    vin = tx['vin']
    check(1 <= len(vin) <= 1024 and len(tx['vout']) == 1, 'input or output count outside profile')
    seq = vin[0]['sequence']
    out = tx['vout'][0]
    script = bytes.fromhex(out['scriptPubKey']['hex'])
    check(len(script) == 34 and script[:2] == b'\x51\x20', 'output outside P2TR profile')
    amount = out['value'] * SAT
    check(amount == int(amount), 'fractional satoshi')
    header = FRAME + int(tx['version']).to_bytes(4, 'little', signed=True)
    data = bytearray(header + le(seq, 4) + le(tx['locktime'], 4) + compact(len(vin)))
    data.extend(le(int(amount), 8) + script[2:])
    for item in vin:
        check(item['scriptSig']['hex'] == '' and item['sequence'] == seq, 'input outside shared-field profile')
        witness = item['txinwitness']
        check(len(witness) == 1 and len(witness[0]) == 128, 'input outside 64-byte witness profile')
        data.extend(bytes.fromhex(item['txid'])[::-1] + compact(item['vout']) + bytes.fromhex(witness[0]))
    return bytes(data)


def unpack_tx(frame):
    reader = io.BytesIO(frame)
    check(take(reader, 4) == FRAME, 'unexpected transport version')
    version, seq, lock = (take(reader, 4) for _ in range(3))
    count = read_compact(reader)
    check(1 <= count <= 1024, 'input count outside profile')
    value, output_key = take(reader, 8), take(reader, 32)
    inputs, witnesses = bytearray(), bytearray()
    for _ in range(count):
        prev_hash, index = take(reader, 32), read_compact(reader)
        check(index <= 0xffffffff, 'outpoint index exceeds uint32')
        inputs.extend(prev_hash + le(index, 4) + b'\x00' + seq)
        witnesses.extend(b'\x01\x40' + take(reader, 64))
    check(reader.read(1) == b'', 'trailing transport bytes')
    return b''.join((version, b'\x00\x01', compact(count), inputs, b'\x01', value, b'\x22\x51\x20', output_key, witnesses, lock))


def must_reject(fn, arg):
    try:
        fn(arg)
    except ValueError:
        return
    raise AssertionError('decoder accepted a malformed fixture')


def codec_tests():
    for n in (0, 1, 252, 253, 65535, 65536, 2**32 - 1, 2**32):
        check(read_compact(io.BytesIO(compact(n))) == n, 'CompactSize round trip')
    must_reject(read_compact, io.BytesIO(bytes.fromhex('fdfc00')))
    # Synthetic serialization controls exercise output positions absent from the mined coinbases.
    prev = bytes(range(32))
    sig = bytes(range(64))
    for n in (0, 252, 253, 65535, 65536, 0xffffffff):
        vin = {'txid': prev[::-1].hex(), 'vout': n, 'sequence': 7, 'scriptSig': {'hex': ''}, 'txinwitness': [sig.hex()]}
        tx = {'version': 2, 'locktime': 9, 'vin': [vin], 'vout': [{'value': Decimal('0.00000011'), 'scriptPubKey': {'hex': '5120' + 'aa' * 32}}]}
        frame = pack_tx(tx)
        expected = bytes.fromhex('02000000000101') + prev + le(n, 4) + bytes.fromhex('0007000000010b00000000000000225120') + b'\xaa' * 32 + b'\x01\x40' + sig + le(9, 4)
        check(unpack_tx(frame) == expected, 'Bitcoin serialization control disagrees')
        must_reject(unpack_tx, frame[:-1])
        must_reject(unpack_tx, frame + b'\x00')


@contextmanager
def node():
    binary = shutil.which('bitcoind')
    check(binary is not None, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-uov-wire-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        proc = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0', '-printtoconsole=0', '-fallbackfee=0.0002', f'-datadir={tmp}', f'-rpcport={port}'], stdout=subprocess.DEVNULL)
        cookie = Path(tmp, 'regtest', '.cookie')
        def rpc(method, *params, wallet=False):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            uri = f'http://127.0.0.1:{port}/' + ('wallet/sweep' if wallet else '')
            req = urllib.request.Request(uri, json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode(), {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urllib.request.urlopen(req, timeout=90) as response:
                    reply = json.loads(response.read(), parse_float=Decimal)
            except urllib.error.HTTPError as error:
                raise RuntimeError(f'{method}: {error.read().decode()}') from error
            check(reply['error'] is None, str(reply['error']))
            return reply['result']
        try:
            deadline = time.monotonic() + 45
            while True:
                try:
                    rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if proc.poll() is not None or time.monotonic() > deadline:
                        raise
                    time.sleep(0.15)
            rpc('createwallet', 'sweep')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except (OSError, RuntimeError):
                    proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def mined_fixture(rpc):
    def address():
        return rpc('getnewaddress', '', 'bech32m', wallet=True)
    miner = address()
    addresses = []
    for _ in range(OWNERS):
        addr = address()
        addresses.append(addr)
        rpc('generatetoaddress', 1, addr)
    rpc('generatetoaddress', 100, miner)
    coins = rpc('listunspent', 100, 9999999, addresses, wallet=True)
    coins.sort(key=lambda c: (c['txid'], c['vout']))
    check(len(coins) == OWNERS and {c['address'] for c in coins} == set(addresses), 'incomplete funded roster')
    check(len({c['txid'] for c in coins}) == len({c['scriptPubKey'] for c in coins}) == OWNERS, 'funding txid or key reused')
    inputs = [{'txid': c['txid'], 'vout': c['vout'], 'sequence': 0xfffffffd} for c in coins]
    fee_sat = 50000
    payout = sum(int(c['amount'] * SAT) for c in coins) - fee_sat
    unsigned = rpc('createrawtransaction', inputs, {address(): format(Decimal(payout) / SAT, '.8f')})
    signed = rpc('signrawtransactionwithwallet', unsigned, [], 'DEFAULT', wallet=True)
    check(signed['complete'], 'Bitcoin wallet signing incomplete')
    raw = bytes.fromhex(signed['hex'])
    tx = rpc('decoderawtransaction', raw.hex())
    frame = pack_tx(tx)
    reconstructed = unpack_tx(frame)
    check(reconstructed == raw, 'reconstructed signed bytes differ')
    decoded = rpc('decoderawtransaction', reconstructed.hex())
    accepted = rpc('testmempoolaccept', [reconstructed.hex()])[0]
    check(accepted['allowed'] and accepted['wtxid'] == tx['hash'] == decoded['hash'], str(accepted))
    txid = rpc('sendrawtransaction', reconstructed.hex())
    block = rpc('generatetoaddress', 1, miner)[0]
    mined = bytes.fromhex(rpc('getrawtransaction', txid, False, block))
    check(mined == raw and txid == tx['txid'], 'block receipt differs')
    receipt = {'bitcoin_core': rpc('getnetworkinfo')['subversion'], 'funding_type': 'distinct mature regtest coinbases', 'unique_funding_txids': len({c['txid'] for c in coins}), 'funding_vouts': sorted({c['vout'] for c in coins}), 'fee_sat': fee_sat, 'txid': txid, 'wtxid': tx['hash'], 'block_hash': block, 'weight_wu': tx['weight'], 'vsize': tx['vsize'], 'mined_bytes': len(mined)}
    return mined, frame, receipt


def measure(fn, data, expected, repetitions):
    times = []
    for _ in range(repetitions):
        start = time.thread_time_ns()
        got = fn(data)
        times.append(time.thread_time_ns() - start)
        check(got == expected, 'timed output differs')
    return {'thread_ns': times, 'median_thread_ns': statistics.median(times)}


def transcript(raw, roster_digest):
    return sha(b'Sitoshi/UOV-sweep-delivery/v1\x00' + roster_digest + sha(raw))


def approvals(raw):
    # Sign only after establishing the ordered roster. These ephemeral secrets are never persisted.
    keys, secrets = [], []
    for _ in range(OWNERS):
        with oqs.Signature(SUITE) as signer:
            keys.append(signer.generate_keypair())
            secrets.append(signer.export_secret_key())
    check(len(set(keys)) == OWNERS and len({len(key) for key in keys}) == 1, 'unexpected UOV roster')
    roster_digest = sha(b''.join(keys))
    digest = transcript(raw, roster_digest)
    sigs = []
    for i, secret in enumerate(secrets):
        with oqs.Signature(SUITE, secret_key=secret) as signer:
            sigs.append(signer.sign(digest + le(i, 4)))
    check(all(len(sig) == 96 for sig in sigs), 'UOV signature width changed')
    return keys, roster_digest, APPROVALS + le(OWNERS, 4) + b''.join(sigs)


def run():
    codec_tests()
    with node() as rpc:
        raw, frame, receipt = mined_fixture(rpc)
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    keys, roster_digest, packet = approvals(raw)
    # The fixed-width approval packet precedes the transaction in every uncompressed delivery.
    complete = packet + raw
    packed = packet + frame
    compressed = zlib.compress(complete, level=9)
    def expand(blob):
        check(blob[:4] == APPROVALS, 'wrong approval packet')
        count = int.from_bytes(blob[4:8], 'little')
        check(count == OWNERS, 'wrong roster length')
        split = 8 + count * 96
        return blob[:split] + unpack_tx(blob[split:])
    check(expand(packed) == zlib.decompress(compressed) == complete, 'delivery round trip')
    decoded_packet, decoded_tx = expand(packed)[:len(packet)], unpack_tx(frame)
    with oqs.Signature(SUITE) as verifier:
        def verify_all(blob):
            if len(blob) != 8 + 96 * len(keys) or blob[:8] != APPROVALS + le(len(keys), 4):
                return False
            digest = transcript(decoded_tx, roster_digest)
            return all(verifier.verify(digest + le(i, 4), blob[8 + 96*i:8 + 96*(i+1)], key) for i, key in enumerate(keys))
        check(verify_all(decoded_packet), 'stock verifier rejected mined fixture')
        sig0 = decoded_packet[8:104]
        digest = transcript(decoded_tx, roster_digest)
        other_lock = decoded_tx[:-4] + le(int.from_bytes(decoded_tx[-4:], 'little') ^ 1, 4)
        check(not verifier.verify(transcript(other_lock, roster_digest) + le(0, 4), sig0, keys[0]), 'approval did not bind locktime')
        check(not verifier.verify(digest + le(0, 4), sig0, keys[1]), 'approval did not bind owner')
        corrupt = bytearray(decoded_packet)
        corrupt[-1] ^= 1
        check(not verify_all(bytes(corrupt)), 'changed final approval accepted')
        verify_time = measure(verify_all, decoded_packet, True, 5)
    prior = sum(map(len, keys))
    modes = {}
    for name, blob in [('raw', complete), ('deflate_zlib_9', compressed), ('packed', packed)]:
        modes[name] = {'wire_bytes': len(blob), 'strictly_below_50000': len(blob) < LIMIT, 'bytes_saved_vs_raw': len(complete) - len(blob), 'wire_plus_raw_enrollment_keys_bytes': len(blob) + prior, 'sha256': sha(blob).hex()}
    return {'status': 'PASS', 'suite': SUITE, 'owners': OWNERS, 'cpu_affinity': sorted(os.sched_getaffinity(0)), 'python': platform.python_version(), 'liboqs_version': oqs.oqs_version(), 'zlib_version': zlib.ZLIB_RUNTIME_VERSION, 'bitcoin': receipt, 'prior_public_key_bytes': prior, 'ordered_roster_sha256': roster_digest.hex(), 'approval_packet_bytes': len(packet), 'approval_packet_sha256': sha(packet).hex(), 'packed_bitcoin_bytes': len(frame), 'encodings': modes, 'unpack_full_delivery': measure(expand, packed, complete, 21), 'inflate_full_delivery': measure(zlib.decompress, compressed, complete, 21), 'stock_verify_all': verify_time, 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'scope': 'Warm application transport. All formats assume the same authenticated UOV roster. The cold sum adds raw public keys only. One regtest wallet controls distinct Taproot keys. Bitcoin Core validates the ordinary Taproot witnesses. UOV approvals are detached. Packing changes neither transaction weight nor Bitcoin P2P serialization. Timings exclude enrollment, signing and network I/O.'}


def main():
    result = run()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, mode='w', encoding='utf-8', delete=False) as handle:
        temp = Path(handle.name)
        json.dump(result, handle, sort_keys=True, indent=2, allow_nan=False)
        handle.write('\n')
    try:
        check(json.loads(temp.read_bytes()) == result, 'dataset round trip failed')
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': result['status'], 'dataset': str(DATASET), 'dataset_sha256': sha(DATASET.read_bytes()).hex(), 'encodings': result['encodings'], 'weight_wu': result['bitcoin']['weight_wu'], 'prior_public_key_bytes': result['prior_public_key_bytes'], 'packed_decode_median_ns': result['unpack_full_delivery']['median_thread_ns'], 'stock_verify_256_median_ns': result['stock_verify_all']['median_thread_ns']}), flush=True)


if __name__ == '__main__':
    main()
