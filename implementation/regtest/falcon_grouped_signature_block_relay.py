"""Compare lossless transport of Falcon signatures on one mined Bitcoin Core block.

Run with the council's liboqs Python interpreter and bitcoind on PATH. All keys
and coins are fresh regtest fixtures. The v2 witness program is a carrier.
The receipt's verifier enforces the experimental payment authorization.
"""
import base64
import hashlib
import io
import json
import os
import platform
import shutil
import socket
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from decimal import Decimal, localcontext
from pathlib import Path

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'falcon_grouped_signature_block_relay.json'
SUITE = 'Falcon-padded-512'
COUNT = 256
VALUE = 100_000
SPEND_FEE = 1_000
FUND_FEE = 100_000
DEGREE = 512
PK_BYTES = 897
SIG_BYTES = 666
NONCE = 40
SIG_HEADER = b'\x39'
WIDTHS = (0, 1, 16, 64, 256)
BITS = 14
TOTAL = 1 << BITS
LOWER = 1 << 23
MAGIC = b'SFR1'


def check(ok, why):
    if not ok:
        raise ValueError(why)


def sha(data):
    return hashlib.sha256(data).digest()


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def cs(n):
    if 0 <= n < 253:
        return bytes([n])
    for tag, size in ((253, 2), (254, 4), (255, 8)):
        if 0 <= n < 1 << (8 * size):
            return bytes([tag]) + n.to_bytes(size, 'little')
    raise ValueError('CompactSize out of range')


def field(b):
    return cs(len(b)) + b


def take(r, n):
    b = r.read(n)
    check(len(b) == n, 'short relay field')
    return b


def number(r):
    tag = take(r, 1)[0]
    if tag < 253:
        return tag
    tail = take(r, {253: 2, 254: 4, 255: 8}[tag])
    n = int.from_bytes(tail, 'little')
    check(cs(n) == bytes([tag]) + tail, 'noncanonical CompactSize')
    return n


def read_field(r):
    return take(r, number(r))


def model():
    # One public distribution for every block. Each symbol is a signed
    # coefficient divided by 16 with floor rounding. Reserve one tick per bin.
    with localcontext() as ctx:
        ctx.prec = 50
        mids = [Decimal(16 * (i - 128)) + Decimal('7.5') for i in range(256)]
        weights = [(-x * x / Decimal(2 * 165**2)).exp() for x in mids]
        scale = Decimal(TOTAL - 256) / sum(weights)
        shares = [w * scale for w in weights]
        freq = [1 + int(s) for s in shares]
        order = sorted(range(256), key=lambda i: (-(shares[i] - int(shares[i])), i))
        for i in order[:TOTAL - sum(freq)]:
            freq[i] += 1
    starts, slots = [], []
    for i, f in enumerate(freq):
        starts.append(len(slots))
        slots.extend([i] * f)
    check(len(slots) == TOTAL, 'probability table')
    return freq, starts, bytes(slots)


FREQ, START, SLOT = model()


def entropy_encode(symbols):
    state = LOWER
    emitted = bytearray()
    for s in reversed(symbols):
        f = FREQ[s]
        limit = ((LOWER >> BITS) << 8) * f
        while state >= limit:
            emitted.append(state & 255)
            state >>= 8
        state = ((state // f) << BITS) + state % f + START[s]
    return u32(state) + emitted[::-1]


def entropy_decode(stream, count):
    r = io.BytesIO(stream)
    state = int.from_bytes(take(r, 4), 'little')
    check(LOWER <= state < LOWER * 256, 'initial entropy state')
    symbols = bytearray()
    for _ in range(count):
        slot = state & (TOTAL - 1)
        s = SLOT[slot]
        symbols.append(s)
        state = FREQ[s] * (state >> BITS) + slot - START[s]
        while state < LOWER:
            state = (state << 8) | take(r, 1)[0]
    check(state == LOWER and not r.read(1), 'entropy stream termination')
    return symbols


def falcon_coefficients(sig):
    check(len(sig) == SIG_BYTES and sig[:1] == SIG_HEADER, 'padded Falcon header')
    body = sig[1 + NONCE:]
    value = int.from_bytes(body, 'big')
    left = 8 * len(body)
    coeff = []
    for _ in range(DEGREE):
        check(left >= 9, 'short Falcon coefficient')
        left -= 8
        sign_low = (value >> left) & 255
        mag = sign_low & 127
        while True:
            check(left > 0, 'missing Falcon terminator')
            left -= 1
            if (value >> left) & 1:
                break
            mag += 128
            check(mag <= 2047, 'Falcon magnitude')
        check(mag or sign_low < 128, 'negative zero')
        coeff.append(-mag if sign_low >= 128 else mag)
    check(value & ((1 << left) - 1) == 0, 'nonzero signature padding')
    return coeff


def make_signature(nonce, coeff):
    check(len(nonce) == NONCE and len(coeff) == DEGREE, 'signature dimensions')
    value = bits = 0
    for x in coeff:
        mag = abs(x)
        check(mag <= 2047, 'decoded coefficient outside Falcon range')
        sign_low = (128 if x < 0 else 0) + (mag & 127)
        width = 1 + (mag >> 7)
        value = (((value << 8) | sign_low) << width) | 1
        bits += 8 + width
    size = (bits + 7) // 8
    check(size <= SIG_BYTES - 1 - NONCE, 'decoded signature exceeds padded size')
    data = (value << (8 * size - bits)).to_bytes(size, 'big')
    return (SIG_HEADER + nonce + data).ljust(SIG_BYTES, b'\0')


def split_coeff(coeff):
    high = bytes(x // 16 + 128 for x in coeff)
    low = bytes(((a & 15) << 4) | (b & 15) for a, b in zip(coeff[::2], coeff[1::2]))
    return high, low


def join_coeff(high, low):
    check(len(high) == DEGREE and len(low) == DEGREE // 2, 'limb counts')
    digits = [v for b in low for v in (b >> 4, b & 15)]
    return [16 * (h - 128) + d for h, d in zip(high, digits)]


def selftest():
    for v in (0, 252, 253, 65535, 65536, 2**32):
        check(number(io.BytesIO(cs(v))) == v, 'CompactSize round trip')
    for symbols in (b'', bytes(range(256)) * 4, b'\x80' * DEGREE):
        encoded = entropy_encode(symbols)
        check(entropy_decode(encoded, len(symbols)) == symbols, 'entropy round trip')
        for bad in (encoded[:-1], encoded + b'\0'):
            try:
                entropy_decode(bad, len(symbols))
            except ValueError:
                continue
            raise ValueError('incomplete or extended entropy stream accepted')
    coeff = ([-2047, -128, -16, -1, 0, 15, 127, 2047] + [0] * DEGREE)[:DEGREE]
    check(join_coeff(*split_coeff(coeff)) == coeff, 'signed nibble boundaries')
    check(falcon_coefficients(make_signature(bytes(NONCE), coeff)) == coeff, 'Falcon bit order')


def pub_script(key):
    return b'\x52\x20' + sha(key)


def fixture_message(stripped, spk):
    tag = sha(b'Sitoshi/FalconRelayFixture/v1')
    return sha(tag + tag + stripped + u64(VALUE) + field(spk))


def outpoint(txid, n):
    return bytes.fromhex(txid)[::-1] + u32(n)


def tx(prev, outputs):
    txin = prev + b'\x00' + u32(0xffffffff)
    txout = b''.join(u64(amount) + field(spk) for amount, spk in outputs)
    return u32(2) + b'\x01' + txin + cs(len(outputs)) + txout + u32(0)


def with_witness(stripped, sig, key):
    witness = b'\x02' + field(sig) + field(key)
    return stripped[:4] + b'\x00\x01' + stripped[4:-4] + witness + stripped[-4:]


def frame(prefix, records, width):
    # Fixed-width key and nonce cost the same in all arms. Mode zero sends
    # the original, zero-trimmed coefficient body with an explicit length.
    out = bytearray(MAGIC + bytes([WIDTHS.index(width)]) + field(prefix) + cs(len(records)))
    highs = []
    for stripped, key, sig in records:
        out.extend(field(stripped) + key + sig[1:1 + NONCE])
        if width:
            high, low = split_coeff(falcon_coefficients(sig))
            out.extend(low)
            highs.append(high)
        else:
            out.extend(field(sig[1 + NONCE:].rstrip(b'\0')))
    if width:
        for i in range(0, len(highs), width):
            out.extend(field(entropy_encode(b''.join(highs[i:i + width]))))
    return bytes(out)


def receive(packet, funding, verifier):
    r = io.BytesIO(packet)
    check(take(r, len(MAGIC)) == MAGIC, 'relay magic')
    mode = take(r, 1)[0]
    check(mode < len(WIDTHS), 'unknown relay mode')
    width = WIDTHS[mode]
    prefix = read_field(r)
    count = number(r)
    check(count == len(funding), 'unexpected payment count')
    rows = []
    for _ in range(count):
        stripped, key, nonce = read_field(r), take(r, PK_BYTES), take(r, NONCE)
        payload = take(r, DEGREE // 2) if width else read_field(r)
        rows.append((stripped, key, nonce, payload))
    restored = bytearray(prefix)
    seen = set()
    step = width or 1
    for i in range(0, count, step):
        group = rows[i:i + step]
        highs = entropy_decode(read_field(r), DEGREE * len(group)) if width else b''
        for j, (stripped, key, nonce, payload) in enumerate(group):
            if width:
                h = highs[j * DEGREE:(j + 1) * DEGREE]
                sig = make_signature(nonce, join_coeff(h, payload))
            else:
                check(0 < len(payload) <= SIG_BYTES - 1 - NONCE and payload[-1] != 0, 'trimmed body')
                sig = (SIG_HEADER + nonce + payload).ljust(SIG_BYTES, b'\0')
            check(stripped[:5] == u32(2) + b'\x01', 'fixture transaction shape')
            prev = stripped[5:41]
            check(prev in funding and prev not in seen, 'unexpected or repeated input')
            spk = funding[prev]
            check(pub_script(key) == spk, 'funding commitment')
            check(verifier.verify(fixture_message(stripped, spk), sig, key), 'payment authorization')
            seen.add(prev)
            restored.extend(with_witness(stripped, sig, key))
    check(len(seen) == len(funding) and not r.read(1), 'payment coverage or trailing data')
    return bytes(restored)


class Node:
    def __init__(self, directory):
        self.directory = Path(directory)
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0))
            self.port = s.getsockname()[1]
        daemon = shutil.which('bitcoind')
        check(daemon, 'bitcoind required on PATH')
        self.log = (self.directory / 'process.log').open('wb')
        self.process = subprocess.Popen([daemon, '-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-printtoconsole=1', '-datadir=' + directory, '-rpcport=' + str(self.port)], stdout=self.log, stderr=subprocess.STDOUT)

    def rpc(self, method, *params, wallet=False):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        url = 'http://127.0.0.1:' + str(self.port) + ('/wallet/receipt' if wallet else '/')
        headers = {'Authorization': 'Basic ' + base64.b64encode(cookie).decode(), 'Content-Type': 'application/json'}
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        req = urllib.request.Request(url, data=body, headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=45) as response:
                answer = json.loads(response.read(), parse_float=Decimal)
        except urllib.error.HTTPError as e:
            raise RuntimeError(method + ' ' + e.read().decode()) from e
        check(answer.get('error') is None, method + ' ' + str(answer.get('error')))
        return answer['result']

    def ready(self):
        deadline = time.monotonic() + 30
        while time.monotonic() < deadline:
            check(self.process.poll() is None, 'bitcoind exited during startup')
            try:
                return self.rpc('getnetworkinfo')['subversion']
            except (OSError, RuntimeError):
                time.sleep(0.15)
        raise TimeoutError('regtest RPC startup')

    def close(self):
        try:
            if self.process.poll() is None:
                self.process.terminate()
                try:
                    self.process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    self.process.kill()
                    self.process.wait()
        finally:
            self.log.close()


def benchmark(node, verifier):
    core_version = node.ready()
    node.rpc('createwallet', 'receipt')
    address = node.rpc('getnewaddress', '', 'bech32m', wallet=True)
    pay_script = bytes.fromhex(node.rpc('getaddressinfo', address, wallet=True)['scriptPubKey'])
    node.rpc('generatetoaddress', 101, address)
    coin = next(c for c in node.rpc('listunspent', 1, wallet=True) if c['spendable'])
    available = int(Decimal(coin['amount']) * 100_000_000)
    check(available > COUNT * VALUE + FUND_FEE, 'funding amount')
    # Key generation precedes funding. Each signer is used for exactly one spend.
    keys = []
    for _ in range(COUNT):
        with oqs.Signature(SUITE) as signer:
            key = signer.generate_keypair()
            check(len(key) == PK_BYTES, 'Falcon public-key length')
            keys.append((key, signer.export_secret_key()))
    check(len({k for k, _ in keys}) == COUNT, 'distinct funding keys')
    outputs = [(VALUE, pub_script(k)) for k, _ in keys]
    outputs.append((available - COUNT * VALUE - FUND_FEE, pay_script))
    unsigned = tx(outpoint(coin['txid'], coin['vout']), outputs)
    signed = node.rpc('signrawtransactionwithwallet', unsigned.hex(), wallet=True)
    check(signed['complete'], 'wallet funding signature')
    fund_hash = node.rpc('generateblock', address, [signed['hex']])['hash']
    fund = node.rpc('decoderawtransaction', signed['hex'])
    fid = fund['txid']
    check(node.rpc('getblock', fund_hash, 1)['tx'][1:] == [fid], 'mined funding transaction')
    funding, records, control_rejections = {}, [], 0
    for i, (key, secret) in enumerate(keys):
        prev = outpoint(fid, i)
        funded = fund['vout'][i]
        spk = bytes.fromhex(funded['scriptPubKey']['hex'])
        check(spk == pub_script(key) and int(funded['value'] * 100_000_000) == VALUE, 'funded output')
        funding[prev] = spk
        stripped = tx(prev, [(VALUE - SPEND_FEE, pay_script)])
        other = tx(prev, [(VALUE - SPEND_FEE - 1, pay_script)])
        with oqs.Signature(SUITE, secret_key=secret) as signer:
            sig = signer.sign(fixture_message(stripped, spk))
        check(len(sig) == SIG_BYTES and sig[:1] == SIG_HEADER, 'signature profile')
        check(verifier.verify(fixture_message(stripped, spk), sig, key), 'baseline valid signature')
        check(not verifier.verify(fixture_message(other, spk), sig, key), 'changed output accepted')
        control_rejections += 1
        records.append((stripped, key, sig))
    raw_payments = [with_witness(t, s, k) for t, k, s in records]
    block_hash = node.rpc('generateblock', address, [t.hex() for t in raw_payments])['hash']
    block = bytes.fromhex(node.rpc('getblock', block_hash, 0))
    info = node.rpc('getblock', block_hash, 1)
    tx_tail = b''.join(raw_payments)
    check(info['nTx'] == COUNT + 1 and block.endswith(tx_tail), 'mined payment order and witnesses')
    check(sha(sha(block[:80]))[::-1].hex() == block_hash, 'block header identity')
    prefix = block[:-len(tx_tail)]
    arms = []
    for width in WIDTHS:
        packet = frame(prefix, records, width)
        restored = receive(packet, funding, verifier)
        check(restored == block, 'decoded block differs from Bitcoin Core')
        arms.append({'group_width': width, 'format': 'trimmed' if width == 0 else 'signed_bin_rans', 'relay_B': len(packet), 'saved_vs_raw_block_B': len(block) - len(packet), 'restored_signatures_verified': COUNT, 'packet_sha256': sha(packet).hex()})
    trim, singleton = arms[0]['relay_B'], arms[1]['relay_B']
    for arm in arms:
        arm['saved_vs_trimmed_B'] = trim - arm['relay_B']
        arm['saved_vs_singleton_rans_B'] = singleton - arm['relay_B']
    return {'status': 'PASS', 'suite': SUITE, 'bitcoin_core': core_version, 'oqs_version': oqs.oqs_version(), 'machine': platform.machine(), 'payment_count': COUNT, 'canonical_block_B': len(block), 'canonical_block_weight_WU': info['weight'], 'coinbase_and_header_prefix_B': len(prefix), 'block_hash': block_hash, 'canonical_block_sha256': sha(block).hex(), 'funding_txid': fid, 'changed_payment_rejections': control_rejections, 'funding_fee_sat': FUND_FEE, 'each_payment_fee_sat': SPEND_FEE, 'frequency_table_sha256': sha(b''.join(struct.pack('<H', f) for f in FREQ)).hex(), 'arms': arms, 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'scope': 'Complete application relay frames for an all-Falcon regtest block. All arms carry full public keys and use the same included stock coinbase and header. Core mines the future witness-version carrier. The separate receipt verifier checks the experimental fixture digest and key commitment. Transport headers, negotiation, production consensus validation, cryptographic aggregation and CPU pricing are outside this measurement.'}


def main():
    selftest()
    with tempfile.TemporaryDirectory(prefix='sitoshi-falcon-relay-') as tmp:
        node = Node(tmp)
        try:
            with oqs.Signature(SUITE) as verifier:
                report = benchmark(node, verifier)
        finally:
            node.close()
    DATA.parent.mkdir(exist_ok=True)
    staged = None
    try:
        with tempfile.NamedTemporaryFile('w', dir=DATA.parent, prefix=DATA.stem + '.', suffix='.tmp', delete=False, encoding='utf-8') as f:
            staged = Path(f.name)
            json.dump(report, f, indent=2, sort_keys=True)
            f.write('\n')
        check(json.loads(staged.read_text(encoding='utf-8')) == report, 'dataset readback')
        os.replace(staged, DATA)
    finally:
        if staged is not None and staged.exists():
            staged.unlink()
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
