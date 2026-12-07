"""Compare Core UTXO snapshots across witness variants of one payment.

The annex is benchmark framing. Bitcoin Core checks the BIP341 key-path
signature on every input. liboqs checks the additional PQ authorizations.
Run from the repository root. Use only the disposable regtest created here.
"""
import hashlib
import json
import os
import socket
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path

import oqs


N_INPUTS = 8
SAT = 100_000_000
P = 2**256 - 2**32 - 977
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
GX = G[0].to_bytes(32, 'big')
SPK = b'\x51\x20' + GX
DESCRIPTOR = 'raw(' + SPK.hex() + ')'
OUTFILE = Path(__file__).resolve().parents[2] / 'benchmarks/pq_snapshot_witness_variants.json'
ALGORITHMS = {'falcon': 'Falcon-padded-512', 'ml': 'ML-DSA-44'}


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def le(number, width):
    return number.to_bytes(width, 'little')


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + le(n, width)
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


def mul_base(k):
    point, power = None, G
    while k:
        if k & 1:
            point = add(point, power)
        power = add(power, power)
        k >>= 1
    return point


def schnorr(message):
    # Public fixture secret 1, even-y G, BIP340 with zero auxiliary randomness.
    masked = bytes(a ^ b for a, b in zip((1).to_bytes(32, 'big'), tagged('BIP0340/aux', bytes(32))))
    k = int.from_bytes(tagged('BIP0340/nonce', masked + GX + message), 'big') % ORDER
    check(k != 0, 'zero nonce')
    x, y = mul_base(k)
    if y & 1:
        k = ORDER - k
    rx = x.to_bytes(32, 'big')
    challenge = int.from_bytes(tagged('BIP0340/challenge', rx + GX + message), 'big')
    return rx + ((k + challenge) % ORDER).to_bytes(32, 'big')


def sats(value):
    scaled = Decimal(value) * SAT
    check(scaled == scaled.to_integral_value(), 'fractional satoshi')
    return int(scaled)


class Payment:
    def __init__(self, coins):
        points = [bytes.fromhex(txid)[::-1] + le(index, 4) for txid, index, amount in coins]
        amounts = [amount for txid, index, amount in coins]
        seq = bytes.fromhex('ffffffff')
        version, self.lock = le(2, 4), bytes(4)
        output = le(sum(amounts) - 1000 * len(points), 8) + field(SPK)
        inputs = b''.join(point + b'\x00' + seq for point in points)
        self.body = compact(len(points)) + inputs + compact(1) + output
        self.version = version
        stripped = version + self.body + self.lock
        self.txid = sha(sha(stripped))[::-1].hex()
        self.prefix = (b'\x00\x00' + version + self.lock + sha(b''.join(points))
                       + sha(b''.join(le(amount, 8) for amount in amounts))
                       + sha(field(SPK) * len(points)) + sha(seq * len(points)) + sha(output))

    def digest(self, index, annex=None):
        suffix = bytes([int(annex is not None)]) + le(index, 4)
        if annex is not None:
            suffix += sha(field(annex))
        return tagged('TapSighash', self.prefix + suffix)

    def encode(self, annexes):
        witnesses = []
        for index, annex in enumerate(annexes):
            items = [schnorr(self.digest(index, annex))]
            if annex is not None:
                items.append(annex)
            witnesses.append(compact(len(items)) + b''.join(field(item) for item in items))
        return self.version + b'\x00\x01' + self.body + b''.join(witnesses) + self.lock


def make_variants(payment):
    messages = [payment.digest(i) for i in range(N_INPUTS)]
    check(len(set(messages)) == N_INPUTS, 'input authorizations must differ')
    keys, signatures = {}, {}
    for name, algorithm in ALGORITHMS.items():
        with oqs.Signature(algorithm) as signer:
            keys[name] = signer.generate_keypair()
            signatures[name] = [signer.sign(msg) for msg in messages]
    variants = {'schnorr': [None] * N_INPUTS}
    # Private measurement framing: 50 | mode | fixed-width key or uint16 LE input index | signature.
    for name, mode in [('falcon', 1), ('ml', 2)]:
        variants[name] = [bytes([0x50, mode]) + keys[name] + sig for sig in signatures[name]]
    variants['ml_ref0'] = [variants['ml'][0]] + [b'\x50\x03\x00\x00' + sig for sig in signatures['ml'][1:]]
    for variant, records in variants.items():
        if variant == 'schnorr':
            continue
        name = 'falcon' if variant == 'falcon' else 'ml'
        enrolled = keys[name]
        disclosed = {}
        with oqs.Signature(ALGORITHMS[name]) as verifier:
            for i, record in enumerate(records):
                check(record[0] == 0x50, 'invalid annex')
                mode = record[1]
                if mode == 3:
                    ref = int.from_bytes(record[2:4], 'little')
                    check(variant == 'ml_ref0' and ref == 0 and ref < i, 'bad first-use reference')
                    pk, sig = disclosed[ref], record[4:]
                else:
                    check(mode == (1 if name == 'falcon' else 2), 'wrong algorithm tag')
                    end = 2 + len(enrolled)
                    pk, sig = record[2:end], record[end:]
                    disclosed[i] = pk
                check(pk == enrolled and sig == signatures[name][i], 'record changed authorization')
                check(verifier.verify(messages[i], sig, pk), 'stock verification failed')
                check(not verifier.verify(messages[(i + 1) % N_INPUTS], sig, pk), 'wrong input accepted')
    return {name: payment.encode(records) for name, records in variants.items()}


def exercise(rpc, tmp):
    version = rpc('getnetworkinfo')['subversion']
    check(rpc('getblockchaininfo')['chain'] == 'regtest', 'expected private regtest')
    chain = rpc('generatetodescriptor', str(100 + N_INPUTS), DESCRIPTOR)
    parent = chain[-1]
    coins = []
    for block_hash in chain[:N_INPUTS]:
        cb = rpc('getblock', block_hash, '2')['tx'][0]
        out, = [v for v in cb['vout'] if v['scriptPubKey']['hex'] == SPK.hex()]
        coins.append((cb['txid'], out['n'], sats(out['value'])))
    payment = Payment(coins)
    variants = make_variants(payment)
    # Construct every block at the same tip before disconnecting any transaction into the mempool.
    blocks = {name: rpc('generateblock', DESCRIPTOR, json.dumps([raw.hex()]), 'false')
              for name, raw in variants.items()}
    rows, canonical_sets = {}, []
    for name, block in blocks.items():
        check(rpc('getbestblockhash') == parent, 'branch point changed')
        result = rpc('submitblock', block['hex'])
        check(result in ('', None), f'block rejected: {result}')
        tip = block['hash']
        check(rpc('getbestblockhash') == tip, 'candidate did not become tip')
        mined = rpc('getblock', tip, '2')
        cb, spend = mined['tx']
        raw = variants[name]
        check(mined['previousblockhash'] == parent and spend['txid'] == payment.txid, 'wrong branch or payment')
        check(rpc('getrawtransaction', payment.txid, 'false', tip) == raw.hex(), 'mined bytes differ')
        check(spend['hash'] == sha(sha(raw))[::-1].hex(), 'wtxid mismatch')
        scan = rpc('scantxoutset', 'start', json.dumps([DESCRIPTOR]))
        stats = rpc('gettxoutsetinfo', 'muhash')
        check(scan['success'] and tip == scan['bestblock'] == stats['bestblock'], 'snapshot tip mismatch')
        check(len(scan['unspents']) == stats['txouts'], 'descriptor missed UTXOs')
        records = []
        miner_outputs = 0
        for u in scan['unspents']:
            txid = u['txid']
            if txid == cb['txid']:
                miner_outputs += 1
                txid = 'current-coinbase'
            records.append((txid, u['vout'], sats(u['amount']), u['scriptPubKey'], u['height'], u['txid'] != payment.txid))
        check(miner_outputs == 1, 'expected one spendable miner payout')
        check(sum(rec[2] for rec in records) == sats(stats['total_amount']), 'incomplete value scan')
        records.sort()
        canonical_sets.append(records)
        snapshot = tmp / (name + '.dat')
        dumped = rpc('dumptxoutset', str(snapshot))
        check(dumped['base_hash'] == tip and dumped['coins_written'] == len(records), 'incorrect snapshot metadata')
        snapshot_bytes = snapshot.read_bytes()
        rows[name] = {'block_hash': tip, 'coinbase_txid': cb['txid'], 'wtxid': spend['hash'],
                      'spend_bytes': len(raw), 'spend_weight_WU': spend['weight'],
                      'raw_block_bytes': len(bytes.fromhex(block['hex'])), 'block_weight_WU': mined['weight'],
                      'snapshot_bytes': len(snapshot_bytes), 'snapshot_sha256': sha(snapshot_bytes).hex(),
                      'utxo_count': len(records), 'total_sat': sats(stats['total_amount']),
                      'core_muhash': stats['muhash'],
                      'normalized_records_sha256': sha(json.dumps(records, separators=(',', ':')).encode()).hex()}
        rpc('invalidateblock', tip)
        check(rpc('getbestblockhash') == parent, 'failed to restore parent')
    check(all(records == canonical_sets[0] for records in canonical_sets), 'normalized UTXO contents differ')
    for key in ('block_hash', 'wtxid', 'coinbase_txid', 'core_muhash', 'snapshot_sha256'):
        check(len({row[key] for row in rows.values()}) == len(rows), 'missing branch distinction: ' + key)
    check(len({row['snapshot_bytes'] for row in rows.values()}) == 1, 'snapshot size changed')
    check(rows['ml_ref0']['spend_bytes'] < rows['ml']['spend_bytes'], 'reference did not save bytes')
    return {'schema': 'sitoshi-pq-snapshot/1', 'status': 'passed', 'bitcoin_core': version,
            'algorithms': ALGORITHMS, 'inputs': N_INPUTS, 'parent': parent, 'payment_txid': payment.txid,
            'rows': rows, 'ml_reference_saves_spend_bytes': rows['ml']['spend_bytes'] - rows['ml_ref0']['spend_bytes'],
            'ml_reference_saves_snapshot_bytes': rows['ml']['snapshot_bytes'] - rows['ml_ref0']['snapshot_bytes'],
            'scope': 'Serialized dumptxoutset files on one regtest fixture. The record comparison substitutes one label for the current coinbase txid. Every other outpoint and all amounts, heights and scripts are compared. PQ annexes use fixture framing. Core validates Schnorr and liboqs validates PQ. This does not measure LevelDB allocation, snapshot loading, or R6.5 verifier pricing.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-pq-snapshot-') as location:
        tmp = Path(location).resolve()
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', '-datadir=' + str(tmp), '-rpcport=' + str(port)]
        def rpc(method, *params):
            proc = subprocess.run(['bitcoin-cli', *args, method, *params], capture_output=True, text=True, timeout=90)
            if proc.returncode:
                raise RuntimeError(f'{method} failed: {proc.stderr.strip()}')
            value = proc.stdout.strip()
            try:
                return json.loads(value, parse_float=Decimal)
            except json.JSONDecodeError:
                return value
        with (tmp / 'node.log').open('w') as log:
            node = subprocess.Popen(['bitcoind', *args, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-printtoconsole=1'], stdout=log, stderr=subprocess.STDOUT)
            try:
                rpc('-rpcwait', '-rpcwaittimeout=30', 'getblockcount')
                receipt = exercise(rpc, tmp)
            finally:
                if node.poll() is None:
                    node.terminate()
                try:
                    node.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
    payload = json.dumps(receipt, indent=2, sort_keys=True) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTFILE.parent, delete=False) as out:
        staged = Path(out.name)
        try:
            out.write(payload)
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        os.replace(staged, OUTFILE)
    finally:
        staged.unlink(missing_ok=True)
    print(payload, end='')


if __name__ == '__main__':
    main()
