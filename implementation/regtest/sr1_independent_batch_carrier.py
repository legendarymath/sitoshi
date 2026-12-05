"""Measure SR-B spend binding and carrier weight on an isolated Bitcoin Core regtest.

Owner signatures commit to their own input and paired output before batch assembly.
The last input carries the receipt and signs the complete transaction. The payload is
synthetic. Core validates Taproot signatures and carriage. SR-1 proof verification
and consensus enforcement of receipt coverage are outside this experiment.
"""
import hashlib
import json
import os
import platform
import socket
import subprocess
import tempfile
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sr1_independent_batch_carrier.json'
CASES = {16: 297448, 64: 350824, 256: 408680, 1024: 467688}
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
SEQ = bytes.fromhex('fdffffff')
VERSION = (2).to_bytes(4, 'little')
LOCKTIME = bytes(4)
OWNER_TYPE = 0x83  # SIGHASH_SINGLE | SIGHASH_ANYONECANPAY
OWNER_VALUE = 50000
CARRIER_FEE = 200000


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def vector(items):
    return compact(len(items)) + b''.join(items)


def output(amount, script):
    return amount.to_bytes(8, 'little') + field(script)


def point_add(a, b):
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
        slope = (v - y) * pow((u - x) % P, -1, P) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


POWERS = [G]
for _ in range(255):
    POWERS.append(point_add(POWERS[-1], POWERS[-1]))


def generator_times(k):
    require(0 < k < N, 'invalid scalar')
    point = None
    while k:
        low = k & -k
        point = point_add(point, POWERS[low.bit_length() - 1])
        k -= low
    return point


def word(value):
    return value.to_bytes(32, 'big')


class TestKey:
    # Ephemeral regtest keys. This Python arithmetic is for fixture construction.
    def __init__(self):
        d = 1 + int.from_bytes(os.urandom(32), 'big') % (N - 1)
        x, y = generator_times(d)
        self.d = N - d if y & 1 else d
        self.pub = word(x)
        self.script = b'\x51\x20' + self.pub

    def sign(self, digest):
        aux = tagged('BIP0340/aux', bytes(32))
        masked = bytes(a ^ b for a, b in zip(word(self.d), aux))
        k = int.from_bytes(tagged('BIP0340/nonce', masked + self.pub + digest), 'big') % N
        x, y = generator_times(k)
        r = word(x)
        challenge = int.from_bytes(tagged('BIP0340/challenge', r + self.pub + digest), 'big') % N
        return r + word(((N - k if y & 1 else k) + challenge * self.d) % N)


@dataclass(frozen=True)
class Coin:
    outpoint: bytes
    amount: int
    script: bytes

    @classmethod
    def at(cls, txid, index, amount, script):
        return cls(bytes.fromhex(txid)[::-1] + index.to_bytes(4, 'little'), amount, script)

    def txin(self):
        return self.outpoint + b'\x00' + SEQ


def owner_digest(coin, paired_output, annex_hash=None):
    msg = bytes([OWNER_TYPE]) + VERSION + LOCKTIME + bytes([int(annex_hash is not None)])
    msg += coin.outpoint + output(coin.amount, coin.script) + SEQ
    if annex_hash is not None:
        msg += annex_hash
    return tagged('TapSighash', b'\x00' + msg + sha(paired_output))


def default_digest(coins, outputs, index, annex=None):
    msg = b'\x00' + VERSION + LOCKTIME
    msg += sha(b''.join(c.outpoint for c in coins))
    msg += sha(b''.join(c.amount.to_bytes(8, 'little') for c in coins))
    msg += sha(b''.join(field(c.script) for c in coins))
    msg += sha(SEQ * len(coins)) + sha(b''.join(outputs))
    msg += bytes([int(annex is not None)]) + index.to_bytes(4, 'little')
    if annex is not None:
        msg += sha(field(annex))
    return tagged('TapSighash', b'\x00' + msg)


def transaction(coins, outputs, witnesses):
    require(len(coins) == len(witnesses), 'witness count')
    body = vector([c.txin() for c in coins]) + vector(outputs)
    witness = b''.join(vector([field(item) for item in stack]) for stack in witnesses)
    stripped = VERSION + body + LOCKTIME
    full = VERSION + b'\x00\x01' + body + witness + LOCKTIME
    return full, 3 * len(stripped) + len(full)


class Core:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        self.cli = ['bitcoin-cli', *args, '-stdin']
        self.process = subprocess.Popen(['bitcoind', *args, '-server=1', '-listen=0',
            '-connect=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0'])

    def call(self, method, *args, wait=False):
        command = self.cli + (['-rpcwait', '-rpcwaittimeout=60'] if wait else []) + [method]
        lines = [a if isinstance(a, str) else json.dumps(a, separators=(',', ':')) for a in args]
        result = subprocess.run(command, input=''.join(line + '\n' for line in lines),
                                capture_output=True, text=True, timeout=120)
        if result.returncode:
            raise RuntimeError(method + ' failed: ' + result.stderr[-2000:])
        try:
            return json.loads(result.stdout)
        except json.JSONDecodeError:
            return result.stdout.strip()

    def close(self):
        try:
            if self.process.poll() is None:
                self.call('stop')
        finally:
            if self.process.poll() is None:
                try:
                    self.process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    self.process.kill()
                    self.process.wait()


def mine(core, address, raw, txid):
    block = core.call('generateblock', address, [raw.hex()])['hash']
    require(txid in core.call('getblock', block, 1)['tx'], 'transaction missing from mined block')
    return block


def measured_case(core, address, miner, coinbase_block, count, payload_bytes):
    coinbase = core.call('getblock', coinbase_block, 2)['tx'][0]
    reward = next(v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == miner.script.hex())
    sats = int(Decimal(str(reward['value'])) * 100000000)
    source = Coin.at(coinbase['txid'], reward['n'], sats, miner.script)
    keys = [TestKey() for _ in range(count)]
    carrier_key = TestKey()
    funding_outputs = [output(OWNER_VALUE, k.script) for k in keys]
    funding_outputs += [output(CARRIER_FEE, carrier_key.script),
                        output(sats - OWNER_VALUE * count - CARRIER_FEE - 10000, miner.script)]
    funding_sig = miner.sign(default_digest([source], funding_outputs, 0))
    funding, _ = transaction([source], funding_outputs, [[funding_sig]])
    funding_id = core.call('decoderawtransaction', funding.hex())['txid']
    mine(core, address, funding, funding_id)

    # Each owner sees only one prevout and one payment at signing time.
    coins = [Coin.at(funding_id, i, OWNER_VALUE, k.script) for i, k in enumerate(keys)]
    payments = [output(OWNER_VALUE, keys[(i + 1) % count].script) for i in range(count)]
    digests = [owner_digest(c, o) for c, o in zip(coins, payments)]
    owner_sigs = [[k.sign(d) + bytes([OWNER_TYPE])] for k, d in zip(keys, digests)]
    coins.reverse()
    payments.reverse()
    owner_sigs.reverse()
    require([owner_digest(c, o) for c, o in zip(coins, payments)] == digests[::-1], 'owner pair order')
    owner_raw, owner_wu = transaction(coins, payments, owner_sigs)
    owner_core = core.call('decoderawtransaction', owner_raw.hex())
    require(owner_core['weight'] == owner_wu, 'owner weight disagrees with Core')

    # Filled only after signing. The header commits to the ordered owner digest list.
    header = b'SRB-fixture' + sha(b''.join(digests[::-1]))
    annex = b'\x50' + header + hashlib.shake_256(header).digest(payload_bytes - len(header))
    other = annex[:-1] + bytes([annex[-1] ^ 1])
    ah, bh = sha(field(annex)), sha(field(other))
    direct_changes = sum(owner_digest(c, o, ah) != owner_digest(c, o, bh)
                         for c, o in zip(coins, payments))
    require(direct_changes == count, 'same-input annex control did not change every digest')

    carrier = Coin.at(funding_id, count, CARRIER_FEE, carrier_key.script)
    assembled = coins + [carrier]
    digest = default_digest(assembled, payments, count, annex)
    require(digest != default_digest(assembled, payments, count, other), 'carrier annex binding')
    raw, weight = transaction(assembled, payments, owner_sigs + [[carrier_key.sign(digest), annex]])
    decoded = core.call('decoderawtransaction', raw.hex())
    require(decoded['weight'] == weight and decoded['size'] == len(raw), 'carrier size disagrees with Core')
    require(len(decoded['vin']) == count + 1 and len(decoded['vout']) == count, 'batch dimensions')
    policy = core.call('testmempoolaccept', [raw.hex()])[0]
    require(isinstance(policy.get('allowed'), bool), 'missing mempool decision')
    block = mine(core, address, raw, decoded['txid'])
    return {'owners': count, 'independent_signatures_mined': count, 'owner_order': 'reversed',
            'same_input_digest_changes_for_one_changed_annex_byte': direct_changes,
            'payload_bytes': payload_bytes, 'annex_bytes': len(annex), 'batch_bytes': len(raw),
            'owner_only_weight_wu': owner_wu, 'assembled_weight_wu': weight,
            'carrier_increment_wu': weight - owner_wu,
            'carrier_overhead_excluding_payload_wu': weight - owner_wu - payload_bytes,
            'fee_sat_paid_by_carrier': CARRIER_FEE, 'mempool_result': policy,
            'funding_txid': funding_id, 'batch_txid': decoded['txid'], 'confirming_block': block}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-srb-carrier-') as datadir:
        core = Core(datadir)
        try:
            require(core.call('getblockchaininfo', wait=True)['chain'] == 'regtest', 'wrong network')
            client = core.call('getnetworkinfo')['subversion']
            miner = TestKey()
            address = core.call('decodescript', miner.script.hex())['address']
            blocks = core.call('generatetoaddress', 101 + len(CASES), address)
            rows = [measured_case(core, address, miner, block, count, size)
                    for block, (count, size) in zip(blocks, CASES.items())]
        finally:
            core.close()
    result = {'status': 'PASS', 'core': client, 'architecture': platform.machine(),
              'payload_source': 'Synthetic payloads at Turn 1181 modeled aggregate byte floors',
              'scope': 'Taproot signature binding, serialized weight, local policy and mined block carriage. PQ proof validity and receipt coverage require a separate verifier.',
              'rows': rows}
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'status': 'PASS', 'rows': rows}))


if __name__ == '__main__':
    main()
