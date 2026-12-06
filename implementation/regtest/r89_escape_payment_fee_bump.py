"""Compare escape-payment replacement and a child spending wallet-owned change.

Bitcoin Core independently decodes each serialized transaction. The v2 outputs,
leaf records and authorization digest below are research fixtures. Core does not
execute these leaves. The inactive one-time sibling is an opaque fixture hash.
No one-time signature is generated. We measure a restored wallet already using
its SLH escape path. Incremental bytes assume the peer retains the original
parent and exclude P2P messages. Mined weight includes every required ancestor.
"""
import hashlib
import json
import os
import platform
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from contextlib import ExitStack, contextmanager
from dataclasses import dataclass
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / 'benchmarks' / 'r89_escape_payment_fee_bump.json'
SIZES = (1, 4, 8)
BASE_RATE = 2
TARGET_RATE = 8
ML = 'ML-DSA-44'
SHA = lambda data: hashlib.sha256(data).digest()
U32 = lambda n: struct.pack('<I', n)
U64 = lambda n: struct.pack('<Q', n)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def tagged(name, data):
    tag = SHA(name.encode('ascii'))
    return SHA(tag + tag + data)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + U32(n)
    return b'\xff' + U64(n)


def field(data):
    return compact(len(data)) + data


def output(value, script):
    return U64(value) + field(script)


def program(leaf, path):
    check(len(path) in (1, 33) and path[0] == 0xc0, 'bad fixture control')
    root = tagged('TapLeaf', path[:1] + field(leaf))
    if len(path) == 33:
        root = tagged('TapBranch', b''.join(sorted((root, path[1:]))))
    return b'\x52\x20' + root


@dataclass
class Key:
    signer: object
    pub: bytes
    alg: int
    path: bytes

    @property
    def leaf(self):
        # Versioned lab record: algorithm byte and commitment to the disclosed key.
        return bytes([self.alg]) + SHA(self.pub)

    @property
    def spk(self):
        return program(self.leaf, self.path)

    @property
    def sig_size(self):
        return self.signer.details['length_signature']


@dataclass
class Coin:
    outpoint: bytes
    value: int
    key: Key


class Transaction:
    def __init__(self, coins, outputs):
        self.coins = coins
        self.outputs = outputs
        self.inputs = compact(len(coins)) + b''.join(c.outpoint + b'\x00' + U32(0xfffffffd) for c in coins)
        self.outbytes = compact(len(outputs)) + b''.join(output(v, s) for v, s in outputs)
        self.body = U32(2) + self.inputs + self.outbytes + U32(0)
        self.prevouts = b''.join(output(c.value, c.key.spk) for c in coins)
        self.common = SHA(self.body) + SHA(self.prevouts)
        self.witness = []

    def digest(self, index, leaf):
        return tagged('Sitoshi/R89/FeeStudy/v1', self.common + U32(index) + field(leaf))

    def serialize(self, stacks):
        witness = b''.join(compact(len(s)) + b''.join(field(item) for item in s) for s in stacks)
        return U32(2) + b'\x00\x01' + self.inputs + self.outbytes + witness + U32(0)

    def sizing_vbytes(self):
        stacks = [(bytes(c.key.sig_size), c.key.pub, c.key.leaf, c.key.path) for c in self.coins]
        return (len(self.serialize(stacks)) + 3 * len(self.body) + 3) // 4

    def sign(self):
        start = time.process_time_ns()
        for index, c in enumerate(self.coins):
            k = c.key
            sig = k.signer.sign(self.digest(index, k.leaf))
            check(len(sig) == k.sig_size, 'expected a fixed-length scheme')
            self.witness.append((sig, k.pub, k.leaf, k.path))
        return time.process_time_ns() - start

    def verify(self, verifiers):
        for i, (coin, stack) in enumerate(zip(self.coins, self.witness, strict=True)):
            sig, pub, leaf, path = stack
            if leaf != bytes([coin.key.alg]) + SHA(pub) or program(leaf, path) != coin.key.spk:
                return False
            if not verifiers[coin.key.alg].verify(self.digest(i, leaf), sig, pub):
                return False
        return True


@contextmanager
def core_node():
    daemon, cli = shutil.which('bitcoind'), shutil.which('bitcoin-cli')
    check(daemon and cli, 'bitcoind and bitcoin-cli must be on PATH')
    with tempfile.TemporaryDirectory(prefix='r89-fees-') as home:
        with socket.socket() as reserve:
            reserve.bind(('127.0.0.1', 0))
            port = reserve.getsockname()[1]
        args = ['-regtest', '-datadir=' + home, '-rpcport=' + str(port)]
        proc = subprocess.Popen([daemon, *args, '-server=1', '-listen=0', '-connect=0', '-disablewallet=1', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        def rpc(method, *params):
            # stdin also handles witnesses longer than the OS limit for one argv entry.
            run = subprocess.run([cli, *args, '-rpcwait', '-rpcwaittimeout=15', '-stdin', method], input=''.join(p + '\n' for p in params), text=True, capture_output=True, timeout=25)
            check(run.returncode == 0, method + ' failed ' + run.stderr)
            return json.loads(run.stdout)
        try:
            version = rpc('getnetworkinfo')['subversion']
            yield rpc, version
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def measure(tx, rpc, verifiers):
    sign_ns = tx.sign()
    raw = tx.serialize(tx.witness)
    decoded = rpc('decoderawtransaction', raw.hex(), 'true')
    check(bytes.fromhex(decoded['txid'])[::-1] == SHA(SHA(tx.body)), 'Core txid mismatch')
    check(bytes.fromhex(decoded['hash'])[::-1] == SHA(SHA(raw)), 'Core wtxid mismatch')
    check(decoded['size'] == len(raw) and decoded['weight'] == len(raw) + 3 * len(tx.body), 'Core weight mismatch')
    check(decoded['vsize'] == tx.sizing_vbytes(), 'signed size differs from fee sizing')
    for vin, stack in zip(decoded['vin'], tx.witness, strict=True):
        check(vin['txinwitness'] == [v.hex() for v in stack], 'Core witness mismatch')
    check(tx.verify(verifiers), 'initial authorization failed')
    replay = []
    for _ in range(5):
        start = time.process_time_ns()
        ok = tx.verify(verifiers)
        replay.append(time.process_time_ns() - start)
        check(ok, 'timed authorization failed')
    return {'txid': decoded['txid'], 'wtxid': decoded['hash'], 'wire_B': len(raw), 'wu': decoded['weight'], 'vB': decoded['vsize'], 'fee_sat': sum(c.value for c in tx.coins) - sum(v for v, _ in tx.outputs), 'signatures': len(tx.coins), 'sign_cpu_ns': sign_ns, 'verify_cpu_ns': replay, 'verify_median_cpu_ns': statistics.median(replay)}


def panel(n, coins, change_key, recipient, rpc, verifiers):
    balance = sum(c.value for c in coins)
    payment = balance // 2
    def parent(fee):
        return Transaction(coins, [(payment, recipient), (balance - payment - fee, change_key.spk)])
    vsize = parent(0).sizing_vbytes()
    initial = parent(BASE_RATE * vsize)
    replacement = parent(TARGET_RATE * vsize)
    original = measure(initial, rpc, verifiers)
    rbf = measure(replacement, rpc, verifiers)
    check(initial.outputs[0] == replacement.outputs[0], 'recipient changed')
    check(initial.inputs == replacement.inputs and original['txid'] != rbf['txid'], 'replacement inputs or txid')
    # Changing only the wallet change amount requires fresh payment authorizations.
    own_witness = replacement.witness
    try:
        for i, stale in enumerate(initial.witness):
            check(not verifiers[1].verify(replacement.digest(i, stale[2]), stale[0], stale[1]), 'original signature accepted on replacement')
        replacement.witness = initial.witness
        check(not replacement.verify(verifiers), 'replacement accepted stale witness')
    finally:
        replacement.witness = own_witness
    change, spk = initial.outputs[1]
    check(spk == change_key.spk, 'change key mismatch')
    source = Coin(bytes.fromhex(original['txid'])[::-1] + U32(1), change, change_key)
    def spend_change(fee):
        return Transaction([source], [(change - fee, change_key.spk)])
    child_vsize = spend_change(0).sizing_vbytes()
    child_fee = TARGET_RATE * (original['vB'] + child_vsize) - original['fee_sat']
    check(0 < child_fee < change, 'insufficient change')
    child_tx = spend_change(child_fee)
    child = measure(child_tx, rpc, verifiers)
    check(original['fee_sat'] == BASE_RATE * original['vB'], 'original fee rate')
    check(rbf['fee_sat'] == TARGET_RATE * rbf['vB'], 'replacement fee rate')
    package_fee = original['fee_sat'] + child['fee_sat']
    check(package_fee == TARGET_RATE * (original['vB'] + child['vB']), 'package fee rate')
    check(balance - payment - package_fee == child_tx.outputs[0][0], 'package accounting')
    check(balance - payment - rbf['fee_sat'] == replacement.outputs[1][0], 'replacement accounting')
    return {'escape_inputs': n, 'parent': original, 'replacement': rbf, 'change_child': child, 'replacement_incremental_B': rbf['wire_B'], 'child_incremental_B': child['wire_B'], 'replacement_mined_WU': rbf['wu'], 'package_mined_WU': original['wu'] + child['wu'], 'replacement_total_fee_sat': rbf['fee_sat'], 'package_total_fee_sat': package_fee, 'replacement_bump_sign_cpu_ns': rbf['sign_cpu_ns'], 'child_bump_sign_cpu_ns': child['sign_cpu_ns']}


def main():
    enabled = set(oqs.get_enabled_sig_mechanisms())
    slh = next((s for s in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s') if s in enabled), None)
    check(slh and ML in enabled, 'pure SHA2-128s and ML-DSA-44 are required')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    recipient = b'\x51\x20' + SHA(b'r89 fee study recipient')
    with core_node() as (rpc, core_version), ExitStack() as stack:
        def make_key(mechanism, algorithm, path):
            obj = stack.enter_context(oqs.Signature(mechanism))
            return Key(obj, obj.generate_keypair(), algorithm, path)
        verifiers = {1: stack.enter_context(oqs.Signature(slh)), 2: stack.enter_context(oqs.Signature(ML))}
        change = make_key(ML, 2, b'\xc0')
        rows = []
        for n in SIZES:
            coins = []
            for i in range(n):
                label = U32(n) + U32(i)
                key = make_key(slh, 1, b'\xc0' + SHA(b'inactive fixture sibling' + label))
                coins.append(Coin(SHA(b'fixture funding' + label) + U32(0), 2000000, key))
            rows.append(panel(n, coins, change, recipient, rpc, verifiers))
    dataset = {'study': 'R8.9 restored escape payment fee bump', 'core': core_version, 'liboqs': oqs.oqs_version(), 'mechanisms': [slh, ML], 'platform': platform.platform(), 'logical_cpu': cpu, 'original_sat_per_vB': BASE_RATE, 'target_sat_per_vB': TARGET_RATE, 'rows': rows, 'scope': 'Independent funded-prevout fixtures. Core decodes both research paths. liboqs checks the fixture digest and signatures. No mining, relay acceptance, consensus work debit or hardware-wallet timing. Incremental bytes assume the parent is already present. Package fee rate uses the sum of individual virtual sizes. Timings cover in-memory witness generation and public verification with precomputed transaction and prevout hashes. Each signing time is one observation.'}
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=OUT.parent, prefix=OUT.stem + '.', delete=False) as handle:
        tmp = Path(handle.name)
        json.dump(dataset, handle, indent=2, allow_nan=False)
        handle.write('\n')
    try:
        check(json.loads(tmp.read_text()) == dataset, 'dataset did not round-trip')
        os.replace(tmp, OUT)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(OUT.relative_to(ROOT)), 'rows': [{k: v for k, v in r.items() if k not in ('parent', 'replacement', 'change_child')} for r in rows]}))


if __name__ == '__main__':
    main()
