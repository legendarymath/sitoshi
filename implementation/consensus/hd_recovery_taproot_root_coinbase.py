"""Measure two openings of a funded BIP341 TapTweak on isolated Bitcoin Core regtest."""
import argparse
from array import array
import hashlib
import json
import os
from pathlib import Path
import platform
import secrets
import shutil
import socket
import statistics
import struct
import subprocess
import sys
import tempfile
import time


SOURCE = 'implementation/consensus/hd_recovery_taproot_root_coinbase.py'
DATA = 'benchmarks/hd_recovery_taproot_root_coinbase.json'
VERIFY = f'python3 {SOURCE} --output {DATA}'
ROUNDS = 219
MAGIC = b'STR1'
DOMAIN = b'Sitoshi/regtest/hidden-taproot-root/v1/'
MASK = (1 << 32) - 1
LANES = 1 + (1 << 32) + (1 << 64)
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
IV = tuple(int(v, 16) for v in '6a09e667 bb67ae85 3c6ef372 a54ff53a 510e527f 9b05688c 1f83d9ab 5be0cd19'.split())
K = tuple(int(v, 16) for v in '''428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5
 d807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174
 e49b69c1 efbe4786 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da
 983e5152 a831c66d b00327c8 bf597fc7 c6e00bf3 d5a79147 06ca6351 14292967
 27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb 81c2c92e 92722c85
 a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070
 19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3
 748f82ee 78a5636f 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2'''.split())


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    return sha(sha(tag) * 2 + data)


def add_point(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3 * x * x * pow(2 * y, -1, P) if a == b else (v - y) * pow(u - x, -1, P)) % P
    nx = (slope * slope - x - u) % P
    return nx, (slope * (x - nx) - y) % P


def mul_g(k):
    acc, base = None, G
    while k:
        if k & 1:
            acc = add_point(acc, base)
        base = add_point(base, base)
        k >>= 1
    return acc


def output_script(internal, tweak):
    x = int.from_bytes(internal, 'big')
    t = int.from_bytes(tweak, 'big')
    require(x < P and t < N, 'point or tweak range')
    rhs = (x**3 + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    require(y * y % P == rhs, 'invalid internal point')
    q = add_point((x, P - y if y & 1 else y), mul_g(t))
    require(q is not None, 'infinite output point')
    return b'\x51\x20' + q[0].to_bytes(32, 'big')


# The statement uses RPC-display-order txid bytes, little-endian vout, the
# 34-byte funded script, the internal key, the tweak and a fresh session nonce.
def public_fields(statement):
    require(len(statement) == 166, 'statement length')
    internal, tweak = statement[70:102], statement[102:134]
    require(output_script(internal, tweak) == statement[36:70], 'funded script mismatch')
    return internal, tweak


def verify_direct(statement, opening):
    internal, tweak = public_fields(statement)
    require(len(opening) == 32 and tagged(b'TapTweak', internal + opening) == tweak, 'root mismatch')


# Pack three XOR shares into independent 32-bit lanes of a Python integer.
# SHA shifts and rotations mask lane boundaries. Public words are replicated
# because XOR of three identical words gives the original word.
def left(x, n):
    return (x << n) & (((MASK << n) & MASK) * LANES)


def right(x, n):
    return (x >> n) & ((MASK >> n) * LANES)


def rot(x, n):
    return right(x, n) | left(x, 32 - n)


def plus(gate, a, b):
    initial = a ^ b
    prop, carry = initial, gate(a, b)
    for gap in (1, 2, 4, 8, 16):
        carry ^= gate(prop, left(carry, gap))
        if gap < 16:
            prop = gate(prop, left(prop, gap))
    return initial ^ left(carry, 1)


def public_words(block):
    return [v * LANES for v in struct.unpack('>16I', block)]


def compress(gate, state, block):
    w = list(block)
    for j in range(16, 64):
        u, v = w[j - 15], w[j - 2]
        s0 = rot(u, 7) ^ rot(u, 18) ^ right(u, 3)
        s1 = rot(v, 17) ^ rot(v, 19) ^ right(v, 10)
        w.append(plus(gate, plus(gate, w[j - 16], s0), plus(gate, w[j - 7], s1)))
    a, b, c, d, e, f, g, h = state
    for k, word in zip(K, w, strict=True):
        ch = g ^ gate(e, f ^ g)
        maj = a ^ gate(a ^ b, a ^ c)
        t1 = plus(gate, plus(gate, h, rot(e, 6) ^ rot(e, 11) ^ rot(e, 25)), plus(gate, ch, plus(gate, k * LANES, word)))
        t2 = plus(gate, rot(a, 2) ^ rot(a, 13) ^ rot(a, 22), maj)
        a, b, c, d, e, f, g, h = plus(gate, t1, t2), a, b, c, plus(gate, d, t1), e, f, g
    return tuple(plus(gate, x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h), strict=True))


MID = compress(int.__and__, tuple(x * LANES for x in IV), public_words(sha(b'TapTweak') * 2))
PAD = public_words(b'\x80' + bytes(55) + (128 * 8).to_bytes(8, 'big'))


def circuit(gate, internal, shares):
    prefix = [v * LANES for v in struct.unpack('>8I', internal)]
    columns = zip(*(struct.unpack('>8I', s) for s in shares), strict=True)
    private = [sum(v << (32 * i) for i, v in enumerate(col)) for col in columns]
    return compress(gate, compress(gate, MID, prefix + private), PAD)


def lane_bytes(result, lane):
    return struct.pack('>8I', *((x >> (32 * lane)) & MASK for x in result))


def profile():
    count = 0
    def plain(x, y):
        nonlocal count
        count += 1
        return x & y
    root, internal = bytes(range(32)), sha(b'profile')
    result = circuit(plain, internal, (root,) * 3)
    require(lane_bytes(result, 0) == tagged(b'TapTweak', internal + root), 'clear SHA256 differential')
    return count


GATES = profile()
HEADER_BYTES = ROUNDS * 3 * 64
RECORD_BYTES = 128 + 4 * GATES


def words(raw):
    buf = array('I')
    require(buf.itemsize == 4, 'uint32 representation')
    buf.frombytes(raw)
    if sys.byteorder != 'little':
        buf.byteswap()
    return buf


def encode_words(buf):
    if sys.byteorder == 'little':
        return buf.tobytes()
    copy = array('I', buf)
    copy.byteswap()
    return copy.tobytes()


def tape(seed):
    return iter(words(hashlib.shake_256(DOMAIN + b'tape' + seed).digest(4 * GATES)))


def neighbor(x):
    return (x >> 32) | ((x & MASK) << 64)


class ThreeViews:
    def __init__(self, seeds):
        self.tapes = [tape(s) for s in seeds]
        self.logs = [array('I') for _ in seeds]

    def gate(self, x, y):
        r = next(self.tapes[0]) | (next(self.tapes[1]) << 32) | (next(self.tapes[2]) << 64)
        z = (x & y) ^ (x & neighbor(y)) ^ (neighbor(x) & y) ^ r ^ neighbor(r)
        self.logs[0].append(z & MASK)
        self.logs[1].append((z >> 32) & MASK)
        self.logs[2].append(z >> 64)
        return z


class TwoViews:
    def __init__(self, seeds, supplied):
        self.a, self.b = map(tape, seeds)
        self.supplied = iter(words(supplied))
        self.log = array('I')

    def gate(self, x, y):
        own = ((x & y) ^ (x & (y >> 32)) ^ ((x >> 32) & y) ^ next(self.a) ^ next(self.b)) & MASK
        self.log.append(own)
        return own | (next(self.supplied) << 32)


def xor3(a, b, c):
    return bytes(x ^ y ^ z for x, y, z in zip(a, b, c, strict=True))


def commit(statement, repetition, party, opening, trace, output):
    h = hashlib.sha256(DOMAIN + b'view' + statement + struct.pack('<HB', repetition, party) + opening)
    h.update(trace)
    h.update(output)
    return h.digest()


def challenges(statement, header):
    h = hashlib.shake_256(DOMAIN + b'challenge' + MAGIC + statement + header)
    size = ROUNDS + 32
    while True:
        trits = [b % 3 for b in h.digest(size) if b < 255]
        if len(trits) >= ROUNDS:
            return trits[:ROUNDS]
        size *= 2


def prove(statement, root):
    verify_direct(statement, root)
    internal, target = public_fields(statement)
    header = bytearray()
    archive = []
    for rep in range(ROUNDS):
        seeds = [secrets.token_bytes(32) for _ in range(3)]
        a, b = secrets.token_bytes(32), secrets.token_bytes(32)
        shares = (a, b, xor3(a, b, root))
        views = ThreeViews(seeds)
        result = circuit(views.gate, internal, shares)
        outputs = [lane_bytes(result, j) for j in range(3)]
        require(xor3(*outputs) == target, 'shared SHA256 differential')
        openings = [s + v for s, v in zip(seeds, shares, strict=True)]
        traces = [encode_words(v) for v in views.logs]
        for j in range(3):
            header.extend(commit(statement, rep, j, openings[j], traces[j], outputs[j]) + outputs[j])
        archive.append((openings, traces))
    wire = bytearray(MAGIC + header)
    for j, (openings, traces) in zip(challenges(statement, header), archive, strict=True):
        k = (j + 1) % 3
        wire.extend(openings[j] + openings[k] + traces[k])
    return bytes(wire)


def verify_proof(statement, proof):
    internal, target = public_fields(statement)
    require(len(proof) == len(MAGIC) + HEADER_BYTES + ROUNDS * RECORD_BYTES, 'proof length')
    require(proof.startswith(MAGIC), 'proof version')
    start = len(MAGIC)
    header = proof[start:start + HEADER_BYTES]
    offset = start + HEADER_BYTES
    for rep, j in enumerate(challenges(statement, header)):
        k = (j + 1) % 3
        row = header[rep * 192:(rep + 1) * 192]
        outputs = [row[n + 32:n + 64] for n in (0, 64, 128)]
        require(xor3(*outputs) == target, 'public digest')
        first = proof[offset:offset + 64]
        second = proof[offset + 64:offset + 128]
        supplied = proof[offset + 128:offset + RECORD_BYTES]
        offset += RECORD_BYTES
        views = TwoViews((first[:32], second[:32]), supplied)
        result = circuit(views.gate, internal, (first[32:], second[32:]))
        for lane, party, opening, trace in ((0, j, first, encode_words(views.log)), (1, k, second, supplied)):
            require(lane_bytes(result, lane) == outputs[party], 'opened output')
            expected = commit(statement, rep, party, opening, trace, outputs[party])
            require(expected == row[64 * party:64 * party + 32], 'view commitment')
    require(offset == len(proof), 'unconsumed proof bytes')


def funded_fixture(directory):
    node, cli = shutil.which('bitcoind'), shutil.which('bitcoin-cli')
    require(node and cli, 'Bitcoin Core binaries required')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    common = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
    cmd = [node, *common, '-server=1', '-listen=0', '-discover=0', '-dnsseed=0', '-disablewallet=1', '-printtoconsole=0']
    proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL)
    def rpc(method, *args):
        raw = subprocess.check_output([cli, *common, '-rpcwait', '-rpcwaittimeout=25', method, *map(str, args)], text=True, timeout=40).strip()
        try:
            return json.loads(raw)
        except json.JSONDecodeError:
            return raw
    def address(desc):
        return rpc('deriveaddresses', rpc('getdescriptorinfo', desc)['descriptor'])[0]
    try:
        require(rpc('getblockchaininfo')['chain'] == 'regtest', 'wrong chain')
        version = rpc('getnetworkinfo')['subversion']
        internal = GX.to_bytes(32, 'big')
        leaf_key = mul_g(1 + secrets.randbelow(N - 1))[0].to_bytes(32, 'big')
        script = b'\x20' + leaf_key + b'\xac'
        root = tagged(b'TapLeaf', bytes([0xc0, len(script)]) + script)
        tweak = tagged(b'TapTweak', internal + root)
        addr = address(f'tr({internal.hex()},pk({leaf_key.hex()}))')
        blockhash = rpc('generatetoaddress', 1, addr)[0]
        block = rpc('getblock', blockhash, 2)
        coinbase = block['tx'][0]
        require('coinbase' in coinbase['vin'][0], 'funding source')
        candidates = [o for o in coinbase['vout'] if o['scriptPubKey'].get('address') == addr]
        require(len(candidates) == 1, 'descriptor output count')
        vout = candidates[0]['n']
        rpc('generatetoaddress', 100, address(f'tr({internal.hex()})'))
        utxo = rpc('gettxout', coinbase['txid'], vout)
        require(utxo['coinbase'] and utxo['confirmations'] == 101, 'mature coinbase readback')
        spk = bytes.fromhex(utxo['scriptPubKey']['hex'])
        require(spk.hex() == candidates[0]['scriptPubKey']['hex'], 'funding block/readback disagreement')
        statement = bytes.fromhex(coinbase['txid']) + struct.pack('<I', vout) + spk + internal + tweak + secrets.token_bytes(32)
        verify_direct(statement, root)
        fixture = dict(core=version, txid=coinbase['txid'], vout=vout, confirmations=utxo['confirmations'], funding_block=blockhash, script_pubkey=spk.hex())
        return statement, root, fixture
    finally:
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=12)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def flipped(data, offset):
    return data[:offset] + bytes([data[offset] ^ 1]) + data[offset + 1:]


def rejects(fn, *args):
    try:
        fn(*args)
    except ValueError as exc:
        return str(exc)
    raise AssertionError('negative control accepted')


def run_worker(mode, statement_path, payload_path):
    statement = Path(statement_path).read_bytes()
    payload = Path(payload_path).read_bytes()
    fn = {'proof': verify_proof, 'direct': verify_direct}[mode]
    samples = []
    for _ in range(3):
        start = time.perf_counter_ns()
        fn(statement, payload)
        samples.append(time.perf_counter_ns() - start)
    print(json.dumps(dict(accepted=True, verify_ns=samples, median_verify_ms=statistics.median(samples) / 1e6, payload_sha256=sha(payload).hex())))


def benchmark():
    with tempfile.TemporaryDirectory(prefix='sitoshi-taptweak-') as tmp:
        directory = Path(tmp)
        node_dir = directory / 'node'
        node_dir.mkdir()
        statement, root, fixture = funded_fixture(node_dir)
        pub = directory / 'statement.bin'
        pub.write_bytes(statement)
        start = time.perf_counter_ns()
        proof = prove(statement, root)
        prove_ns = time.perf_counter_ns() - start
        def fresh(mode, wire):
            path = directory / (mode + '.bin')
            path.write_bytes(wire)
            raw = subprocess.check_output([sys.executable, __file__, '--worker', mode, str(pub), str(path)], text=True, timeout=150)
            result = json.loads(raw)
            require(result['accepted'] and result['payload_sha256'] == sha(wire).hex(), 'fresh verifier receipt')
            return result, path.stat().st_size
        hidden, proof_bytes = fresh('proof', proof)
        direct, root_bytes = fresh('direct', root)
        require(root_bytes == 32, 'direct opening width')
        controls = {
            'changed_direct_root': rejects(verify_direct, statement, flipped(root, 0)),
            'changed_funded_script': rejects(verify_proof, flipped(statement, 40), proof),
            'changed_outpoint': rejects(verify_proof, flipped(statement, 0), proof),
            'changed_session_nonce': rejects(verify_proof, flipped(statement, 165), proof),
            'changed_neighbor_gate': rejects(verify_proof, statement, flipped(proof, len(MAGIC) + HEADER_BYTES + 128)),
            'truncated_proof': rejects(verify_proof, statement, proof[:-1]),
            'trailing_byte': rejects(verify_proof, statement, proof + b'\x00')
        }
        return dict(schema='sitoshi/hd-recovery-taproot-root-coinbase/1', result='PASS', fixture=fixture, public_statement_hex=statement.hex(), statement_bytes=len(statement), proof_bytes=proof_bytes, direct_opening_bytes=root_bytes, extra_bytes_for_hidden_root=proof_bytes-root_bytes, prove_ns_one_run=prove_ns, hidden_verifier=hidden, direct_verifier=direct, repetitions=ROUNDS, word_and_gates_per_repetition=GATES, controls=controls, machine=platform.machine(), python=platform.python_version(), source_sha256=sha(Path(__file__).read_bytes()).hex(), timing_scope='Three complete checks of each opening in its own fresh interpreter. Both check the public curve tweak. Timings exclude file reads, interpreter startup and Core RPC.', scope='Experimental three-party MPC-in-the-head proof of a TapTweak root preimage under a public internal key and tweak. The caller anchors the expected outpoint and script with gettxout. The descriptor reconstructs the fixture root. Exclusive ownership, full HD derivation, protocol security level and consensus deployment require separate evidence.', verify_cmd=VERIFY)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    parser.add_argument('--worker', nargs=3, metavar=('MODE', 'STATEMENT', 'PAYLOAD'))
    args = parser.parse_args()
    if args.worker:
        run_worker(*args.worker)
        return
    result = benchmark()
    encoded = json.dumps(result, sort_keys=True, indent=2) + '\n'
    if args.output:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as out:
            stage = Path(out.name)
            out.write(encoded)
        try:
            os.replace(stage, args.output)
        finally:
            stage.unlink(missing_ok=True)
    print(encoded, end='')


if __name__ == '__main__':
    main()
