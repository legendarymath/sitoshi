"""Measure a private HASH160 opening for a synthetic P2WPKH recovery claim.

The witness is exactly 33 bytes. Curve membership, scalar knowledge, historical
secrecy, proof-system security level and Bitcoin consensus admission are outside
this relation. The fixture deliberately uses public test material. Never submit
wallet material to this benchmark. Requires Python 3 and NumPy.
"""
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time

import numpy as np


ROUNDS = 219
MAX_GATES = 20000
MAGIC = b'SH16\x01'
DOMAIN = b'Sitoshi/research/private-hash160/v1\x00'
VERIFY = 'python3 implementation/crypto/dormant_p2wpkh_private_hash160.py'
IV = tuple(int(x, 16) for x in '6a09e667 bb67ae85 3c6ef372 a54ff53a 510e527f 9b05688c 1f83d9ab 5be0cd19'.split())
K = tuple(int(x, 16) for x in '''428a2f98 71374491 b5c0fbcf e9b5dba5 3956c25b 59f111f1 923f82a4 ab1c5ed5
 d807aa98 12835b01 243185be 550c7dc3 72be5d74 80deb1fe 9bdc06a7 c19bf174 e49b69c1 efbe4786
 0fc19dc6 240ca1cc 2de92c6f 4a7484aa 5cb0a9dc 76f988da 983e5152 a831c66d b00327c8 bf597fc7
 c6e00bf3 d5a79147 06ca6351 14292967 27b70a85 2e1b2138 4d2c6dfc 53380d13 650a7354 766a0abb
 81c2c92e 92722c85 a2bfe8a1 a81a664b c24b8b70 c76c51a3 d192e819 d6990624 f40e3585 106aa070
 19a4c116 1e376c08 2748774c 34b0bcb5 391c0cb3 4ed8aa4a 5b9cca4f 682e6ff3 748f82ee 78a5636f
 84c87814 8cc70208 90befffa a4506ceb bef9a3f7 c67178f2'''.split())
LEFT = (
    tuple(range(16)), (7,4,13,1,10,6,15,3,12,0,9,5,2,14,11,8),
    (3,10,14,4,9,15,8,1,2,7,0,6,13,11,5,12), (1,9,11,10,0,8,12,4,13,3,7,15,14,5,6,2),
    (4,0,5,9,7,12,2,10,14,1,3,8,11,6,15,13))
RIGHT = (
    (5,14,7,0,9,2,11,4,13,6,15,8,1,10,3,12), (6,11,3,7,0,13,5,10,14,15,8,12,4,9,1,2),
    (15,5,1,3,7,14,6,9,11,8,12,2,10,0,4,13), (8,6,4,1,3,11,15,0,5,12,2,13,9,7,10,14),
    (12,15,10,4,1,5,8,7,6,2,13,14,0,3,9,11))
LS = ((11,14,15,12,5,8,7,9,11,13,14,15,6,7,9,8), (7,6,8,13,11,9,7,15,7,12,15,9,11,7,13,12),
      (11,13,6,7,14,9,13,15,14,8,13,6,5,12,7,5), (11,12,14,15,14,15,9,8,9,14,5,6,8,6,5,12),
      (9,15,5,11,6,8,13,12,5,12,13,14,11,8,5,6))
RS = ((8,9,9,11,13,15,15,5,7,7,8,11,14,14,12,6), (9,13,15,7,12,8,9,11,7,7,12,7,6,15,13,11),
      (9,7,15,11,8,6,6,14,12,13,5,14,13,13,7,5), (15,5,8,11,14,14,6,14,6,9,12,9,12,5,15,8),
      (8,5,12,9,12,5,14,6,8,13,6,5,15,13,11,11))
LK = (0, 0x5a827999, 0x6ed9eba1, 0x8f1bbcdc, 0xa953fd4e)
RK = (0x50a28be6, 0x5c4dd124, 0x6d703ef3, 0x7a6d76e9, 0)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rol(x, n):
    return (x << n) | (x >> (32 - n))


def ror(x, n):
    return rol(x, 32 - n)


class Circuit:
    """Evaluate all repetitions together. Three rows prove, two rows replay."""
    def __init__(self, seeds, neighbor=None):
        self.shape = (len(seeds), len(seeds[0]))
        self.neighbor = neighbor
        self.index = 0
        self.constants = {}
        capacity = MAX_GATES if neighbor is None else neighbor.shape[1]
        self.log = np.empty((*self.shape, capacity), dtype='<u4')
        self.tape = np.empty_like(self.log)
        for party, row in enumerate(seeds):
            for rep, seed in enumerate(row):
                raw = hashlib.shake_256(DOMAIN + b'tape' + seed).digest(capacity * 4)
                self.tape[party, rep] = np.frombuffer(raw, dtype='<u4')

    def const(self, value):
        # In three-party XOR sharing, (v,v,v) opens to v.
        if value not in self.constants:
            self.constants[value] = np.full(self.shape, value, dtype=np.uint32)
        return self.constants[value]

    def band(self, x, y):
        i = self.index
        require(i < self.log.shape[2], 'gate count too small')
        self.index += 1
        masks = self.tape[:, :, i]
        if self.neighbor is None:
            nx = np.roll(x, -1, axis=0)
            ny = np.roll(y, -1, axis=0)
            z = (x & y) ^ (x & ny) ^ (nx & y) ^ masks ^ np.roll(masks, -1, axis=0)
        else:
            own = (x[0] & y[0]) ^ (x[0] & y[1]) ^ (x[1] & y[0]) ^ masks[0] ^ masks[1]
            z = np.stack((own, self.neighbor[:, i]))
        self.log[:, :, i] = z
        return z

    def add(self, x, y):
        initial = x ^ y
        propagate = initial
        generate = self.band(x, y)
        for shift in (1, 2, 4, 8, 16):
            generate = generate ^ self.band(propagate, generate << shift)
            if shift != 16:
                propagate = self.band(propagate, propagate << shift)
        return initial ^ (generate << 1)

    def total(self, x, *terms):
        for y in terms:
            x = self.add(x, y)
        return x

    def sha256(self, shares):
        padding = b'\x80' + bytes(22) + (33 * 8).to_bytes(8, 'big')
        tail = np.broadcast_to(np.frombuffer(padding, np.uint8), (*self.shape, len(padding)))
        block = np.concatenate((shares, tail), axis=2)
        words = list(block.view('>u4').astype(np.uint32).transpose(2, 0, 1))
        for t in range(16, 64):
            x, y = words[t - 15], words[t - 2]
            small0 = ror(x, 7) ^ ror(x, 18) ^ (x >> 3)
            small1 = ror(y, 17) ^ ror(y, 19) ^ (y >> 10)
            words.append(self.total(words[t - 16], small0, words[t - 7], small1))
        a, b, c, d, e, f, g, h = map(self.const, IV)
        for k, w in zip(K, words):
            choose = g ^ self.band(e, f ^ g)
            majority = self.band(a, b) ^ self.band(a ^ b, c)
            t1 = self.total(h, ror(e, 6) ^ ror(e, 11) ^ ror(e, 25), choose, self.const(k), w)
            t2 = self.add(ror(a, 2) ^ ror(a, 13) ^ ror(a, 22), majority)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(self.const(iv), x) for iv, x in zip(IV, (a,b,c,d,e,f,g,h))]

    def mix(self, round_id, x, y, z):
        if round_id == 0:
            return x ^ y ^ z
        if round_id == 1:
            return z ^ self.band(x, y ^ z)
        if round_id == 2:
            return ~self.band(~x, y) ^ z
        if round_id == 3:
            return y ^ self.band(z, x ^ y)
        return x ^ ~self.band(~y, z)

    def ripemd_lane(self, words, initial, right):
        order, shifts, constants = (RIGHT, RS, RK) if right else (LEFT, LS, LK)
        a, b, c, d, e = initial
        for stage in range(5):
            func = 4 - stage if right else stage
            for idx, shift in zip(order[stage], shifts[stage]):
                acc = self.total(a, self.mix(func, b, c, d), words[idx])
                if constants[stage]:
                    acc = self.add(acc, self.const(constants[stage]))
                t = self.add(rol(acc, shift), e)
                a, b, c, d, e = e, t, b, rol(c, 10), d
        return a, b, c, d, e

    def hash160(self, shares):
        words = [word.byteswap() for word in self.sha256(shares)]
        words.extend(map(self.const, (128, 0, 0, 0, 0, 0, 256, 0)))
        base = list(map(self.const, (0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0)))
        left = self.ripemd_lane(words, base, False)
        right = self.ripemd_lane(words, base, True)
        out = [self.total(base[(j+1)%5], left[(j+2)%5], right[(j+3)%5]) for j in range(5)]
        return np.ascontiguousarray(np.stack(out, axis=2), dtype='<u4').view(np.uint8)


def h160(data):
    return hashlib.new('ripemd160', hashlib.sha256(data).digest()).digest()


def claim(digest):
    # Fixed research encoding: chain ID, prevout, amount, serialized source script,
    # then one serialized destination output. The verifier receives it separately.
    chain = hashlib.sha256(b'sitoshi synthetic chain').digest()
    txid = hashlib.sha256(b'sitoshi synthetic funding').digest()
    dest = b'\x00\x20' + hashlib.sha256(b'sitoshi synthetic destination').digest()
    return chain + txid + struct.pack('<IQ', 0, 100000) + b'\x16\x00\x14' + digest + struct.pack('<Q', 99000) + bytes([len(dest)]) + dest


def claim_hash(statement):
    require(len(statement) == 142, 'claim length')
    require(statement[76:79] == b'\x16\x00\x14' and statement[107:110] == b'\x22\x00\x20', 'claim scripts')
    return statement[79:99]


def view_commit(rep, party, seed, share, gates, output):
    h = hashlib.sha256(DOMAIN + b'view' + struct.pack('>HB', rep, party) + seed + share)
    h.update(gates.tobytes())
    h.update(output)
    return h.digest()


def challenges(statement, header, public):
    root = hashlib.sha256(DOMAIN + b'challenge' + statement + header + public).digest()
    out = []
    counter = 0
    while len(out) < ROUNDS:
        block = hashlib.sha256(root + struct.pack('>I', counter)).digest()
        out.extend(v % 3 for v in block if v < 255)
        counter += 1
    return out[:ROUNDS]


def prove(statement, preimage):
    require(len(preimage) == 33 and h160(preimage) == claim_hash(statement), 'fixture preimage')
    seeds = [[os.urandom(32) for _ in range(ROUNDS)] for _ in range(3)]
    shares = np.empty((3, ROUNDS, 33), dtype=np.uint8)
    shares[:2] = np.frombuffer(os.urandom(2 * ROUNDS * 33), np.uint8).reshape(2, ROUNDS, 33)
    shares[2] = shares[0] ^ shares[1] ^ np.frombuffer(preimage, np.uint8)
    circuit = Circuit(seeds)
    outputs = circuit.hash160(shares)
    require(np.all(np.bitwise_xor.reduce(outputs, axis=0) == np.frombuffer(h160(preimage), np.uint8)), 'hashlib differential')
    n = circuit.index
    header = MAGIC + struct.pack('>I', n)
    public = bytearray()
    for r in range(ROUNDS):
        for p in range(3):
            output = outputs[p, r].tobytes()
            public.extend(view_commit(r, p, seeds[p][r], shares[p,r].tobytes(), circuit.log[p,r,:n], output))
            public.extend(output)
    proof = bytearray(header + public)
    for r, p in enumerate(challenges(statement, header, public)):
        q = (p + 1) % 3
        for party in (p, q):
            proof.extend(seeds[party][r])
            proof.extend(shares[party,r].tobytes())
        proof.extend(circuit.log[q,r,:n].tobytes())
    return bytes(proof), n


def verify(statement, proof):
    expected = np.frombuffer(claim_hash(statement), np.uint8)
    head = len(MAGIC) + 4
    require(len(proof) >= head and proof[:len(MAGIC)] == MAGIC, 'proof header')
    n = struct.unpack_from('>I', proof, len(MAGIC))[0]
    require(0 < n <= MAX_GATES, 'gate bound')
    public_end = head + ROUNDS * 3 * 52
    require(len(proof) == public_end + ROUNDS * (130 + 4*n), 'proof length')
    public = proof[head:public_end]
    views = np.frombuffer(public, np.uint8).reshape(ROUNDS, 3, 52)
    require(np.all(np.bitwise_xor.reduce(views[:,:,32:], axis=1) == expected), 'public HASH160')
    picks = challenges(statement, proof[:head], public)
    seeds = [[], []]
    shares = np.empty((2, ROUNDS, 33), dtype=np.uint8)
    neighbor = np.empty((ROUNDS, n), dtype='<u4')
    pos = public_end
    for r in range(ROUNDS):
        for j in range(2):
            seeds[j].append(proof[pos:pos+32])
            shares[j,r] = np.frombuffer(proof, np.uint8, 33, pos + 32)
            pos += 65
        neighbor[r] = np.frombuffer(proof, '<u4', n, pos)
        pos += n * 4
    circuit = Circuit(seeds, neighbor)
    outputs = circuit.hash160(shares)
    require(circuit.index == n and pos == len(proof), 'gate count')
    for r, p in enumerate(picks):
        for j in range(2):
            party = (p+j) % 3
            result = outputs[j,r].tobytes()
            require(result == views[r,party,32:].tobytes(), 'opened output')
            check = view_commit(r, party, seeds[j][r], shares[j,r].tobytes(), circuit.log[j,r], result)
            require(check == views[r,party,:32].tobytes(), 'opened commitment')


def flip(data, index):
    return data[:index] + bytes([data[index] ^ 1]) + data[index+1:]


def benchmark():
    x = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
    preimage = b'\x02' + x
    digest = h160(preimage)
    require(digest.hex() == '751e76e8199196d454941c45d1b3a323f1433bd6', 'known HASH160')
    # Exercise independent inputs, both SEC prefix bytes and padding boundaries.
    examples = [preimage, b'\x03'+x, bytes(33), b'\xff'*33, os.urandom(33)]
    clear = np.array([list(v) for v in examples], dtype=np.uint8)
    masks = np.frombuffer(os.urandom(2*clear.size), np.uint8).reshape(2,*clear.shape)
    sample = np.stack((masks[0], masks[1], clear ^ masks[0] ^ masks[1]))
    test = Circuit([[os.urandom(32) for _ in examples] for _ in range(3)])
    opened = np.bitwise_xor.reduce(test.hash160(sample), axis=0)
    require(all(row.tobytes() == h160(v) for row, v in zip(opened, examples)), 'multi-input HASH160 differential')
    statement = claim(digest)
    start = time.perf_counter_ns()
    proof, gates = prove(statement, preimage)
    prove_ms = (time.perf_counter_ns()-start)/1e6
    with tempfile.TemporaryDirectory() as directory:
        folder = Path(directory)
        sp, pp = folder/'statement.bin', folder/'proof.bin'
        sp.write_bytes(statement)
        pp.write_bytes(proof)
        cmd = [sys.executable, str(Path(__file__).resolve()), '--verify', str(sp), str(pp)]
        replay = json.loads(subprocess.check_output(cmd, text=True, timeout=120))
        require(replay['result'] == 'PASS', 'fresh verifier')
        size = pp.stat().st_size
    controls = {}
    for label, stmt, obj in (
        ('funding_outpoint', flip(statement, 32), proof), ('funding_amount', flip(statement, 68), proof),
        ('source_hash', flip(statement, 79), proof), ('destination_script', flip(statement, len(statement)-1), proof),
        ('destination_amount', flip(statement, 99), proof), ('neighbor_gate', statement, flip(proof, len(proof)-1)),
        ('truncation', statement, proof[:-1]), ('trailing_byte', statement, proof+b'\x00')):
        try:
            verify(stmt, obj)
        except ValueError as err:
            controls[label] = str(err)
        else:
            raise AssertionError('accepted changed ' + label)
    print(json.dumps({'schema':'sitoshi/dormant-p2wpkh-private-hash160/1', 'result':'PASS',
        'verify_cmd':VERIFY, 'serialized_proof_bytes':size, 'statement_bytes':len(statement),
        'private_input_bytes':len(preimage), 'public_digest_bytes':len(digest), 'repetitions':ROUNDS,
        'and_words_per_party_per_repetition':gates, 'hashlib_differential_inputs':len(examples),
        'payload_exceeds_4000000_bytes':size > 4000000, 'proof_sha256':hashlib.sha256(proof).hexdigest(),
        'one_pass_prove_ms':prove_ms, 'fresh_process_verify_ms':replay['verify_ms'], 'rejections':controls,
        'timing_scope':'Single host run. Verification includes parsing and transcript checks, excludes file reads and interpreter startup.',
        'scope':'Synthetic payment, 33-byte preimage knowledge only. A descriptor holder can know the witness. No ownership claim, UTXO lookup, consensus rule or audited PQ security level. The fresh verifier shares circuit code.'}, sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == '--verify':
        statement, proof = (Path(p).read_bytes() for p in sys.argv[2:])
        start = time.perf_counter_ns()
        verify(statement, proof)
        print(json.dumps({'result':'PASS', 'verify_ms':(time.perf_counter_ns()-start)/1e6}))
    elif len(sys.argv) == 1:
        benchmark()
    else:
        raise SystemExit('usage: dormant_p2wpkh_private_hash160.py [--verify STATEMENT PROOF]')
