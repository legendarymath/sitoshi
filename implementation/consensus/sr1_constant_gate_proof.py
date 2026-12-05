"""Measure constant propagation in a complete three-party BIP-32 HMAC research proof.

Run from the repository root with python3 implementation/consensus/sr1_constant_gate_proof.py.
The public inputs are the right half of HMAC-SHA512('Bitcoin seed', seed64) and an
opaque payment digest. The payment digest enters the Fiat-Shamir transcript. This
encoding has its own circuit and format identifiers. It is a benchmark of two
lowerings, with no security-level or funded-wallet ownership claim.
"""
import array
import ctypes as ct
import hashlib
import hmac
import json
import os
import platform
import secrets
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from pathlib import Path


ROUNDS = 383
MASK = (1 << 64) - 1
NATIVE = r'''
#include <openssl/sha.h>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <vector>

extern "C" void pad_state(unsigned char pad, uint64_t *out) {
    unsigned char block[128];
    std::memset(block, pad, sizeof(block));
    const char key[] = "Bitcoin seed";
    for (size_t i = 0; i < sizeof(key)-1; ++i) block[i] ^= key[i];
    SHA512_CTX ctx;
    SHA512_Init(&ctx);
    SHA512_Update(&ctx, block, sizeof(block));
    for (unsigned i = 0; i < 8; ++i) out[i] = ctx.h[i];
}

static unsigned bit(const unsigned char *p, size_t i) {
    return (p[i >> 3] >> (i & 7)) & 1U;
}
static void put(unsigned char *p, size_t i, unsigned value) {
    p[i >> 3] |= static_cast<unsigned char>((value & 1U) << (i & 7));
}
static unsigned next_party(unsigned x) { return (x >> 1) | ((x & 1U) << 2); }

// first=3 evaluates all parties. Otherwise local slots 0,1 open first,first+1 mod 3.
// Wire bits in one byte belong to different parties, not to different circuit gates.
extern "C" void run(const uint32_t *program, size_t gates, const uint32_t *outputs,
                    size_t stride, unsigned first, const unsigned char *inputs,
                    const unsigned char *tapes, const unsigned char *neighbor,
                    unsigned char *logs, unsigned char *result) {
    const bool proving = first == 3;
    const unsigned count = proving ? 3 : 2;
    std::vector<unsigned char> w(514 + gates, 0);
    for (unsigned j = 0; j < count; ++j) {
        if (proving ? j == 0 : (first + j) % 3 == 0) w[1] |= 1U << j;
        for (unsigned k = 0; k < 512; ++k) w[k+2] |= bit(inputs + j*64, k) << j;
    }
    size_t nonlinear = 0;
    for (size_t i = 0; i < gates; ++i) {
        const uint32_t *g = program + 3*i;
        const unsigned a = w[g[1]], b = w[g[2]];
        unsigned z = a ^ b;
        if (g[0] == 1) {
            if (proving) {
                unsigned r = 0;
                for (unsigned j = 0; j < 3; ++j) r |= bit(tapes + j*stride, nonlinear) << j;
                z = (a & b) ^ (a & next_party(b)) ^ (next_party(a) & b) ^ r ^ next_party(r);
            } else {
                const unsigned own = ((a & b) ^ (a & (b >> 1)) ^ ((a >> 1) & b)) & 1U;
                z = (own ^ bit(tapes, nonlinear) ^ bit(tapes + stride, nonlinear))
                    | (bit(neighbor, nonlinear) << 1);
            }
            for (unsigned j = 0; j < count; ++j) put(logs + j*stride, nonlinear, z >> j);
            ++nonlinear;
        }
        w[514+i] = static_cast<unsigned char>(z);
    }
    for (unsigned j = 0; j < count; ++j)
        for (unsigned k = 0; k < 256; ++k) put(result + j*32, k, w[outputs[k]] >> j);
}
'''


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def xor_bytes(a, b):
    check(len(a) == len(b), 'share width')
    return bytes(x ^ y for x, y in zip(a, b))


def round_constants():
    # Fractional cube roots of the first 80 primes, with exact integer arithmetic.
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p*p <= n):
            primes.append(n)
        n += 1
    constants = []
    for p in primes:
        target = p << 192
        lo, hi = 0, 1 << 68
        while hi-lo > 1:
            mid = (hi+lo)//2
            if mid**3 <= target:
                lo = mid
            else:
                hi = mid
        constants.append(lo & MASK)
    check(constants[0] == 0x428a2f98d728ae22 and constants[-1] == 0x6c44198c4a475817, 'SHA-512 constants')
    return constants


def word(value):
    return tuple((value >> i) & 1 for i in range(64))


def rot(w, n):
    return w[n:] + w[:n]


def shift(w, n):
    return w[n:] + (0,)*n


def little_endian_bytes(values):
    if sys.byteorder == 'little':
        return values.tobytes()
    copy = array.array(values.typecode, values)
    copy.byteswap()
    return copy.tobytes()


class Circuit:
    def __init__(self, lib, folded, constants):
        self.lib = lib
        self.folded = folded
        self.program = array.array('I')
        check(self.program.itemsize == 4, 'native uint32 width')
        self.ands = 0
        self.constants = [word(k) for k in constants]
        msg = [tuple(2 + 64*i + 8*(7-k//8) + k%8 for k in range(64)) for i in range(8)]
        digest = self.compress(self.compress(msg, 0x36), 0x5c)
        self.outputs = array.array('I', (w[8*b+k] for w in digest[4:] for b in reversed(range(8)) for k in range(8)))
        self.ng = len(self.program)//3
        self.stride = (self.ands+7)//8
        self.native_program = (ct.c_uint32 * len(self.program)).from_buffer(self.program)
        self.native_outputs = (ct.c_uint32 * 256).from_buffer(self.outputs)
        circuit_id = sha(little_endian_bytes(self.program) + little_endian_bytes(self.outputs))
        self.header = b'S1CG' + struct.pack('<BBHI', 1, int(folded), ROUNDS, self.ands) + circuit_id

    def gate(self, op, a, b):
        if self.folded:
            if op == 1:
                if a == 0 or b == 0:
                    return 0
                if a == 1:
                    return b
                if b == 1:
                    return a
            else:
                if a == 0:
                    return b
                if b == 0:
                    return a
                if a == b == 1:
                    return 0
        index = 514 + len(self.program)//3
        self.program.extend((op, a, b))
        self.ands += op
        return index

    def xor(self, a, b):
        return self.gate(0, a, b)

    def mul(self, a, b):
        return self.gate(1, a, b)

    def xor3(self, a, b, c):
        return tuple(self.xor(self.xor(x, y), z) for x, y, z in zip(a, b, c))

    def add(self, a, b):
        carry = 0
        out = []
        for i, (x, y) in enumerate(zip(a, b)):
            xy = self.xor(x, y)
            out.append(self.xor(xy, carry))
            if i < 63:
                carry = self.xor(x, self.mul(xy, self.xor(x, carry)))
        return tuple(out)

    def compress(self, block_prefix, pad):
        state = (ct.c_uint64 * 8)()
        self.lib.pad_state(pad, state)
        initial = [word(x) for x in state]
        a, b, c, d, e, f, g, h = initial
        schedule = list(block_prefix) + [word(1 << 63)] + [word(0)]*6 + [word(1536)]
        for i in range(80):
            if i >= 16:
                u, v = schedule[i-15], schedule[i-2]
                s0 = self.xor3(rot(u, 1), rot(u, 8), shift(u, 7))
                s1 = self.xor3(rot(v, 19), rot(v, 61), shift(v, 6))
                schedule.append(self.add(self.add(self.add(schedule[i-16], s0), schedule[i-7]), s1))
            choose = tuple(self.xor(z, self.mul(x, self.xor(y, z))) for x, y, z in zip(e, f, g))
            majority = tuple(self.xor(x, self.mul(self.xor(x, y), self.xor(x, z))) for x, y, z in zip(a, b, c))
            big1 = self.xor3(rot(e, 14), rot(e, 18), rot(e, 41))
            big0 = self.xor3(rot(a, 28), rot(a, 34), rot(a, 39))
            t1 = self.add(self.add(self.add(self.add(h, big1), choose), self.constants[i]), schedule[i])
            t2 = self.add(big0, majority)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(initial, (a, b, c, d, e, f, g, h))]

    def evaluate(self, first, seeds, shares, neighbor=b''):
        count = 3 if first == 3 else 2
        check(len(seeds) == len(shares) == count and all(len(s) == 32 for s in seeds) and all(len(s) == 64 for s in shares), 'view shape')
        check(len(neighbor) == (0 if first == 3 else self.stride), 'neighbor width')
        tapes = b''.join(hashlib.shake_256(b'S1CG/tape/v1' + s).digest(self.stride) for s in seeds)
        logs = ct.create_string_buffer(count*self.stride)
        outs = ct.create_string_buffer(count*32)
        self.lib.run(self.native_program, self.ng, self.native_outputs, self.stride, first,
                     b''.join(shares), tapes, neighbor, logs, outs)
        log, out = logs.raw, outs.raw
        return ([log[i*self.stride:(i+1)*self.stride] for i in range(count)],
                [out[i*32:(i+1)*32] for i in range(count)])


def context(circuit, claim, payment):
    check(len(claim) == len(payment) == 32, 'public input width')
    return sha(b'S1CG/statement/v1' + circuit.header + claim + payment)


def commitment(ctx, i, party, seed, share, log, out):
    return sha(b'S1CG/view/v1' + ctx + struct.pack('<HB', i, party) + seed + share + log + out)


def challenges(transcript):
    xof = hashlib.shake_256(b'S1CG/challenge/v1' + transcript.digest())
    length = 2*ROUNDS
    while True:
        trits = [x % 3 for x in xof.digest(length) if x < 255]
        if len(trits) >= ROUNDS:
            return trits[:ROUNDS]
        length *= 2


def make_views(circuit, secret):
    a, b = secrets.token_bytes(64), secrets.token_bytes(64)
    shares = [a, b, xor_bytes(xor_bytes(secret, a), b)]
    seeds = [secrets.token_bytes(32) for _ in range(3)]
    logs, out = circuit.evaluate(3, seeds, shares)
    return seeds, shares, logs, out


def chain_code(secret):
    return hmac.new(b'Bitcoin seed', secret, hashlib.sha512).digest()[32:]


def prove(circuit, secret, claim, payment):
    ctx = context(circuit, claim, payment)
    transcript = hashlib.sha256(ctx)
    rounds = []
    for i in range(ROUNDS):
        seeds, shares, logs, out = make_views(circuit, secret)
        check(xor_bytes(xor_bytes(out[0], out[1]), out[2]) == claim, 'HMAC oracle mismatch')
        commits = [commitment(ctx, i, j, seeds[j], shares[j], logs[j], out[j]) for j in range(3)]
        transcript.update(b''.join(commits + out))
        rounds.append((seeds, shares, logs, commits))
    wire = bytearray(circuit.header)
    for e, (seeds, shares, logs, commits) in zip(challenges(transcript), rounds):
        f, hidden = (e+1)%3, (e+2)%3
        wire.extend(bytes([e]) + commits[hidden] + seeds[e] + shares[e] + seeds[f] + shares[f] + logs[f])
    return bytes(wire)


def verify(circuit, wire, claim, payment):
    pos = len(circuit.header)
    if len(wire) != pos + ROUNDS*(225+circuit.stride) or not wire.startswith(circuit.header):
        return False
    ctx = context(circuit, claim, payment)
    transcript = hashlib.sha256(ctx)
    opened = []
    for i in range(ROUNDS):
        e = wire[pos]
        if e >= 3:
            return False
        f, hidden = (e+1)%3, (e+2)%3
        opened.append(e)
        commits = [None]*3
        commits[hidden] = wire[pos+1:pos+33]
        seeds = [wire[pos+33:pos+65], wire[pos+129:pos+161]]
        shares = [wire[pos+65:pos+129], wire[pos+161:pos+225]]
        pos += 225
        neighbor = wire[pos:pos+circuit.stride]
        pos += circuit.stride
        if circuit.ands%8 and neighbor[-1] >> (circuit.ands%8):
            return False
        logs, pair = circuit.evaluate(e, seeds, shares, neighbor)
        out = [None]*3
        out[e], out[f] = pair
        out[hidden] = xor_bytes(xor_bytes(claim, pair[0]), pair[1])
        for k, j in enumerate((e, f)):
            commits[j] = commitment(ctx, i, j, seeds[k], shares[k], logs[k], out[j])
        transcript.update(b''.join(commits + out))
    return opened == challenges(transcript)


def flip_first(data):
    return bytes([data[0] ^ 1]) + data[1:]


def measure(lib):
    constants = round_constants()
    circuits = {name: Circuit(lib, folded, constants) for name, folded in [('literal', False), ('folded', True)]}
    secret, payment = secrets.token_bytes(64), secrets.token_bytes(32)
    claim = chain_code(secret)
    proofs, profiles = {}, {}
    for name, circuit in circuits.items():
        for fixture in (bytes(64), bytes([255])*64, bytes(range(64))):
            out = make_views(circuit, fixture)[3]
            check(xor_bytes(xor_bytes(*out[:2]), out[2]) == chain_code(fixture), 'edge fixture HMAC')
        proof = prove(circuit, secret, claim, payment)
        proofs[name] = proof
        check(verify(circuit, proof, claim, payment), 'honest verification')
        check(not verify(circuit, proof[:-1], claim, payment), 'truncation accepted')
        check(not verify(circuit, proof+b'\0', claim, payment), 'trailing data accepted')
        check(not verify(circuit, proof, claim, flip_first(payment)), 'changed payment accepted')
        check(not verify(circuit, proof, flip_first(claim), payment), 'changed chain code accepted')
        offset = len(circuit.header) + 225
        changed = bytearray(proof)
        changed[offset] ^= 1
        check(not verify(circuit, bytes(changed), claim, payment), 'changed neighbor message accepted')
        profiles[name] = {'serialized_bytes': len(proof), 'and_gates': circuit.ands,
                          'xor_gates': circuit.ng-circuit.ands, 'neighbor_bytes_per_round': circuit.stride,
                          'wire_sha256': sha(proof).hex(), 'circuit_sha256': circuit.header[-32:].hex()}
    check(not verify(circuits['folded'], proofs['literal'], claim, payment), 'wrong circuit accepted')
    savings = len(proofs['literal']) - len(proofs['folded'])
    check(savings == ROUNDS*(circuits['literal'].stride-circuits['folded'].stride) and savings > 0, 'wire accounting')
    rows = []
    for i, first in enumerate(('literal', 'folded', 'folded', 'literal')):
        row = {'pair': i, 'first': first}
        for name in (first, 'folded' if first == 'literal' else 'literal'):
            start = time.thread_time_ns()
            ok = verify(circuits[name], proofs[name], claim, payment)
            row[name+'_thread_ns'] = time.thread_time_ns()-start
            check(ok, 'timed verification failed')
        rows.append(row)
    for name in profiles:
        profiles[name]['median_verify_ms'] = statistics.median(r[name+'_thread_ns'] for r in rows)/1e6
    return {'schema': 1, 'status': 'PASS', 'repetitions': ROUNDS, 'profiles': profiles,
            'serialized_bytes_saved': savings, 'paired_timings': rows,
            'scope': 'One fresh proof per profile, same secret and opaque payment digest. Python parses and hashes the transcript; C++ evaluates the circuit. No transaction parsing, funded-wallet linkage, quantum security estimate or Turn 1208 wire compatibility.'}


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    flags = ['-O3', '-std=c++17', '-fPIC', '-shared', '-Wall', '-Wextra', '-Wno-deprecated-declarations']
    with tempfile.TemporaryDirectory() as tmp:
        src, so = Path(tmp)/'views.cpp', Path(tmp)/'views.so'
        src.write_text(NATIVE)
        subprocess.run(['g++', *flags, str(src), '-o', str(so), '-lcrypto'], check=True)
        lib = ct.CDLL(str(so))
        lib.pad_state.argtypes = [ct.c_ubyte, ct.POINTER(ct.c_uint64)]
        lib.pad_state.restype = None
        ptr = ct.POINTER(ct.c_uint32)
        lib.run.argtypes = [ptr, ct.c_size_t, ptr, ct.c_size_t, ct.c_uint, ct.c_char_p, ct.c_char_p, ct.c_char_p, ct.c_void_p, ct.c_void_p]
        lib.run.restype = None
        data = measure(lib)
    data.update(cpu=cpu, machine=platform.machine(), python=platform.python_version(), compiler_flags=flags,
                compiler=subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
                source_sha256=sha(Path(__file__).read_bytes()).hex())
    dest = Path('benchmarks/sr1_constant_gate_proof.json')
    dest.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=dest.parent, delete=False) as f:
        json.dump(data, f, indent=2, allow_nan=False)
        f.write('\n')
        temp = f.name
    os.replace(temp, dest)
    print(json.dumps(data, allow_nan=False))


if __name__ == '__main__':
    main()
