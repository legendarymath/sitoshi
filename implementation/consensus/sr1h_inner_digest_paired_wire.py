"""Measure the R8/R9 statement change under one research MPC-in-the-head encoding.

Run from the repository root with Python 3 and a C compiler. The verifier mode
reads only a public statement and a proof. The native kernel evaluates Boolean
shares. Python constructs the circuit, serializes views and checks Fiat-Shamir.
"""
import argparse
import ctypes
import hashlib
import hmac
import json
import math
import os
import platform
import secrets
import statistics
import subprocess
import sys
import tempfile
import time
from array import array
from pathlib import Path


REPS = 219
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
MASK64 = (1 << 64) - 1
MAGIC = b'SHAB1'
DOMAIN = b'Sitoshi/SR1H/paired-wire/1\x00'
SOURCE = Path(__file__).resolve()
ROOT = SOURCE.parents[2]
DATASET = ROOT / 'benchmarks/sr1h_inner_digest_paired_wire.json'


def require(test, message):
    if not test:
        raise ValueError(message)


def xor_bytes(a, b):
    require(len(a) == len(b), 'unequal XOR widths')
    return bytes(x ^ y for x, y in zip(a, b))


def joined(shares):
    return xor_bytes(xor_bytes(shares[0], shares[1]), shares[2])


def fixture():
    seed = bytes(range(16))
    digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    scalar, chain = int.from_bytes(digest[:32], 'big'), digest[32:]
    require(0 < scalar < ORDER, 'invalid fixture master')
    for child in (84, 0):
        index = (0x80000000 + child).to_bytes(4, 'big')
        digest = hmac.digest(chain, b'\x00' + scalar.to_bytes(32, 'big') + index, 'sha512')
        tweak = int.from_bytes(digest[:32], 'big')
        scalar, chain = (scalar + tweak) % ORDER, digest[32:]
        require(tweak < ORDER and scalar != 0, 'invalid fixture child')
    parent_and_index = scalar.to_bytes(32, 'big') + bytes.fromhex('80000000')
    message = b'\x00' + parent_and_index
    keyblock = chain.ljust(128, b'\x00')
    inner = hashlib.sha512(xor_bytes(keyblock, b'\x36' * 128) + message).digest()
    outer = hmac.digest(chain, message, 'sha512')
    require(hashlib.sha512(xor_bytes(keyblock, b'\x5c' * 128) + inner).digest() == outer, 'fixture HMAC mismatch')
    return chain, parent_and_index + outer, inner


def cube_root(x):
    lo, hi = 0, 1 << ((x.bit_length() + 2) // 3)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 3 <= x:
            lo = mid
        else:
            hi = mid
    return lo


PRIMES = [p for p in range(2, 410) if all(p % d for d in range(2, math.isqrt(p) + 1))][:80]
IV = [math.isqrt(p << 128) & MASK64 for p in PRIMES[:8]]
K = [cube_root(p << 192) & MASK64 for p in PRIMES]


def bits(value, width):
    return [(value >> i) & 1 for i in range(width)]


def public(data):
    return [bits(x, 8) for x in data]


def rotate(word, n):
    return word[n:] + word[:n]


class Circuit:
    def __init__(self, mode, statement):
        require(mode in ('R8', 'R9'), 'unknown statement mode')
        require(len(statement) == (100 if mode == 'R8' else 164), 'wrong public statement width')
        require(0 < int.from_bytes(statement[:32], 'big') < ORDER, 'invalid public parent scalar')
        require(statement[32] & 128, 'expected a hardened child index')
        require(array('I').itemsize == 4, 'requires 32-bit unsigned circuit indices')
        self.expected = statement[36:]
        self.gates = array('I')
        self.ands = 0
        secret = [list(range(2 + 8*i, 10 + 8*i)) for i in range(32)] + public(bytes(96))
        def keyed_state(pad):
            block = [[self.xor(w, (pad >> j) & 1) for j, w in enumerate(byte)] for byte in secret]
            return self.compress([bits(n, 64) for n in IV], block)
        message = public(b'\x00' + statement[:36])
        inner = self.finish(keyed_state(0x36), message)
        outer_message = inner if mode == 'R8' else public(statement[100:])
        outer = self.finish(keyed_state(0x5c), outer_message)
        outputs = outer if mode == 'R8' else outer + inner
        self.outputs = array('I', (w for byte in outputs for w in byte))
        self.view_bytes = (self.ands + 7) // 8

    def gate(self, a, b, nonlinear):
        index = 258 + len(self.gates) // 2
        self.gates.extend((a | (int(nonlinear) << 31), b))
        self.ands += int(nonlinear)
        return index

    def xor(self, a, b):
        if a == b:
            return 0
        if not a or not b:
            return a or b
        return self.gate(a, b, False)

    def conjunction(self, a, b):
        if not a or not b:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.gate(a, b, True)

    def majority(self, a, b, c):
        return self.xor(a, self.conjunction(self.xor(a, b), self.xor(a, c)))

    def add(self, *words):
        result = words[0]
        for word in words[1:]:
            carry, total = 0, []
            for i, (a, b) in enumerate(zip(result, word)):
                ab = self.xor(a, b)
                total.append(self.xor(ab, carry))
                if i != 63:
                    carry = self.xor(a, self.conjunction(ab, self.xor(a, carry)))
            result = total
        return result

    def sigma(self, word, a, b, c, shift=False):
        last = word[c:] + [0]*c if shift else rotate(word, c)
        return [self.xor(self.xor(x, y), z) for x, y, z in zip(rotate(word, a), rotate(word, b), last)]

    def compress(self, state, block):
        require(len(block) == 128, 'wrong SHA-512 block width')
        schedule = [sum(reversed(block[i:i+8]), []) for i in range(0, 128, 8)]
        for i in range(16, 80):
            schedule.append(self.add(self.sigma(schedule[i-2], 19, 61, 6, True), schedule[i-7], self.sigma(schedule[i-15], 1, 8, 7, True), schedule[i-16]))
        a, b, c, d, e, f, g, h = state
        for i in range(80):
            choose = [self.xor(z, self.conjunction(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
            maj = [self.majority(x, y, z) for x, y, z in zip(a, b, c)]
            t1 = self.add(h, self.sigma(e, 14, 18, 41), choose, bits(K[i], 64), schedule[i])
            t2 = self.add(self.sigma(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(old, new) for old, new in zip(state, (a, b, c, d, e, f, g, h))]

    def finish(self, state, message):
        length = len(message)
        padding = b'\x80' + bytes(111-length) + ((128+length)*8).to_bytes(16, 'big')
        state = self.compress(state, message + public(padding))
        return [word[j:j+8] for word in state for j in range(56, -1, -8)]


# Three adjacent cyclic parties fit in the low bits of a byte. In verifier
# mode the two opened parties are relabelled 0 and 1. Party 0 is recomputed
# from both views. Party 1's AND outputs come from the supplied packed view.
KERNEL = r'''
#include <stdint.h>
#include <stdlib.h>
static unsigned bit(const unsigned char *p, size_t i) {
    return (p[i / 8] >> (i % 8)) & 1u;
}
static unsigned gather(const unsigned char *p, size_t stride, size_t i) {
    return bit(p, i) | (bit(p + stride, i) << 1) | (bit(p + 2 * stride, i) << 2);
}
static unsigned next_party(unsigned x) { return (x >> 1) | ((x & 1u) << 2); }
int replay(const uint32_t *gates, size_t ngates, const uint32_t *outputs,
           size_t outbytes, size_t viewbytes, const unsigned char *shares,
           const unsigned char *tapes, unsigned char *views, unsigned char *out,
           int verify) {
    unsigned char *v = malloc(258 + ngates);
    if (!v) return 1;
    v[0] = 0; v[1] = 7;
    for (size_t j = 0; j < 256; ++j) v[2+j] = gather(shares, 32, j);
    size_t k = 0;
    for (size_t i = 0; i < ngates; ++i) {
        uint32_t opcode = gates[2*i];
        unsigned x = v[opcode & 0x7fffffffu], y = v[gates[2*i+1]], z;
        if (!(opcode >> 31)) z = x ^ y;
        else {
            unsigned r = gather(tapes, viewbytes, k);
            z = (x & y) ^ (x & next_party(y)) ^ (next_party(x) & y) ^ r ^ next_party(r);
            if (verify) z = (z & 1u) | (bit(views + viewbytes, k) << 1);
            for (unsigned p = 0; p < (verify ? 1u : 3u); ++p)
                views[p * viewbytes + k / 8] |= ((z >> p) & 1u) << (k % 8);
            ++k;
        }
        v[258+i] = (unsigned char)z;
    }
    for (size_t j = 0; j < 8*outbytes; ++j) {
        unsigned z = v[outputs[j]];
        for (unsigned p = 0; p < 3; ++p)
            out[p*outbytes + j/8] |= ((z >> p) & 1u) << (j%8);
    }
    free(v);
    return ((k+7)/8 != viewbytes);
}
'''


class Native:
    def __init__(self, so):
        self.run = ctypes.CDLL(str(so)).replay
        ptr, size = ctypes.c_void_p, ctypes.c_size_t
        self.run.argtypes = [ptr, size, ptr, size, size, ptr, ptr, ptr, ptr, ctypes.c_int]
        self.run.restype = ctypes.c_int

    def evaluate(self, circuit, seeds, shares, second=None):
        width = circuit.view_bytes
        count = 3 if second is None else 2
        require(len(seeds) == len(shares) == count, 'wrong party count')
        tapes = b''.join(hashlib.shake_256(DOMAIN + b'tape' + seed).digest(width) for seed in seeds)
        tapes += bytes((3-count) * width)
        inputs = b''.join(shares) + bytes((3-count) * 32)
        views = ctypes.create_string_buffer(3 * width)
        if second is not None:
            require(len(second) == width, 'wrong view width')
            if circuit.ands % 8:
                require(second[-1] >> (circuit.ands % 8) == 0, 'noncanonical view padding')
            ctypes.memmove(ctypes.addressof(views) + width, second, width)
        outlen = len(circuit.expected)
        outputs = ctypes.create_string_buffer(3*outlen)
        rc = self.run(circuit.gates.buffer_info()[0], len(circuit.gates)//2, circuit.outputs.buffer_info()[0], outlen, width, inputs, tapes, views, outputs, second is not None)
        require(rc == 0, 'native circuit error')
        raw, out = views.raw, outputs.raw
        return ([raw[p*width:(p+1)*width] for p in range(count)], [out[p*outlen:(p+1)*outlen] for p in range(count)])


def commit(rep, party, seed, share, view, output):
    return hashlib.sha256(DOMAIN + b'view' + rep.to_bytes(2, 'big') + bytes([party]) + seed + share + view + output).digest()


def challenges(mode, statement, transcripts):
    shake = hashlib.shake_256(DOMAIN + b'challenge' + mode.encode() + statement + b''.join(transcripts))
    length = 2*REPS
    while True:
        indices = [value % 3 for value in shake.digest(length) if value < 255]
        if len(indices) >= REPS:
            return indices[:REPS]
        length *= 2


def header(mode):
    return MAGIC + mode.encode() + REPS.to_bytes(2, 'big')


def prove(native, circuit, mode, statement, key):
    rows, transcripts = [], []
    for rep in range(REPS):
        seeds = [secrets.token_bytes(32) for _ in range(3)]
        first, second = secrets.token_bytes(32), secrets.token_bytes(32)
        shares = [first, second, xor_bytes(xor_bytes(first, second), key)]
        views, outputs = native.evaluate(circuit, seeds, shares)
        require(joined(outputs) == circuit.expected, 'circuit differs from independent HMAC fixture')
        commits = [commit(rep, i, seeds[i], shares[i], views[i], outputs[i]) for i in range(3)]
        transcripts.append(b''.join(commits + outputs))
        rows.append((seeds, shares, views, commits))
    proof = bytearray(header(mode))
    for e, (seeds, shares, views, commits) in zip(challenges(mode, statement, transcripts), rows):
        f, hidden = (e+1)%3, (e+2)%3
        proof.extend(bytes([e]) + commits[hidden] + seeds[e] + seeds[f] + shares[e] + shares[f] + views[f])
    return bytes(proof)


def verify(native, circuit, mode, statement, proof):
    prefix = header(mode)
    rowlen = 161 + circuit.view_bytes
    require(len(proof) == len(prefix) + REPS*rowlen and proof.startswith(prefix), 'invalid framing')
    opened, transcripts = [], []
    for rep in range(REPS):
        offset = len(prefix) + rep*rowlen
        row = proof[offset:offset+rowlen]
        e = row[0]
        require(e < 3, 'invalid party')
        f, hidden = (e+1)%3, (e+2)%3
        seeds, shares = [row[33:65], row[65:97]], [row[97:129], row[129:161]]
        views, outputs = native.evaluate(circuit, seeds, shares, row[161:])
        commits, ordered = [None]*3, [None]*3
        commits[hidden] = row[1:33]
        ordered[hidden] = xor_bytes(xor_bytes(outputs[0], outputs[1]), circuit.expected)
        for local, party in enumerate((e, f)):
            ordered[party] = outputs[local]
            commits[party] = commit(rep, party, seeds[local], shares[local], views[local], outputs[local])
        transcripts.append(b''.join(commits + ordered))
        opened.append(e)
    require(opened == challenges(mode, statement, transcripts), 'challenge mismatch')


def verifier_process(args):
    statement = Path(args.statement).read_bytes()
    proof = Path(args.proof).read_bytes()
    native = Native(args.library)
    start = time.thread_time_ns()
    circuit = Circuit(args.mode, statement)
    built = time.thread_time_ns()
    try:
        verify(native, circuit, args.mode, statement, proof)
    except ValueError as exc:
        print(json.dumps({'accepted': False, 'reason': str(exc)}))
        return 2
    end = time.thread_time_ns()
    print(json.dumps({'accepted': True, 'circuit_build_ns': built-start, 'verify_ns': end-built}))
    return 0


def check_file(so, mode, statement_file, proof_file, expected=True):
    cmd = [sys.executable, str(SOURCE), '--verify', '--mode', mode, '--library', str(so), '--statement', str(statement_file), '--proof', str(proof_file)]
    proc = subprocess.run(cmd, capture_output=True, text=True)
    require(proc.returncode == (0 if expected else 2), f'verifier exited {proc.returncode}: {proc.stderr[-1000:]}')
    receipt = json.loads(proc.stdout)
    require(receipt['accepted'] is expected, 'unexpected verifier result')
    return receipt


def benchmark(tmp):
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    so, cfile = tmp/'replay.so', tmp/'replay.c'
    cfile.write_text(KERNEL, encoding='utf-8')
    subprocess.run(['cc', '-O3', '-std=c11', '-shared', '-fPIC', str(cfile), '-o', str(so)], check=True)
    native = Native(so)
    key, base, inner = fixture()
    panels = {}
    for mode, statement in [('R8', base), ('R9', base+inner)]:
        circuit = Circuit(mode, statement)
        start = time.thread_time_ns()
        proof = prove(native, circuit, mode, statement, key)
        prover_ns = time.thread_time_ns() - start
        (tmp/f'{mode}.stmt').write_bytes(statement)
        (tmp/f'{mode}.proof').write_bytes(proof)
        panels[mode] = {'and_gates': circuit.ands, 'xor_gates': len(circuit.gates)//2-circuit.ands, 'proof_bytes': len(proof), 'statement_bytes': len(statement), 'combined_bytes': len(proof)+len(statement), 'bytes_per_opened_and_view': circuit.view_bytes, 'proof_sha256': hashlib.sha256(proof).hexdigest(), 'public_statement_hex': statement.hex(), 'prover_thread_ns': prover_ns, 'trials': []}
        del circuit, proof
    for trial in range(4):
        order = ('R8', 'R9') if trial % 2 == 0 else ('R9', 'R8')
        for position, mode in enumerate(order):
            receipt = check_file(so, mode, tmp/f'{mode}.stmt', tmp/f'{mode}.proof')
            panels[mode]['trials'].append({'trial': trial, 'position': position, 'build_ns': receipt['circuit_build_ns'], 'verify_ns': receipt['verify_ns']})
    for mode, panel in panels.items():
        panel['median_verify_ms'] = statistics.median(r['verify_ns'] for r in panel['trials']) / 1e6
        panel['median_build_plus_verify_ms'] = statistics.median(r['build_ns']+r['verify_ns'] for r in panel['trials']) / 1e6
        original = (tmp/f'{mode}.proof').read_bytes()
        bad = bytearray(original)
        bad[len(header(mode))+1] ^= 1
        for name, wire in [('changed_hidden_commitment', bad), ('truncated_proof', original[:-1])]:
            path = tmp/'bad.proof'
            path.write_bytes(wire)
            reason = check_file(so, mode, tmp/f'{mode}.stmt', path, False)['reason']
            panel.setdefault('rejections', {})[name] = reason
    # Construct a consistent outer compression around the *wrong* public inner
    # digest. The circuit must still expose the independently computed real inner.
    wrong_inner = bytes([inner[0]^1]) + inner[1:]
    opad = xor_bytes(key.ljust(128, b'\x00'), b'\x5c'*128)
    wrong_outer = hashlib.sha512(opad + wrong_inner).digest()
    altered = base[:36] + wrong_outer + wrong_inner
    circuit = Circuit('R9', altered)
    _, outputs = native.evaluate(circuit, [bytes([p])*32 for p in range(3)], [bytes(32), key, bytes(32)])
    require(joined(outputs) == wrong_outer + inner and joined(outputs) != circuit.expected, 'R9 failed to constrain its inner digest')
    bad_stmt = tmp/'wrong-inner.stmt'
    bad_stmt.write_bytes(altered)
    panels['R9']['rejections']['changed_inner_with_recomputed_outer'] = check_file(so, 'R9', bad_stmt, tmp/'R9.proof', False)['reason']
    return {'schema': 1, 'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery', 'fixture': 'public BIP-32 seed 000102030405060708090a0b0c0d0e0f, final hardened step of m/84h/0h/0h', 'backend': 'three-party Boolean MPC-in-the-head research encoder, shared ripple-adder kernel', 'repetitions': REPS, 'cpu_affinity': [cpu], 'platform': platform.platform(), 'python': platform.python_version(), 'compiler': subprocess.check_output(['cc', '--version'], text=True).splitlines()[0], 'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(), 'panels': panels, 'r8_minus_r9_combined_bytes': panels['R8']['combined_bytes']-panels['R9']['combined_bytes'], 'r9_bytes_over_30000': panels['R9']['combined_bytes']-30000, 'scope': 'One public derivation fixture. Sizes cover a public HMAC statement and its research proof. Verification samples include tape expansion, openings, commitments and challenge checks. Circuit construction is separately timed. File reads and process startup are excluded. VOLE size, protocol soundness, wallet authorization and Bitcoin transaction acceptance require separate evidence.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verify', action='store_true')
    parser.add_argument('--mode', choices=['R8', 'R9'])
    for field in ('library', 'statement', 'proof'):
        parser.add_argument('--'+field)
    args = parser.parse_args()
    if args.verify:
        if not all((args.mode, args.library, args.statement, args.proof)):
            parser.error('verifier requires mode, library, statement and proof')
        return verifier_process(args)
    with tempfile.TemporaryDirectory() as directory:
        result = benchmark(Path(directory))
    encoded = json.dumps(result, indent=2, sort_keys=True) + '\n'
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, encoding='utf-8', delete=False) as temp:
        temp.write(encoded)
        pending = Path(temp.name)
    try:
        require(json.loads(pending.read_text(encoding='utf-8')) == result, 'dataset readback failed')
        os.replace(pending, DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(encoded, end='')
    return 0


if __name__ == '__main__':
    sys.exit(main())
