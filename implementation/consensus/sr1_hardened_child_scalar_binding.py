"""Measure two SR-1 research statements on disposable BIP-32 material.

Python builds a Boolean circuit. A native Rust kernel executes the three-party
XOR-sharing protocol. The verifier consumes wire bytes, the public statement
and the circuit. It receives neither a witness nor prover state. This experiment
uses a publicly supplied child scalar. It does not authorize revealing a live
spending key. Publication priority, chain enforcement and QROM security are open.
"""
import ctypes as ct
import hashlib
import hmac
import json
import math
import os
import platform
import statistics
import struct
import subprocess
import sys
import tempfile
import time
from array import array
from pathlib import Path

ROUNDS = 219
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P = 2**256 - 2**32 - 977
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
INDEX = bytes.fromhex('80000000')
MAGIC = b'SHC1'
DOMAIN = b'Sitoshi/SR1/HardenedChild/experiment/v1/'
MODES = ('master_chain_code', 'hardened_child_scalar')


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def xor(a, b):
    require(len(a) == len(b), 'xor length')
    return bytes(x ^ y for x, y in zip(a, b))


def scalar_script(d):
    require(0 < d < N, 'public scalar range')
    def add(a, b):
        if a is None:
            return b
        if b is None:
            return a
        x, y = a
        u, v = b
        if x == u and (y + v) % P == 0:
            return None
        slope = (3*x*x * pow(2*y, -1, P) if a == b else (v-y) * pow(u-x, -1, P)) % P
        z = (slope*slope - x - u) % P
        return z, (slope*(x-z) - y) % P
    point, base = None, G
    while d:
        if d & 1:
            point = add(point, base)
        base = add(base, base)
        d >>= 1
    x, y = point
    pub = bytes([2 + (y & 1)]) + x.to_bytes(32, 'big')
    return b'\x00\x14' + hashlib.new('ripemd160', digest(pub)).digest()


def oracle(seed):
    master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    parent = int.from_bytes(master[:32], 'big')
    require(0 < parent < N, 'invalid master')
    child = hmac.digest(master[32:], b'\0' + master[:32] + INDEX, 'sha512')
    tweak = int.from_bytes(child[:32], 'big')
    d = (parent + tweak) % N
    require(tweak < N and d != 0, 'invalid child')
    return master[32:], d.to_bytes(32, 'big')


def icbrt(x):
    lo, hi = 0, 1 << ((x.bit_length()+2)//3)
    while lo + 1 < hi:
        mid = (lo + hi)//2
        if mid**3 <= x:
            lo = mid
        else:
            hi = mid
    return lo


PRIMES = [p for p in range(2, 410) if all(p % q for q in range(2, math.isqrt(p)+1))][:80]
require(len(PRIMES) == 80, 'SHA-512 prime table')
IV = [math.isqrt(p << 128) % 2**64 for p in PRIMES[:8]]
K = [icbrt(p << 192) % 2**64 for p in PRIMES]


def bits(n, width):
    return [(n >> i) & 1 for i in range(width)]


def literal(data):
    return [bits(v, 8) for v in data]


def from_be(octets):
    return [b for byte in reversed(octets) for b in byte]


def to_be(word):
    return [word[i:i+8] for i in range(len(word)-8, -1, -8)]


def rot(word, n):
    return word[n:] + word[:n]


class Circuit:
    def __init__(self):
        self.ops = array('I')
        self.ands = 0
        self.outputs = array('I')

    def gate(self, x, y, is_and):
        wire = 514 + len(self.ops)//2
        self.ops.extend((x | (int(is_and) << 31), y))
        self.ands += is_and
        return wire

    def xor(self, x, y):
        if x == y:
            return 0
        if x == 0 or y == 0:
            return x or y
        return self.gate(x, y, False)

    def mul(self, x, y):
        if x == 0 or y == 0:
            return 0
        if x == 1 or x == y:
            return y
        if y == 1:
            return x
        return self.gate(x, y, True)

    def choose(self, flag, yes, no):
        return self.xor(no, self.mul(flag, self.xor(yes, no)))

    def add(self, a, b, overflow=False):
        carry, result = 0, []
        for i, (x, y) in enumerate(zip(a, b)):
            result.append(self.xor(self.xor(x, y), carry))
            if overflow or i+1 < len(a):
                carry = self.xor(carry, self.mul(self.xor(x, carry), self.xor(y, carry)))
        return result, carry

    def sum_words(self, *items):
        layer = list(items)
        while len(layer) > 1:
            pairs = [self.add(layer[i], layer[i+1])[0] for i in range(0, len(layer)-1, 2)]
            layer = pairs + (layer[-1:] if len(layer) % 2 else [])
        return layer[0]

    def mix(self, v, i, j, k, shift=False):
        last = v[k:] + [0]*k if shift else rot(v, k)
        return [self.xor(self.xor(a, b), c) for a, b, c in zip(rot(v, i), rot(v, j), last)]

    def sha512(self, msg):
        size = len(msg)
        data = msg + literal(b'\x80' + bytes((111-size) % 128) + (8*size).to_bytes(16, 'big'))
        state = [bits(v, 64) for v in IV]
        for block in range(0, len(data), 128):
            w = [from_be(data[i:i+8]) for i in range(block, block+128, 8)]
            for i in range(16, 80):
                w.append(self.sum_words(w[i-16], self.mix(w[i-15], 1, 8, 7, True),
                                        w[i-7], self.mix(w[i-2], 19, 61, 6, True)))
            a, b, c, d, e, f, g, h = state
            for i in range(80):
                ch = [self.choose(x, y, z) for x, y, z in zip(e, f, g)]
                maj = [self.xor(x, self.mul(self.xor(x,y), self.xor(x,z))) for x,y,z in zip(a,b,c)]
                t = self.sum_words(h, self.mix(e, 14, 18, 41), ch, bits(K[i], 64), w[i])
                u = self.sum_words(self.mix(a, 28, 34, 39), maj)
                a,b,c,d,e,f,g,h = self.sum_words(t,u),a,b,c,self.sum_words(d,t),e,f,g
            state = [self.sum_words(x,y) for x,y in zip(state, (a,b,c,d,e,f,g,h))]
        return [byte for word in state for byte in to_be(word)]

    def mac(self, key, data):
        key = key + literal(bytes(128-len(key)))
        def pad(v):
            return [[self.xor(x, y) for x,y in zip(byte, bits(v,8))] for byte in key]
        return self.sha512(pad(0x5c) + self.sha512(pad(0x36) + data))

    def any_bit(self, word):
        result = 0
        for bit in word:
            result = self.choose(result, 1, bit)
        return result

    def child_sum(self, parent, tweak):
        delta = bits(2**256-N, 256)
        _, parent_high = self.add(parent, delta, True)
        _, tweak_high = self.add(tweak, delta, True)
        low, high = self.add(parent, tweak, True)
        reduced, ge_order = self.add(low, delta, True)
        reduce_flag = self.choose(high, 1, ge_order)
        d = [self.choose(reduce_flag, x, y) for x,y in zip(reduced, low)]
        valid = self.mul(self.any_bit(parent), self.any_bit(d))
        valid = self.mul(valid, self.mul(self.xor(1,parent_high), self.xor(1,tweak_high)))
        return d, valid

    def build(self, mode):
        seed = [list(range(2+8*i, 10+8*i)) for i in range(64)]
        master = self.mac(literal(b'Bitcoin seed'), seed)
        if mode == MODES[0]:
            result, valid = master[32:], 1
        else:
            child = self.mac(master[32:], literal(b'\0') + master[:32] + literal(INDEX))
            d, valid = self.child_sum(from_be(master[:32]), from_be(child[:32]))
            result = to_be(d)
        self.outputs.extend([b for byte in result for b in byte] + [valid])
        self.prune()
        self.opbuf = (ct.c_uint32 * len(self.ops)).from_buffer(self.ops)
        self.outbuf = (ct.c_uint32 * len(self.outputs)).from_buffer(self.outputs)
        self.stride = (self.ands+7)//8
        hh = hashlib.sha256(DOMAIN + b'circuit/' + mode.encode())
        hh.update(self.ops)
        hh.update(self.outputs)
        self.id = hh.digest()
        return self

    def prune(self):
        count = len(self.ops)//2
        live = bytearray(514 + count)
        for wire in self.outputs:
            live[wire] = 1
        for i in range(count-1, -1, -1):
            if live[514+i]:
                live[self.ops[2*i] & 0x7fffffff] = 1
                live[self.ops[2*i+1]] = 1
        mapping = array('I', range(514))
        kept = array('I')
        ands = 0
        for i in range(count):
            mapping.append(514 + len(kept)//2)
            if live[514+i]:
                left, right = self.ops[2*i], self.ops[2*i+1]
                kept.extend(((left & 0x80000000) | mapping[left & 0x7fffffff], mapping[right]))
                ands += left >> 31
        self.outputs = array('I', (mapping[w] for w in self.outputs))
        self.ops, self.ands = kept, ands


RUST = r'''
use std::slice;
fn bit(bytes: &[u8], i: usize) -> u8 { (bytes[i/8] >> (i%8)) & 1 }
fn set(bytes: &mut [u8], i: usize, v: u8) { bytes[i/8] |= v << (i%8); }

#[no_mangle]
pub unsafe extern "C" fn replay(op: *const u32, ng: usize, out: *const u32,
    ng_and: usize, lanes: usize, inputs: *const u8, tapes: *const u8,
    transcripts: *mut u8, result: *mut u8) -> usize {
    let ops = slice::from_raw_parts(op, 2*ng);
    let outputs = slice::from_raw_parts(out, 257);
    let stride = (ng_and+7)/8;
    let random = slice::from_raw_parts(tapes, lanes*stride);
    let input = slice::from_raw_parts(inputs, lanes*64);
    let tr = slice::from_raw_parts_mut(transcripts, lanes*stride);
    let res = slice::from_raw_parts_mut(result, lanes*33);
    let mut w = vec![0u8; 514+ng];
    w[1] = (1u8 << lanes)-1;
    for k in 0..lanes {
        for i in 0..512 { w[2+i] |= bit(&input[64*k..], i) << k; }
    }
    let mut j = 0usize;
    for (i, gate) in ops.chunks_exact(2).enumerate() {
        let a = w[(gate[0] & 0x7fffffff) as usize];
        let b = w[gate[1] as usize];
        w[514+i] = if gate[0] >> 31 == 0 { a^b } else {
            let mut value = 0;
            for k in 0..lanes {
                let t = if lanes == 2 && k == 1 { bit(&tr[stride..], j) } else {
                    let next = (k+1) % lanes;
                    let share = (((a>>k)&(b>>k)) ^ ((a>>k)&(b>>next)) ^ ((a>>next)&(b>>k))) & 1;
                    let v = share ^ bit(&random[k*stride..], j) ^ bit(&random[next*stride..], j);
                    set(&mut tr[k*stride..], j, v);
                    v
                };
                value |= t << k;
            }
            j += 1;
            value
        };
    }
    for (i, &wire) in outputs.iter().enumerate() {
        for k in 0..lanes { set(&mut res[33*k..], i, (w[wire as usize]>>k)&1); }
    }
    j
}
'''


def kernel(folder):
    path = Path(folder)/'replay.rs'
    lib = Path(folder)/'replay.so'
    path.write_text(RUST)
    subprocess.run(['rustc', '--edition=2021', '--crate-type=cdylib', '-C', 'opt-level=3', str(path), '-o', str(lib)], check=True)
    fn = ct.CDLL(str(lib)).replay
    p = ct.POINTER(ct.c_uint32)
    fn.argtypes = [p, ct.c_size_t, p, ct.c_size_t, ct.c_size_t, ct.c_char_p, ct.c_char_p, ct.c_void_p, ct.c_void_p]
    fn.restype = ct.c_size_t
    return fn


def expand(seed, stride):
    raw = hashlib.shake_256(DOMAIN+b'tape'+seed).digest(64+stride)
    return raw[:64], raw[64:]


def replay(fn, c, shares, tapes, second=None):
    lanes = len(shares)
    tr = ct.create_string_buffer(lanes*c.stride)
    if second is not None:
        ct.memmove(ct.addressof(tr)+c.stride, second, c.stride)
    out = ct.create_string_buffer(lanes*33)
    n = fn(c.opbuf, len(c.ops)//2, c.outbuf, c.ands, lanes, b''.join(shares), b''.join(tapes), tr, out)
    require(n == c.ands, 'native gate count')
    raw, ans = tr.raw, out.raw
    return ([raw[i*c.stride:(i+1)*c.stride] for i in range(lanes)],
            [ans[i*33:(i+1)*33] for i in range(lanes)])


def commit(i, k, seed, correction, transcript, output):
    h = hashlib.sha256(DOMAIN+b'view'+struct.pack('<HB', i, k)+seed+correction)
    h.update(transcript)
    h.update(output)
    return h.digest()


def challenge(state):
    found = []
    counter = 0
    while len(found) < ROUNDS:
        raw = digest(DOMAIN+b'challenge'+state+struct.pack('<I', counter))
        found.extend(b % 3 for b in raw if b < 252)
        counter += 1
    return found[:ROUNDS]


def statement(c, mode, value, script, payment):
    require(len(value) == len(payment) == 32, 'statement width')
    if mode == MODES[1]:
        require(scalar_script(int.from_bytes(value, 'big')) == script, 'enrolled output mismatch')
    else:
        require(mode == MODES[0] and script == b'', 'control statement')
    return DOMAIN+b'fs'+c.id+value+bytes([len(script)])+script+payment+struct.pack('<H', ROUNDS)


def prove(fn, c, witness, target, context):
    state = hashlib.sha256(context)
    rows = []
    for i in range(ROUNDS):
        seeds = [os.urandom(32) for _ in range(3)]
        expanded = [expand(s, c.stride) for s in seeds]
        shares, tapes = [x[0] for x in expanded], [x[1] for x in expanded]
        fix = xor(witness, xor(shares[0], xor(shares[1], shares[2])))
        shares[2] = xor(shares[2], fix)
        tr, out = replay(fn, c, shares, tapes)
        require(xor(out[0], xor(out[1], out[2])) == target, 'circuit disagrees with BIP-32 oracle')
        cs = [commit(i,k,seeds[k],fix if k == 2 else b'',tr[k],out[k]) for k in range(3)]
        state.update(b''.join(cs+out))
        rows.append((seeds, fix, tr, cs))
    root = state.digest()
    wire = bytearray(MAGIC+root)
    for k, (seeds, fix, tr, cs) in zip(challenge(root), rows):
        j, h = (k+1)%3, (k+2)%3
        wire.extend(cs[h]+seeds[k]+seeds[j]+(fix if h != 2 else b'')+tr[j])
    return bytes(wire)


def verify(fn, c, mode, value, script, payment, wire):
    try:
        context = statement(c, mode, value, script, payment)
    except ValueError:
        return False
    if wire[:4] != MAGIC or len(wire) < 36:
        return False
    root, offset = wire[4:36], 36
    challenges = challenge(root)
    expected = 36 + ROUNDS*(96+c.stride) + 64*sum(k != 0 for k in challenges)
    if len(wire) != expected:
        return False
    target = value+b'\x01'
    state = hashlib.sha256(context)
    for i,k in enumerate(challenges):
        j,h = (k+1)%3, (k+2)%3
        hidden, s0, s1 = (wire[offset+n:offset+n+32] for n in (0,32,64))
        offset += 96
        fix = wire[offset:offset+64] if h != 2 else b''
        offset += len(fix)
        supplied = wire[offset:offset+c.stride]
        offset += c.stride
        if c.ands % 8 and supplied[-1] >> (c.ands%8):
            return False
        a,t0 = expand(s0,c.stride)
        b,t1 = expand(s1,c.stride)
        shares = [xor(a,fix) if k == 2 else a, xor(b,fix) if j == 2 else b]
        tr,out = replay(fn,c,shares,[t0,t1],supplied)
        outputs, commitments = [None]*3, [None]*3
        outputs[k], outputs[j] = out
        outputs[h] = xor(target, xor(*out))
        commitments[h] = hidden
        commitments[k] = commit(i,k,s0,fix if k == 2 else b'',tr[0],out[0])
        commitments[j] = commit(i,j,s1,fix if j == 2 else b'',tr[1],out[1])
        state.update(b''.join(commitments+outputs))
    return offset == len(wire) and hmac.compare_digest(state.digest(),root)


def boundary_tests():
    c = Circuit()
    for a,b in [(0,1),(N,1),(1,N),(1,0),(N-1,1),(N-1,2),(N-1,N-1),(2**255,2**255)]:
        word, good = c.child_sum(bits(a,256),bits(b,256))
        expect = (a+b)%N
        require(good == int(0 < a < N and b < N and expect != 0), 'invalid-child boundary')
        if good:
            require(sum(v<<i for i,v in enumerate(word)) == expect, 'reduction boundary')
    require(not c.ops, 'constant tests did not fold')
    require(scalar_script(1).hex() == '0014751e76e8199196d454941c45d1b3a323f1433bd6', 'P2WPKH known key')


def main():
    require(sys.byteorder == 'little' and array('I').itemsize == 4, 'circuit format requires little-endian u32')
    boundary_tests()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    witness, payment = os.urandom(64), os.urandom(32)
    chain, scalar = oracle(witness)
    spk = scalar_script(int.from_bytes(scalar,'big'))
    rows = {}
    with tempfile.TemporaryDirectory(prefix='sr1-child-') as tmp:
        fn = kernel(tmp)
        for mode, value, script in [(MODES[0],chain,b''),(MODES[1],scalar,spk)]:
            c = Circuit().build(mode)
            context = statement(c,mode,value,script,payment)
            start = time.thread_time_ns()
            wire = prove(fn,c,witness,value+b'\x01',context)
            prove_ns = time.thread_time_ns()-start
            times = []
            for _ in range(3):
                start = time.thread_time_ns()
                ok = verify(fn,c,mode,value,script,payment,wire)
                times.append(time.thread_time_ns()-start)
                require(ok, 'honest verification')
            def accepts(v=value, s=script, p=payment, w=wire):
                return verify(fn,c,mode,v,s,p,w)
            changed = bytes([payment[0]^1])+payment[1:]
            damaged = wire[:36]+bytes([wire[36]^1])+wire[37:]
            controls = {'changed_payment': accepts(p=changed), 'changed_commitment': accepts(w=damaged),
                        'truncated': accepts(w=wire[:-1]), 'trailing_byte': accepts(w=wire+b'\0')}
            if mode == MODES[1]:
                other = (int.from_bytes(value,'big') % (N-1))+1
                other_script = scalar_script(other)
                controls['different_enrolled_script'] = accepts(s=other_script)
                controls['different_scalar_with_matching_script'] = accepts(v=other.to_bytes(32,'big'),s=other_script)
            else:
                controls['different_chain_code'] = accepts(v=bytes([value[0]^1])+value[1:])
            require(not any(controls.values()), 'negative control accepted')
            rows[mode] = {'and_gates': c.ands, 'all_gates': len(c.ops)//2, 'opened_and_bytes_per_round': c.stride,
                          'proof_bytes': len(wire), 'under_30000_bytes': len(wire)<30000,
                          'circuit_sha256': c.id.hex(), 'proof_sha256': digest(wire).hex(),
                          'prove_thread_ns': prove_ns, 'verify_thread_ns': times,
                          'median_verify_ms': statistics.median(times)/1e6, 'negative_controls_accepted': controls}
    result = {'status':'PASS','rounds':ROUNDS,'cpu':cpu,'platform':platform.platform(),
              'rustc':subprocess.check_output(['rustc','--version'],text=True).strip(),
              'source_sha256':digest(Path(__file__).read_bytes()).hex(),'rows':rows,
              'child_minus_control_proof_bytes':rows[MODES[1]]['proof_bytes']-rows[MODES[0]]['proof_bytes'],
              'scope':'Disposable 64-byte seed. One hardened child at m/0h, with child scalar public and master scalar private in the child proof. P2WPKH enrollment check and payment digest included in verification. Warm single-core thread time includes statement validation, wire decoding, commitments and Rust replay. Prover and verifier share native gate semantics. No funded UTXO, chain enforcement, multi-level wallet path or QROM reduction.'}
    dest = Path(__file__).resolve().parents[2]/'benchmarks'/'sr1_hardened_child_scalar_binding.json'
    with tempfile.NamedTemporaryFile('w',dir=dest.parent,delete=False) as out:
        json.dump(result,out,indent=2,allow_nan=False)
        out.write('\n')
        name = out.name
    os.replace(name,dest)
    print(json.dumps(result,allow_nan=False),flush=True)


if __name__ == '__main__':
    main()
