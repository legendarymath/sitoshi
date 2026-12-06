"""Measure circuit slicing in a three-party opened-view BIP-32 experiment.

Both circuits expose exactly the right half of the master HMAC. The control
keeps the gates needed for the full digest. The candidate keeps only gates
reachable from the chain code. Independent randomness is used for each proof.
This is an experimental transcript, with no full SR-1 or QROM security claim.
"""
import array
import ctypes as ct
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import platform
import secrets
import statistics
import struct
import subprocess
import sys
import tempfile
import time


ROUNDS = 219
INPUTS = 512
FIRST_GATE = INPUTS + 2
MAGIC = b'SR1SL\x01'
DOMAIN = b'Sitoshi/SR1/chaincode-slice/v1/'
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sr1_chaincode_dependency_slice.json'

# The same native gate semantics serve both circuits. With two parties, the
# second party's AND outputs come from the supplied view. The first party's
# outputs are recomputed from the opened inputs and both random tapes.
RUST = r'''
use std::slice;

#[inline(always)]
fn bit(s: &[u8], k: usize) -> u8 { (s[k >> 3] >> (k & 7)) & 1 }

fn evaluate<const N: usize>(ops: &[u32], ins: &[u8], tapes: &[u8], stride: usize,
                            log: &mut [u8], roots: &[u32], out: &mut [u8]) {
    let mut w = vec![[0u8; 3]; 514 + ops.len() / 3];
    w[1] = [1; 3]; // XOR-sharing one across three parties
    for i in 0..512 {
        for p in 0..N { w[2+i][p] = bit(&ins[p*64..], i); }
    }
    let mut k = 0;
    for (i, g) in ops.chunks_exact(3).enumerate() {
        let a = w[g[1] as usize];
        let b = w[g[2] as usize];
        let mut v = [0u8; 3];
        if g[0] == 0 {
            for p in 0..N { v[p] = a[p] ^ b[p]; }
        } else {
            for p in 0..N {
                let offset = p * stride;
                if N == 2 && p == 1 {
                    v[p] = bit(&log[offset..], k);
                } else {
                    let q = (p + 1) % N;
                    v[p] = (a[p] & b[p]) ^ (a[p] & b[q]) ^ (a[q] & b[p])
                        ^ bit(&tapes[offset..], k) ^ bit(&tapes[q*stride..], k);
                    log[offset+(k>>3)] |= v[p] << (k & 7);
                }
            }
            k += 1;
        }
        w[514+i] = v;
    }
    for (i, &id) in roots.iter().enumerate() {
        for p in 0..N { out[32*p+(i>>3)] |= w[id as usize][p] << (i & 7); }
    }
}

#[no_mangle]
pub unsafe extern "C" fn replay(op: *const u32, gates: usize, input: *const u8,
    tape: *const u8, stride: usize, parties: usize, log: *mut u8,
    roots: *const u32, output: *mut u8) {
    let ops = slice::from_raw_parts(op, 3*gates);
    let ins = slice::from_raw_parts(input, 64*parties);
    let tapes = slice::from_raw_parts(tape, stride*parties);
    let logs = slice::from_raw_parts_mut(log, stride*parties);
    let ids = slice::from_raw_parts(roots, 256);
    let out = slice::from_raw_parts_mut(output, 32*parties);
    if parties == 3 { evaluate::<3>(ops, ins, tapes, stride, logs, ids, out); }
    else { evaluate::<2>(ops, ins, tapes, stride, logs, ids, out); }
}
'''


def xor_bytes(*values):
    result = int.from_bytes(values[0], 'little')
    for value in values[1:]:
        result ^= int.from_bytes(value, 'little')
    return result.to_bytes(len(values[0]), 'little')


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length()+2)//3)
    while hi - lo > 1:
        m = (lo+hi)//2
        if m**3 <= n:
            lo = m
        else:
            hi = m
    return lo


def word(n):
    return [(n >> i) & 1 for i in range(64)]


def words(data):
    return [word(int.from_bytes(data[i:i+8], 'big')) for i in range(0, len(data), 8)]


class Circuit:
    def __init__(self):
        self.gates = []

    def gate(self, kind, a, b):
        if kind == 0:
            if a == b:
                return 0
            if a == 0 or b == 0:
                return a or b
        else:
            if a == 0 or b == 0:
                return 0
            if a == 1 or a == b:
                return b
            if b == 1:
                return a
        index = FIRST_GATE + len(self.gates)
        self.gates.append((kind, a, b))
        return index

    def xor(self, a, b):
        return [self.gate(0, x, y) for x, y in zip(a, b)]

    def both(self, a, b):
        return [self.gate(1, x, y) for x, y in zip(a, b)]

    def add(self, a, b):
        out, carry = [], 0
        for i, (x, y) in enumerate(zip(a, b)):
            xy = self.gate(0, x, y)
            out.append(self.gate(0, xy, carry))
            if i < 63:
                carry = self.gate(0, x, self.gate(1, xy, self.gate(0, x, carry)))
        return out

    def total(self, *terms):
        layer = list(terms)
        while len(layer) > 1:
            pairs = [self.add(layer[i], layer[i+1]) for i in range(0, len(layer)-1, 2)]
            layer = pairs + (layer[-1:] if len(layer) % 2 else [])
        return layer[0]

    def sigma(self, a, r, s, t, shift=False):
        def rotate(n):
            return a[n:] + a[:n]
        third = a[t:] + [0]*t if shift else rotate(t)
        return self.xor(self.xor(rotate(r), rotate(s)), third)

    def compress(self, initial, block, constants):
        sched = list(block)
        for i in range(16, 80):
            sched.append(self.total(sched[i-16], self.sigma(sched[i-15], 1, 8, 7, True),
                                    sched[i-7], self.sigma(sched[i-2], 19, 61, 6, True)))
        a, b, c, d, e, f, g, h = initial
        for k, w in zip(constants, sched):
            choose = self.xor(g, self.both(e, self.xor(f, g)))
            majority = self.xor(a, self.both(self.xor(a, b), self.xor(a, c)))
            t1 = self.total(h, self.sigma(e, 14, 18, 41), choose, k, w)
            t2 = self.add(self.sigma(a, 28, 34, 39), majority)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(initial, (a,b,c,d,e,f,g,h))]

    def build(self):
        primes = [p for p in range(2, 410) if all(p % d for d in range(2, math.isqrt(p)+1))][:80]
        assert len(primes) == 80
        initial = [word(math.isqrt(p << 128)) for p in primes[:8]]
        constants = [word(cube_root(p << 192)) for p in primes]
        key = b'Bitcoin seed'.ljust(128, b'\0')
        def pad_state(pad):
            return self.compress(initial, words(bytes(x ^ pad for x in key)), constants)
        ipad, opad = pad_state(0x36), pad_state(0x5c)
        assert not self.gates
        data = [[2 + 64*j + 8*(7-i//8) + i%8 for i in range(64)] for j in range(8)]
        tail = words(b'\x80' + bytes(47) + (192*8).to_bytes(16, 'big'))
        inner = self.compress(ipad, data + tail, constants)
        digest = self.compress(opad, inner + tail, constants)
        return [w[8*(7-byte)+bit] for w in digest for byte in range(8) for bit in range(8)]

    def slice(self, keep, public):
        marked = bytearray(FIRST_GATE + len(self.gates))
        for root in keep:
            marked[root] = 1
        for i in range(len(self.gates)-1, -1, -1):
            if marked[FIRST_GATE+i]:
                _, a, b = self.gates[i]
                marked[a] = marked[b] = 1
        ids = array.array('I', range(FIRST_GATE))
        ops = array.array('I')
        count = 0
        for i, (kind, a, b) in enumerate(self.gates):
            if marked[FIRST_GATE+i]:
                ids.append(FIRST_GATE + len(ops)//3)
                ops.extend((kind, ids[a], ids[b]))
                count += kind
            else:
                ids.append(0)
        return Plan(ops, array.array('I', (ids[x] for x in public)), count)


class Plan:
    def __init__(self, ops, roots, ands):
        assert sys.byteorder == 'little' and ops.itemsize == 4 and len(roots) == 256
        self.ops = (ct.c_uint32 * len(ops)).from_buffer(ops)
        self.roots = (ct.c_uint32 * 256).from_buffer(roots)
        self.gates, self.ands = len(ops)//3, ands
        self.stride = (ands+7)//8
        self.tag = hashlib.sha256(DOMAIN + b'plan' + ops.tobytes() + roots.tobytes()).digest()


def run_native(fn, plan, inputs, seeds, supplied=None):
    parties = len(inputs)
    assert parties == len(seeds) and parties in (2, 3)
    assert all(len(x) == 64 for x in inputs) and all(len(x) == 32 for x in seeds)
    size = plan.stride
    tape = b''.join(hashlib.shake_256(DOMAIN + b'tape' + plan.tag + s).digest(size) for s in seeds)
    log = ct.create_string_buffer(parties*size)
    if supplied is not None:
        assert parties == 2 and len(supplied) == size
        ct.memmove(ct.addressof(log)+size, supplied, size)
    output = ct.create_string_buffer(parties*32)
    fn(plan.ops, plan.gates, b''.join(inputs), tape, size, parties, log, plan.roots, output)
    packed, shares = log.raw, output.raw
    return ([packed[p*size:(p+1)*size] for p in range(parties)],
            [shares[p*32:(p+1)*32] for p in range(parties)])


def commit(plan, r, p, seed, inp, view):
    return hashlib.sha256(DOMAIN + b'view' + plan.tag + struct.pack('<HB', r, p)
                          + seed + inp + view).digest()


def challenge(plan, chain, records):
    state = hashlib.shake_256(DOMAIN + b'challenge' + plan.tag + chain + struct.pack('<H', ROUNDS))
    for commits, outputs in records:
        state.update(b''.join(commits + outputs))
    length = ROUNDS + 32
    while True:
        trits = [v % 3 for v in state.digest(length) if v != 255]
        if len(trits) >= ROUNDS:
            return trits[:ROUNDS]
        length *= 2


def prove(fn, plan, witness, chain):
    records, private = [], []
    for r in range(ROUNDS):
        inputs = [secrets.token_bytes(64), secrets.token_bytes(64)]
        inputs.append(xor_bytes(witness, *inputs))
        seeds = [secrets.token_bytes(32) for _ in range(3)]
        views, outputs = run_native(fn, plan, inputs, seeds)
        if xor_bytes(*outputs) != chain:
            raise ValueError('native circuit disagrees with independent HMAC')
        commits = [commit(plan, r, p, seeds[p], inputs[p], views[p]) for p in range(3)]
        records.append((commits, outputs))
        private.append((inputs, seeds, views))
    trits = challenge(plan, chain, records)
    wire = bytearray(MAGIC + plan.tag + bytes(trits))
    for r, p in enumerate(trits):
        q, hidden = (p+1)%3, (p+2)%3
        inputs, seeds, views = private[r]
        wire.extend(seeds[p] + seeds[q] + inputs[p] + inputs[q] + records[r][0][hidden] + views[q])
    return bytes(wire)


def verify(fn, plan, chain, wire):
    head = MAGIC + plan.tag
    start = len(head) + ROUNDS
    stride = 224 + plan.stride
    if len(chain) != 32 or len(wire) != start + ROUNDS*stride or not wire.startswith(head):
        return False
    trits = list(wire[len(head):start])
    if any(p > 2 for p in trits):
        return False
    records = []
    for r, p in enumerate(trits):
        i = start + r*stride
        row = wire[i:i+stride]
        seeds, inputs = [row[:32], row[32:64]], [row[64:128], row[128:192]]
        other, view = row[192:224], row[224:]
        if plan.ands % 8 and view[-1] >> (plan.ands % 8):
            return False
        views, opened = run_native(fn, plan, inputs, seeds, view)
        q, hidden = (p+1)%3, (p+2)%3
        commits, outs = [b'']*3, [b'']*3
        commits[p] = commit(plan, r, p, seeds[0], inputs[0], views[0])
        commits[q] = commit(plan, r, q, seeds[1], inputs[1], views[1])
        commits[hidden] = other
        outs[p], outs[q], outs[hidden] = opened[0], opened[1], xor_bytes(chain, *opened)
        records.append((commits, outs))
    return challenge(plan, chain, records) == trits


def main():
    if not __debug__:
        raise RuntimeError('run verification without -O')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    builder = Circuit()
    digest = builder.build()
    public = digest[256:]
    plans = {'full_digest': builder.slice(digest, public), 'chain_code': builder.slice(public, public)}
    del builder
    assert plans['chain_code'].ands < plans['full_digest'].ands
    seed = secrets.token_bytes(64)
    chain = hmac.digest(b'Bitcoin seed', seed, 'sha512')[32:]
    rows, proofs = {}, {}
    rustc = subprocess.check_output(['rustc', '--version'], text=True).strip()
    with tempfile.TemporaryDirectory(prefix='sr1-dependency-') as tmp:
        source, lib = Path(tmp)/'replay.rs', Path(tmp)/'replay.so'
        source.write_text(RUST, encoding='utf-8')
        subprocess.run(['rustc', '--edition=2021', '-O', '--crate-type=cdylib', str(source), '-o', str(lib)], check=True)
        fn = ct.CDLL(str(lib)).replay
        fn.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_char_p, ct.c_char_p, ct.c_size_t,
                       ct.c_size_t, ct.c_void_p, ct.c_void_p, ct.c_void_p]
        fn.restype = None
        for name, plan in plans.items():
            for sample in (bytes(64), bytes(range(64))):
                x, y = secrets.token_bytes(64), secrets.token_bytes(64)
                _, parts = run_native(fn, plan, [x, y, xor_bytes(x,y,sample)], [secrets.token_bytes(32) for _ in range(3)])
                assert xor_bytes(*parts) == hmac.digest(b'Bitcoin seed', sample, 'sha512')[32:]
            t = time.thread_time_ns()
            proof = prove(fn, plan, seed, chain)
            elapsed = time.thread_time_ns()-t
            assert len(proof) == len(MAGIC)+32+ROUNDS*(225+plan.stride)
            assert verify(fn, plan, chain, proof)
            proofs[name] = proof
            rows[name] = dict(gates=plan.gates, and_gates=plan.ands, opened_and_bytes_per_round=plan.stride,
                              proof_bytes=len(proof), proof_sha256=hashlib.sha256(proof).hexdigest(),
                              circuit_sha256=plan.tag.hex(), prove_thread_ns=elapsed, verify_thread_ns=[])
        order = list(plans)
        for trial in range(4):
            for name in (order if trial%2 == 0 else order[::-1]):
                t = time.thread_time_ns()
                ok = verify(fn, plans[name], chain, proofs[name])
                elapsed = time.thread_time_ns()-t
                assert ok
                rows[name]['verify_thread_ns'].append(elapsed)
        for name, plan in plans.items():
            proof = proofs[name]
            changed = bytearray(proof)
            changed[len(MAGIC)+32+ROUNDS+224] ^= 1
            wrong_chain = bytes([chain[0]^1]) + chain[1:]
            assert not verify(fn, plan, wrong_chain, proof)
            assert not verify(fn, plan, chain, bytes(changed))
            assert not verify(fn, plan, chain, proof[:-1])
            assert not verify(fn, plan, chain, proof + b'\0')
            rows[name]['median_verify_ms'] = statistics.median(rows[name]['verify_thread_ns'])/1e6
    full, sliced = rows['full_digest'], rows['chain_code']
    saved = full['proof_bytes'] - sliced['proof_bytes']
    assert saved == ROUNDS*(full['opened_and_bytes_per_round'] - sliced['opened_and_bytes_per_round']) and saved > 0
    result = dict(status='PASS', rounds=ROUNDS, cpu=cpu, platform=platform.platform(), rustc=rustc,
                  python=platform.python_version(), source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  chain_code_hex=chain.hex(), rows=rows, serialized_bytes_saved=saved,
                  and_gates_removed=full['and_gates']-sliced['and_gates'], under_30000_bytes=sliced['proof_bytes']<30000,
                  scope='Isolated dependency-slicing comparison. Both circuits use this experiment\'s encoder and public right-half statement. Turn 1650 used different opening framing. Native gate execution is shared by prover and verifier. Timings include proof decoding, tape expansion and commitment checks on one host. Wallet key binding, derivation paths and a security reduction remain open.')
    path = None
    try:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as f:
            path = Path(f.name)
            json.dump(result, f, indent=2)
            f.write('\n')
        os.replace(path, DATASET)
    finally:
        if path is not None:
            path.unlink(missing_ok=True)
    print(json.dumps(result))


if __name__ == '__main__':
    main()
