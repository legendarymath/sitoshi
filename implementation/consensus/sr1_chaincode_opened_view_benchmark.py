"""Benchmark two Boolean circuits for the BIP-32 master chain-code relation.

The witness is a fresh 64-byte seed. The public statement is the last 32 bytes
of HMAC-SHA512(b'Bitcoin seed', seed). Real wallet inputs are never read.
The Rust kernel evaluates XOR-shared gates. Python constructs the circuits,
commits views, encodes the proof and verifies two adjacent openings per round.
This research codec has no independent cryptographic audit or QROM reduction.
"""
import ctypes as ct
import hashlib
import hmac
import json
import math
import os
import platform
import statistics
import subprocess
import tempfile
import time
from array import array
from pathlib import Path

ROUNDS = 219
MASK = (1 << 64) - 1
DOMAIN = b'Sitoshi/chaincode-mith/experiment-1/'
ROOT = Path(__file__).resolve().parents[2]

# Bit indices inside a byte run from the least to the most significant bit.
# In checking mode local party 0 is checked against the supplied adjacent
# party 1. The verifier has neither the third tape nor the third input share.
RUST = r'''
use std::slice;

#[no_mangle]
pub unsafe extern "C" fn evaluate(
    gates: *const u32, count: usize, outputs: *const u32,
    inputs: *const u8, tapes: *const u8, neighbor: *const u8,
    logs: *mut u8, result: *mut u8, bytes: usize, checking: u8,
) {
    let gates = slice::from_raw_parts(gates, 3 * count);
    let outputs = slice::from_raw_parts(outputs, 256);
    let inputs = slice::from_raw_parts(inputs, 192);
    let tapes = slice::from_raw_parts(tapes, 3 * bytes);
    let neighbor = slice::from_raw_parts(neighbor, bytes);
    let logs = slice::from_raw_parts_mut(logs, 3 * bytes);
    let result = slice::from_raw_parts_mut(result, 96);
    let mut wires = Vec::with_capacity(count + 514);
    wires.push([0u8; 3]);
    wires.push([1u8; 3]);
    for bit in 0..512 {
        let mut value = [0; 3];
        for p in 0..3 { value[p] = (inputs[p*64 + bit/8] >> (bit%8)) & 1; }
        wires.push(value);
    }
    let mut nonlinear = 0usize;
    for gate in gates.chunks_exact(3) {
        let a = wires[gate[1] as usize];
        let b = wires[gate[2] as usize];
        let mut z = [0; 3];
        if gate[0] == 0 {
            for p in 0..3 { z[p] = a[p] ^ b[p]; }
        } else {
            let byte = nonlinear / 8;
            let shift = nonlinear % 8;
            let generated = if checking == 0 { 3 } else { 1 };
            for p in 0..generated {
                let q = (p + 1) % 3;
                let masks = (tapes[p*bytes+byte] ^ tapes[q*bytes+byte]) >> shift;
                z[p] = (a[p]&b[p]) ^ (a[p]&b[q]) ^ (a[q]&b[p]) ^ (masks&1);
            }
            if checking != 0 { z[1] = (neighbor[byte] >> shift) & 1; }
            for p in 0..3 { logs[p*bytes+byte] |= z[p] << shift; }
            nonlinear += 1;
        }
        wires.push(z);
    }
    for (bit, index) in outputs.iter().enumerate() {
        for p in 0..3 { result[p*32+bit/8] |= wires[*index as usize][p] << (bit%8); }
    }
}
'''


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


primes = [p for p in range(2, 410) if all(p % d for d in range(2, math.isqrt(p) + 1))][:80]
IV = [math.isqrt(p << 128) & MASK for p in primes[:8]]
K = [cube_root(p << 192) & MASK for p in primes]
assert len(K) == 80 and K[-1] == 0x6c44198c4a475817


def ror(x, n):
    return ((x >> n) | (x << (64 - n))) & MASK


def pad_state(pad):
    key = b'Bitcoin seed'.ljust(128, b'\0')
    block = bytes(b ^ pad for b in key)
    w = [int.from_bytes(block[i:i+8], 'big') for i in range(0, 128, 8)]
    for i in range(16, 80):
        x, y = w[i-15], w[i-2]
        w.append((w[i-16] + (ror(x,1)^ror(x,8)^(x>>7)) + w[i-7] + (ror(y,19)^ror(y,61)^(y>>6))) & MASK)
    a,b,c,d,e,f,g,h = IV
    for k, word in zip(K, w):
        t = (h + (ror(e,14)^ror(e,18)^ror(e,41)) + (g^(e&(f^g))) + k + word) & MASK
        u = (ror(a,28)^ror(a,34)^ror(a,39)) + (a^((a^b)&(a^c)))
        a,b,c,d,e,f,g,h = (t+u)&MASK,a,b,c,(d+t)&MASK,e,f,g
    return [(x+y)&MASK for x,y in zip(IV,(a,b,c,d,e,f,g,h))]


def constant(n):
    return [(n >> i) & 1 for i in range(64)]


def rotate(w, n):
    return w[n:] + w[:n]


class Circuit:
    def __init__(self, carry_save):
        self.gates = array('I')
        self.ands = 0
        self.carry_save = carry_save
        seed = [[2 + 8*(8*i + 7 - j//8) + j%8 for j in range(64)] for i in range(8)]
        inner = self.compress(seed, pad_state(0x36))
        outer = self.compress(inner, pad_state(0x5c), first_output=4)
        self.output = array('I', (word[8*byte+bit] for word in outer for byte in reversed(range(8)) for bit in range(8)))
        self.log_bytes = (self.ands + 7) // 8
        assert self.gates.itemsize == 4 and len(self.output) == 256
        self.gptr = (ct.c_uint32 * len(self.gates)).from_buffer(self.gates)
        self.optr = (ct.c_uint32 * 256).from_buffer(self.output)

    def gate(self, kind, a, b):
        index = 514 + len(self.gates)//3
        self.gates.extend((kind, a, b))
        self.ands += kind
        return index

    def xor(self, a, b):
        if a == b: return 0
        if a == 0: return b
        if b == 0: return a
        return self.gate(0, a, b)

    def both(self, a, b):
        if a == 0 or b == 0: return 0
        if a == 1 or a == b: return b
        if b == 1: return a
        return self.gate(1, a, b)

    def maj(self, a, b, c):
        return self.xor(a, self.both(self.xor(a,b), self.xor(a,c)))

    def xor3(self, a, b, c):
        return [self.xor(self.xor(x,y),z) for x,y,z in zip(a,b,c)]

    def add(self, a, b):
        out, carry = [], 0
        for i, (x,y) in enumerate(zip(a,b)):
            out.append(self.xor(self.xor(x,y),carry))
            if i != 63: carry = self.maj(x,y,carry)
        return out

    def total(self, *terms):
        words = list(terms)
        if self.carry_save:
            while len(words) >= 3:
                a,b,c = words[:3]
                carry = [0] + [self.maj(x,y,z) for x,y,z in zip(a[:63],b[:63],c[:63])]
                words = words[3:] + [self.xor3(a,b,c),carry]
        while len(words) > 1:
            paired = [self.add(words[i],words[i+1]) for i in range(0,len(words)-1,2)]
            words = paired + (words[-1:] if len(words)%2 else [])
        return words[0]

    def compress(self, message, state, first_output=0):
        w = message + [constant(1 << 63)] + [constant(0) for _ in range(6)] + [constant(1536)]
        for i in range(16,80):
            x,y = w[i-15],w[i-2]
            s0 = self.xor3(rotate(x,1),rotate(x,8),x[7:]+[0]*7)
            s1 = self.xor3(rotate(y,19),rotate(y,61),y[6:]+[0]*6)
            w.append(self.total(w[i-16],s0,w[i-7],s1))
        a,b,c,d,e,f,g,h = map(constant,state)
        for k,word in zip(K,w):
            ch = [self.xor(z,self.both(x,self.xor(y,z))) for x,y,z in zip(e,f,g)]
            maj = [self.maj(x,y,z) for x,y,z in zip(a,b,c)]
            t = self.total(h,self.xor3(rotate(e,14),rotate(e,18),rotate(e,41)),ch,constant(k),word)
            u = self.total(self.xor3(rotate(a,28),rotate(a,34),rotate(a,39)),maj)
            a,b,c,d,e,f,g,h = self.add(t,u),a,b,c,self.add(d,t),e,f,g
        return [self.add(x,constant(v)) for x,v in list(zip((a,b,c,d,e,f,g,h),state))[first_output:]]


def xor_bytes(*values):
    n = len(values[0])
    value = 0
    for part in values:
        assert len(part) == n
        value ^= int.from_bytes(part,'little')
    return value.to_bytes(n,'little')


def expand(label, seed, n):
    return hashlib.shake_256(DOMAIN + label + seed).digest(n)


def split3(raw, n):
    return [raw[i*n:(i+1)*n] for i in range(3)]


def run_kernel(kernel, circuit, shares, seeds, adjacent=None):
    size = circuit.log_bytes
    checking = adjacent is not None
    tapes = b''.join(expand(b'tape',s,size) for s in seeds)
    if checking:
        tapes += bytes(size)
        shares = shares + [bytes(64)]
    logs = ct.create_string_buffer(3*size)
    outputs = ct.create_string_buffer(96)
    kernel(circuit.gptr,len(circuit.gates)//3,circuit.optr,b''.join(shares),tapes,
           adjacent if checking else bytes(size),logs,outputs,size,int(checking))
    return split3(logs.raw,size),split3(outputs.raw,32)


def view(prefix, round_id, party, seed, share, log, output):
    digest = hashlib.sha256(b'view' + prefix + round_id.to_bytes(2,'big') + bytes([party]))
    for item in (seed,share,log,output): digest.update(item)
    return digest.digest()


def challenges(digest):
    size = 2*ROUNDS
    while True:
        raw = expand(b'challenge',digest,size)
        choices = [x%3 for x in raw if x < 252]
        if len(choices) >= ROUNDS: return choices[:ROUNDS]
        size *= 2


def header(circuit):
    return b'SCC1' + bytes([circuit.carry_save]) + ROUNDS.to_bytes(2,'big')


def statement(circuit, tag):
    return DOMAIN + header(circuit) + tag


def prove(kernel, circuit, witness, tag):
    prefix = statement(circuit,tag)
    transcript = hashlib.sha256(b'FS'+prefix)
    rounds = []
    for i in range(ROUNDS):
        seeds = [os.urandom(32) for _ in range(3)]
        shares = [expand(b'input',s,64) for s in seeds[:2]]
        shares.append(xor_bytes(witness,*shares))
        logs,outputs = run_kernel(kernel,circuit,shares,seeds)
        if xor_bytes(*outputs) != tag: raise ValueError('circuit disagrees with independent HMAC')
        commits = [view(prefix,i,p,seeds[p],shares[p],logs[p],outputs[p]) for p in range(3)]
        for p in range(3): transcript.update(commits[p]+outputs[p])
        rounds.append((seeds,shares[2],logs,commits))
    digest = transcript.digest()
    proof = bytearray(header(circuit)+digest)
    corrections = 0
    for p,(seeds,correction,logs,commits) in zip(challenges(digest),rounds):
        q,r = (p+1)%3,(p+2)%3
        proof.extend(commits[r]+seeds[p]+seeds[q])
        if r != 2:
            proof.extend(correction)
            corrections += 1
        proof.extend(logs[q])
    return bytes(proof),corrections


def verify(kernel, circuit, tag, proof):
    head = header(circuit)
    if len(tag) != 32 or not proof.startswith(head) or len(proof) < len(head)+32: return False
    digest = proof[len(head):len(head)+32]
    choices = challenges(digest)
    expected = len(head)+32 + ROUNDS*(96+circuit.log_bytes) + 64*sum(p != 0 for p in choices)
    if len(proof) != expected: return False
    cursor = len(head)+32
    def take(n):
        nonlocal cursor
        cursor += n
        return proof[cursor-n:cursor]
    prefix = statement(circuit,tag)
    transcript = hashlib.sha256(b'FS'+prefix)
    for i,p in enumerate(choices):
        q,r = (p+1)%3,(p+2)%3
        hidden = take(32)
        seeds = [take(32),take(32)]
        correction = take(64) if r != 2 else None
        shares = [correction if party == 2 else expand(b'input',s,64) for party,s in zip((p,q),seeds)]
        neighbor = take(circuit.log_bytes)
        if circuit.ands%8 and neighbor[-1] >> (circuit.ands%8): return False
        logs,outputs = run_kernel(kernel,circuit,shares,seeds,neighbor)
        messages = [None]*3
        for j,party in enumerate((p,q)):
            messages[party] = view(prefix,i,party,seeds[j],shares[j],logs[j],outputs[j])+outputs[j]
        messages[r] = hidden+xor_bytes(tag,*outputs[:2])
        transcript.update(b''.join(messages))
    return cursor == len(proof) and hmac.compare_digest(transcript.digest(),digest)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0,{cpu})
    compiler = subprocess.check_output(['rustc','--version'],text=True).strip()
    rows = []
    with tempfile.TemporaryDirectory(prefix='sr1-chaincode-') as tmp:
        src,lib = Path(tmp)/'gates.rs',Path(tmp)/'gates.so'
        src.write_text(RUST,encoding='utf-8')
        subprocess.run(['rustc','--edition=2021','-C','opt-level=3','--crate-type','cdylib',str(src),'-o',str(lib)],check=True)
        library = ct.CDLL(str(lib))
        kernel = library.evaluate
        ptr = ct.POINTER(ct.c_uint32)
        kernel.argtypes = [ptr,ct.c_size_t,ptr,ct.c_char_p,ct.c_char_p,ct.c_char_p,ct.c_void_p,ct.c_void_p,ct.c_size_t,ct.c_uint8]
        kernel.restype = None
        witness = os.urandom(64)
        tag = hmac.digest(b'Bitcoin seed',witness,'sha512')[32:]
        panels = []
        for flag,name in ((False,'balanced_pairwise'),(True,'carry_save')):
            circuit = Circuit(flag)
            for sample in (bytes(64),bytes([255])*64,bytes(range(64))):
                seeds = [os.urandom(32) for _ in range(3)]
                shares = [expand(b'input',s,64) for s in seeds[:2]]
                _,out = run_kernel(kernel,circuit,shares+[xor_bytes(sample,*shares)],seeds)
                assert xor_bytes(*out) == hmac.digest(b'Bitcoin seed',sample,'sha512')[32:]
            start = time.thread_time_ns()
            proof,corrections = prove(kernel,circuit,witness,tag)
            prove_ns = time.thread_time_ns()-start
            assert len(proof) == len(header(circuit))+32+ROUNDS*(96+circuit.log_bytes)+64*corrections
            assert not verify(kernel,circuit,xor_bytes(tag,b'\x01'+bytes(31)),proof)
            damaged = bytearray(proof)
            damaged[len(header(circuit))+32] ^= 1
            assert not verify(kernel,circuit,tag,bytes(damaged))
            damaged = bytearray(proof)
            damaged[-circuit.log_bytes] ^= 1
            assert not verify(kernel,circuit,tag,bytes(damaged))
            assert not verify(kernel,circuit,tag,proof[:-1]) and not verify(kernel,circuit,tag,proof+b'\0')
            row = dict(circuit=name,and_gates=circuit.ands,total_gates=len(circuit.gates)//3,
                       opened_view_bytes_per_round=circuit.log_bytes,correction_rounds=corrections,
                       correction_bytes=corrections*64,serialized_proof_bytes=len(proof),
                       under_30000_bytes=len(proof)<30000,prove_thread_ns=prove_ns,verify_thread_ns=[])
            panels.append((circuit,proof,row))
            rows.append(row)
        for order in ((0,1),(1,0),(0,1)):
            for index in order:
                circuit,proof,row = panels[index]
                start = time.thread_time_ns()
                accepted = verify(kernel,circuit,tag,proof)
                elapsed = time.thread_time_ns()-start
                if not accepted: raise ValueError('serialized proof failed verification')
                row['verify_thread_ns'].append(elapsed)
        for row in rows: row['median_verify_ms'] = statistics.median(row['verify_thread_ns'])/1e6
    result = dict(status='PASS',relation='right 256 bits of BIP32 master HMAC-SHA512 for a 64-byte seed',
                  rounds=ROUNDS,cpu=cpu,machine=platform.machine(),platform=platform.platform(),rustc=compiler,
                  python=platform.python_version(),kernel_sha256=hashlib.sha256(RUST.encode()).hexdigest(),rows=rows,
                  carry_save_minus_pairwise_proof_bytes=rows[1]['serialized_proof_bytes']-rows[0]['serialized_proof_bytes'],
                  carry_save_minus_pairwise_opened_gate_bytes=ROUNDS*(rows[1]['opened_view_bytes_per_round']-rows[0]['opened_view_bytes_per_round']),
                  scope='Disposable seed. Both variants use the same two-block secret-dependent computation and precomputed public HMAC pad states. Single-host warm verification includes decoding, SHAKE tapes, commitments and Rust gate replay. Circuit construction is outside timing. The relation omits wallet public-key and derivation-path binding. No QROM or full SR-1 security claim.')
    target = ROOT/'benchmarks/sr1_chaincode_opened_view_benchmark.json'
    with tempfile.NamedTemporaryFile('w',dir=target.parent,delete=False,encoding='utf-8') as out:
        json.dump(result,out,indent=2,allow_nan=False)
        out.write('\n')
        staged = out.name
    os.replace(staged,target)
    print(json.dumps(result,allow_nan=False))


if __name__ == '__main__':
    main()
