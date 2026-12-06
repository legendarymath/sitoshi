"""Measure binary FRI opening bytes on public synthetic BIP-32 master-HMAC traces.

Run from any directory on Linux with rustc, libcrypto, and Python 3.10+.
The CLI accepts no seed or wallet input. No production security level is asserted.
The verifier receives a public statement and proof. The fixture builder separately
checks both SHA-512 compressions against HMAC in the Python standard library.
"""
import hashlib
import hmac
import json
import os
import platform
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path

P = 2**64 - 2**32 + 1
MASK = 2**64 - 1
DOMAIN = b'Sitoshi/SR1/trace-FRI/v1/256x18/B8/Q32/F2/T8'
SIZES = (2048, 1024, 512, 256, 128)
WIDTH = 18


def sha(data):
    return hashlib.sha256(data).digest()


def integer_root(value, degree):
    lo, hi = 0, 1 << ((value.bit_length() + degree - 1) // degree)
    while lo + 1 < hi:
        mid = (hi + lo) // 2
        if mid**degree <= value:
            lo = mid
        else:
            hi = mid
    return lo


def sha_constants():
    primes = []
    candidate = 2
    while len(primes) < 80:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    iv = [integer_root(p << 128, 2) & MASK for p in primes[:8]]
    k = [integer_root(p << 192, 3) & MASK for p in primes]
    return iv, k


IV, K = sha_constants()


def rot(x, n):
    return ((x >> n) | (x << (64 - n))) & MASK


def compress(initial, block):
    w = list(struct.unpack('>16Q', block))
    for i in range(16, 80):
        x, y = w[i - 15], w[i - 2]
        w.append((w[i - 16] + (rot(x, 1) ^ rot(x, 8) ^ (x >> 7)) + w[i - 7] + (rot(y, 19) ^ rot(y, 61) ^ (y >> 6))) & MASK)
    a, b, c, d, e, f, g, h = initial
    rows = []
    for k, word in zip(K, w):
        rows.append(tuple(v for x in (a, b, c, d, e, f, g, h, word) for v in (x & 0xffffffff, x >> 32)))
        t = (h + (rot(e, 14) ^ rot(e, 18) ^ rot(e, 41)) + ((e & f) ^ (~e & g)) + k + word) & MASK
        u = (rot(a, 28) ^ rot(a, 34) ^ rot(a, 39)) + ((a & b) ^ (a & c) ^ (b & c))
        a, b, c, d, e, f, g, h = (t + u) & MASK, a, b, c, (d + t) & MASK, e, f, g
    end = [(x + y) & MASK for x, y in zip(initial, (a, b, c, d, e, f, g, h))]
    return struct.pack('>8Q', *end), rows


def fixture(index):
    seed = hashlib.sha512(b'PUBLIC SR1 FRI FIXTURE' + bytes([index])).digest()
    key = b'Bitcoin seed'.ljust(128, b'\0')
    states = [struct.unpack('>8Q', compress(IV, bytes(x ^ pad for x in key))[0]) for pad in (0x36, 0x5c)]
    suffix = b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big')
    inner, first = compress(states[0], seed + suffix)
    outer, second = compress(states[1], inner + suffix)
    assert outer == hmac.digest(b'Bitcoin seed', seed, 'sha512')
    scalar = outer[:32]
    assert 0 < int.from_bytes(scalar, 'big') < 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
    rows = first + second + [(0,) * WIDTH] * 96
    return scalar, b''.join(struct.pack('<18Q', *row) for row in rows)


RUST = r'''
use std::{collections::BTreeSet,env,fs};
#[link(name="crypto")]
extern "C" { fn SHA256(input:*const u8, len:usize, out:*mut u8)->*mut u8; }
type Hash=[u8;32];
const P:u64=0xffff_ffff_0000_0001;
const DOMAIN:&[u8]=b"Sitoshi/SR1/trace-FRI/v1/256x18/B8/Q32/F2/T8";
fn hash(parts:&[&[u8]])->Hash {
    let input=parts.concat(); let mut out=[0;32];
    unsafe { SHA256(input.as_ptr(),input.len(),out.as_mut_ptr()); } out
}
fn add(a:u64,b:u64)->u64 { ((a as u128+b as u128)%P as u128) as u64 }
fn sub(a:u64,b:u64)->u64 { if a>=b {a-b} else {P-(b-a)} }
fn mul(a:u64,b:u64)->u64 { (a as u128*b as u128%P as u128) as u64 }
fn pow(mut a:u64,mut n:u64)->u64 {
    let mut r=1; while n>0 {if n&1==1 {r=mul(r,a);} a=mul(a,a); n>>=1;} r
}
fn root(n:usize)->u64 {pow(7,(P-1)/n as u64)}
fn fft(v:&mut [u64],inverse:bool) {
    let n=v.len(); let mut j=0;
    for i in 1..n {let mut bit=n>>1; while j&bit!=0 {j^=bit;bit>>=1;} j^=bit; if i<j {v.swap(i,j);}}
    let mut size=2; while size<=n {
        let mut w=root(size); if inverse {w=pow(w,P-2);}
        for block in v.chunks_exact_mut(size) {
            let mut x=1; for i in 0..size/2 {let a=block[i];let b=mul(x,block[i+size/2]);
                block[i]=add(a,b);block[i+size/2]=sub(a,b);x=mul(x,w);}
        } size*=2;
    }
    if inverse {let scale=pow(n as u64,P-2);for a in v {*a=mul(*a,scale);}}
}
fn integer(bytes:&[u8])->u64 {u64::from_le_bytes(bytes[..8].try_into().unwrap())}
fn challenge(state:&Hash,tag:u8,index:u32)->u64 {
    for counter in 0u32.. {let h=hash(&[state,&[tag],&index.to_le_bytes(),&counter.to_le_bytes()]);
        let x=integer(&h);if x<P {return x;}}
    unreachable!()
}
fn encode(v:&[u64])->Vec<u8> {v.iter().flat_map(|x|x.to_le_bytes()).collect()}
struct Oracle {payload:Vec<Vec<u8>>,tree:Vec<Vec<Hash>>}
impl Oracle {
    fn new(payload:Vec<Vec<u8>>)->Self {
        let leaves=payload.iter().map(|p|hash(&[b"L",p])).collect::<Vec<_>>();let mut tree=vec![leaves];
        while tree.last().unwrap().len()>1 {let next=tree.last().unwrap().chunks_exact(2)
            .map(|p|hash(&[b"N",&p[0],&p[1]])).collect();tree.push(next);}
        Self{payload,tree}
    }
    fn root(&self)->Hash {self.tree.last().unwrap()[0]}
    fn write(&self,out:&mut Vec<u8>,indices:&BTreeSet<usize>,shared:bool) {
        for &i in indices {out.extend(&self.payload[i]);}
        if shared {
            let mut active=indices.clone();
            for level in &self.tree[..self.tree.len()-1] {
                for &i in &active {if !active.contains(&(i^1)) {out.extend(level[i^1]);}}
                active=active.iter().map(|i|i/2).collect();
            }
        } else {
            for &i in indices {let mut pos=i;for level in &self.tree[..self.tree.len()-1] {out.extend(level[pos^1]);pos/=2;}}
        }
    }
}
fn main() {
    let args:Vec<_>=env::args().collect();let input=fs::read(&args[1]).unwrap();assert_eq!(input.len(),32+256*18*8);
    assert_eq!(pow(root(2048),1024),P-1); let mut rows=vec![vec![0u64;18];2048];
    for col in 0..18 {
        let mut v:Vec<_>=(0..256).map(|i|integer(&input[32+8*(18*i+col)..])).collect(); fft(&mut v,true);
        let mut shift=1;for x in &mut v {*x=mul(*x,shift);shift=mul(shift,7);}v.resize(2048,0);fft(&mut v,false);
        for (row,x) in rows.iter_mut().zip(v) {row[col]=x;}
    }
    let first=Oracle::new((0..1024).map(|i|[encode(&rows[i]),encode(&rows[i+1024])].concat()).collect());
    let mut state=hash(&[DOMAIN,&input[..32],&first.root()]);
    let coeff:Vec<_>=(0..18).map(|c|challenge(&state,b'M',c)).collect();
    let mut values:Vec<_>=rows.iter().map(|r|r.iter().zip(&coeff).fold(0,|s,(&x,&a)|add(s,mul(a,x)))).collect();
    let mut oracles=vec![first];let inv2=P/2+1;
    for stage in 0..5 {
        if stage>0 {let half=values.len()/2;let oracle=Oracle::new((0..half).map(|i|encode(&[values[i],values[i+half]])).collect());
            state=hash(&[&state,b'R'.as_slice(),&oracle.root()]);oracles.push(oracle);}
        let beta=challenge(&state,b'F',stage);let half=values.len()/2;let step=pow(root(values.len()),P-2);let mut ix=1;
        let mut folded=Vec::with_capacity(half);for i in 0..half {let a=values[i];let b=values[i+half];
            folded.push(mul(inv2,add(add(a,b),mul(mul(beta,ix),sub(a,b)))));ix=mul(ix,step);}values=folded;
    }
    fft(&mut values,true);assert!(values[8..].iter().all(|&x|x==0));let tail=encode(&values[..8]);
    state=hash(&[&state,b"T",&tail]);let mut queries=BTreeSet::new();
    for counter in 0u32.. {let h=hash(&[&state,b"Q",&counter.to_le_bytes()]);queries.insert((integer(&h)%1024) as usize);if queries.len()==32 {break;}}
    for (file,shared) in [(&args[2],false),(&args[3],true)] {
        let mut out=vec![if shared {1} else {0}];for oracle in &oracles {out.extend(oracle.root());}out.extend(&tail);
        for oracle in &oracles {let indices=queries.iter().map(|q|q%oracle.payload.len()).collect();oracle.write(&mut out,&indices,shared);}
        fs::write(file,out).unwrap();
    }
}
'''.replace("b'R'.as_slice()", 'b"R"')


class InvalidProof(ValueError):
    pass


def require(condition):
    if not condition:
        raise InvalidProof('invalid trace opening proof')


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        require(n <= len(self.data) - self.pos)
        part = self.data[self.pos:self.pos + n]
        self.pos += n
        return part


def fields(raw):
    result = [word for (word,) in struct.iter_unpack('<Q', raw)]
    require(all(x < P for x in result))
    return result


def challenge(state, tag, index):
    counter = 0
    while True:
        x = int.from_bytes(sha(state + tag + struct.pack('<II', index, counter))[:8], 'little')
        if x < P:
            return x
        counter += 1


def parent(left, right):
    return sha(b'N' + left + right)


def authenticate(reader, active, capacity, shared, root):
    if shared:
        while capacity > 1:
            complete = active.copy()
            for i in sorted(active):
                if i ^ 1 not in active:
                    complete[i ^ 1] = reader.take(32)
            active = {j: parent(complete[2*j], complete[2*j+1]) for j in {i // 2 for i in active}}
            capacity //= 2
        require(active[0] == root)
    else:
        for i, node in sorted(active.items()):
            for _ in range(capacity.bit_length() - 1):
                sibling = reader.take(32)
                node = parent(sibling, node) if i & 1 else parent(node, sibling)
                i //= 2
            require(node == root)


def verify(statement, wire, expected_mode):
    reader = Reader(wire)
    require(reader.take(1) == bytes([expected_mode]))
    roots = [reader.take(32) for _ in SIZES]
    tail_raw = reader.take(64)
    tail = fields(tail_raw)
    state = sha(DOMAIN + statement + roots[0])
    mix = [challenge(state, b'M', c) for c in range(WIDTH)]
    betas = []
    for stage, root in enumerate(roots):
        if stage:
            state = sha(state + b'R' + root)
        betas.append(challenge(state, b'F', stage))
    state = sha(state + b'T' + tail_raw)
    queries = set()
    counter = 0
    while len(queries) < 32:
        queries.add(int.from_bytes(sha(state + b'Q' + struct.pack('<I', counter))[:8], 'little') % 1024)
        counter += 1
    previous = {}
    layer_bytes = []
    for stage, size in enumerate(SIZES):
        start = reader.pos
        half = size // 2
        width = WIDTH if stage == 0 else 1
        raw = {i: reader.take(16 * width) for i in sorted({q % half for q in queries})}
        nodes = {i: sha(b'L' + row) for i, row in raw.items()}
        authenticate(reader, nodes, half, expected_mode, roots[stage])
        pairs = {}
        for i, row in raw.items():
            v = fields(row)
            if stage == 0:
                pairs[i] = tuple(sum(a*b for a, b in zip(mix, part)) % P for part in (v[:width], v[width:]))
            else:
                pairs[i] = tuple(v)
        for old_point, value in previous.items():
            require(value == pairs[old_point % half][old_point // half])
        omega = pow(7, (P-1)//size, P)
        previous = {i: ((a+b) + betas[stage] * pow(omega, -i, P) * (a-b)) * ((P+1)//2) % P for i, (a, b) in pairs.items()}
        layer_bytes.append({'opening_B': reader.pos-start, 'leaf_payload_B': sum(map(len, raw.values())), 'unique_pairs': len(raw)})
    omega = pow(7, (P-1)//64, P)
    for i, value in previous.items():
        x = pow(omega, i, P)
        evaluation = 0
        for coefficient in reversed(tail):
            evaluation = (evaluation*x + coefficient) % P
        require(evaluation == value)
    require(reader.pos == len(wire))
    return layer_bytes


def rejected(statement, wire, mode):
    try:
        verify(statement, wire, mode)
    except InvalidProof:
        return True
    return False


def flip(data, index):
    edit = bytearray(data)
    edit[index] ^= 1
    return bytes(edit)


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        src, exe, inp, plain, shared = [folder / name for name in ('prover.rs', 'prover', 'public_fixture', 'plain.fri', 'shared.fri')]
        src.write_text(RUST)
        subprocess.run(['rustc', '--edition=2021', '-C', 'opt-level=3', str(src), '-o', str(exe)], check=True)
        for fixture_id in range(2):
            statement, trace = fixture(fixture_id)
            inp.write_bytes(statement + trace)
            subprocess.run([str(exe), str(inp), str(plain), str(shared)], check=True)
            wires = [plain.read_bytes(), shared.read_bytes()]
            assert wires[0][1:225] == wires[1][1:225]
            panels = []
            for mode, wire in enumerate(wires):
                layers = verify(statement, wire, mode)
                assert 225 + sum(x['opening_B'] for x in layers) == len(wire)
                for invalid in (wire[:-1], wire+b'\0', flip(wire, 1), flip(wire, 161), flip(wire, 225), flip(wire, -1)):
                    assert rejected(statement, invalid, mode)
                assert rejected(flip(statement, 0), wire, mode)
                panels.append({'bytes': len(wire), 'sha256': sha(wire).hex(), 'layers': layers, 'verify_cpu_ns': []})
            assert [x['leaf_payload_B'] for x in panels[0]['layers']] == [x['leaf_payload_B'] for x in panels[1]['layers']]
            assert len(wires[1]) < len(wires[0])
            for repeat in range(7):
                for mode in ((0, 1) if (fixture_id + repeat) % 2 == 0 else (1, 0)):
                    before = time.process_time_ns()
                    verify(statement, wires[mode], mode)
                    panels[mode]['verify_cpu_ns'].append(time.process_time_ns()-before)
            for panel in panels:
                panel['median_verify_cpu_ns'] = statistics.median(panel['verify_cpu_ns'])
            results.append({'fixture': fixture_id, 'separate_paths': panels[0], 'shared_paths': panels[1], 'authentication_B_saved': len(wires[0])-len(wires[1])})
    print(json.dumps({'status': 'PASS', 'rustc': subprocess.check_output(['rustc', '--version'], text=True).strip(), 'python': platform.python_version(), 'cpu': cpu, 'results': results, 'scope': 'Native Rust prover and independent one-core Python verifier. Wire totals include mode, five roots, final polynomial, all queried payloads and all authentication nodes. The scalar is an external transcript input. This measures FRI proximity of a random projection of the committed trace columns. SHA-512 transition and boundary constraints, knowledge soundness, zero knowledge, Bitcoin framing and production security parameters are outside this measurement.'}))


if __name__ == '__main__':
    main()
