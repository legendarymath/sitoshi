"""Measure public-constant folding and output slicing in a BIP-32 HMAC proof.

The public circuit is generated locally from BIP-32 and SHA-512 constants. The
verifier receives that fixed circuit, the public chain code and the proof. Use
only synthetic witnesses. This experiment measures a three-party MPC-in-the-head
protocol. Its repetition count is an experimental parameter, not a QROM claim.
"""
import array
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import platform
import resource
import statistics
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'sr1_chaincode_pruned_mith.json'
REPS = 219
PRIOR_BYTES = 3307784
MASK = (1 << 64) - 1
AND = 1 << 31


def cube_root(n):
    x = 1 << ((n.bit_length() + 2) // 3)
    while True:
        y = (2 * x + n // (x * x)) // 3
        if y >= x:
            assert x ** 3 <= n < (x + 1) ** 3
            return x
        x = y


primes = []
n = 2
while len(primes) < 80:
    if all(n % p for p in primes if p * p <= n):
        primes.append(n)
    n += 1
IV = [math.isqrt(p << 128) & MASK for p in primes[:8]]
K = [cube_root(p << 192) & MASK for p in primes]
assert IV[0] == 0x6a09e667f3bcc908 and K[-1] == 0x6c44198c4a475817


def rotate(x, k):
    return ((x >> k) | (x << (64 - k))) & MASK


def midstate(pad):
    key = b'Bitcoin seed'.ljust(128, b'\0')
    w = list(struct.unpack('>16Q', bytes(x ^ pad for x in key)))
    for i in range(16, 80):
        x, y = w[i - 15], w[i - 2]
        w.append((w[i - 16] + (rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)) + w[i - 7] + (rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6))) & MASK)
    a, b, c, d, e, f, g, h = IV
    for k, v in zip(K, w):
        t = (h + (rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)) + (g ^ (e & (f ^ g))) + k + v) & MASK
        u = ((rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)) + ((a & b) ^ (a & c) ^ (b & c))) & MASK
        a, b, c, d, e, f, g, h = (t + u) & MASK, a, b, c, (d + t) & MASK, e, f, g
    return [(v + x) & MASK for v, x in zip(IV, (a, b, c, d, e, f, g, h))]


def word(v):
    return [(v >> i) & 1 for i in range(64)]


class Circuit:
    # Literal 2*i addresses wire i. Its low bit complements the value.
    # Wire zero is false. Wires 1..512 are private seed bits in byte order.
    def __init__(self, prune):
        self.prune = prune
        self.ops = array.array('I')

    def gate(self, a, b):
        literal = 2 * (513 + len(self.ops) // 2)
        self.ops.extend((a, b))
        return literal

    def xor(self, a, b):
        if a < 2:
            return b ^ a
        if b < 2:
            return a ^ b
        if a >> 1 == b >> 1:
            return (a ^ b) & 1
        return self.gate(a, b)

    def both(self, a, b):
        if self.prune:
            if a < 2:
                return b if a else 0
            if b < 2:
                return a if b else 0
            if a >> 1 == b >> 1:
                return a if a == b else 0
        return self.gate(a, b | AND)

    def add(self, x, y):
        out = []
        carry = 0
        for i, (a, b) in enumerate(zip(x, y)):
            p = self.xor(a, b)
            out.append(self.xor(p, carry))
            if i < 63:
                carry = self.xor(a, self.both(p, self.xor(a, carry)))
        return out

    def sigma(self, x, a, b, c, shift=False):
        return [self.xor(self.xor(x[(i+a) % 64], x[(i+b) % 64]), 0 if shift and i+c >= 64 else x[(i+c) % 64]) for i in range(64)]

    def compress(self, iv, payload):
        w = list(payload) + [word(1 << 63)] + [word(0) for _ in range(6)] + [word(1536)]
        for i in range(16, 80):
            s0 = self.sigma(w[i-15], 1, 8, 7, True)
            s1 = self.sigma(w[i-2], 19, 61, 6, True)
            w.append(self.add(self.add(w[i-16], s0), self.add(w[i-7], s1)))
        a, b, c, d, e, f, g, h = map(word, iv)
        for k, v in zip(K, w):
            ch = [self.xor(z, self.both(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
            maj = [self.xor(x, self.both(self.xor(x, y), self.xor(x, z))) for x, y, z in zip(a, b, c)]
            t = self.add(self.add(h, self.sigma(e, 14, 18, 41)), self.add(ch, self.add(word(k), v)))
            u = self.add(self.sigma(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = self.add(t, u), a, b, c, self.add(d, t), e, f, g
        return [self.add(word(v), x) for v, x in zip(iv, (a, b, c, d, e, f, g, h))]

    def slice_outputs(self, outputs):
        count = len(self.ops) // 2
        live = bytearray(513 + count)
        for x in outputs:
            live[x >> 1] = 1
        for i in reversed(range(count)):
            if live[513+i]:
                live[self.ops[2*i] >> 1] = 1
                live[(self.ops[2*i+1] & ~AND) >> 1] = 1
        index = array.array('I', range(513))
        result = array.array('I')
        def remap(x):
            return 2 * index[x >> 1] + (x & 1)
        for i in range(count):
            index.append(513 + len(result) // 2)
            if live[513+i]:
                a, b = self.ops[2*i:2*i+2]
                result.extend((remap(a), remap(b & ~AND) | (b & AND)))
        self.ops = result
        return [remap(x) for x in outputs]

    def write(self, path):
        payload = [[2 * (1 + 8 * (8 * k + 7 - i // 8) + i % 8) for i in range(64)] for k in range(8)]
        inner = self.compress(midstate(0x36), payload)
        outer = self.compress(midstate(0x5c), inner)
        outputs = [w[8*j+i] for w in outer[4:] for j in reversed(range(8)) for i in range(8)]
        if self.prune:
            outputs = self.slice_outputs(outputs)
        gates = len(self.ops) // 2
        nonlinear = sum(bool(v & AND) for v in self.ops[1::2])
        assert self.ops.itemsize == 4 and gates < 1 << 29
        if sys.byteorder != 'little':
            self.ops.byteswap()
        raw = b'BC01' + struct.pack('<II', int(self.prune), gates) + self.ops.tobytes() + struct.pack('<256I', *outputs)
        path.write_bytes(raw)
        return {'circuit_sha256': hashlib.sha256(raw).hexdigest(), 'gates': gates, 'and_gates': nonlinear, 'neighbor_transcript_bytes_per_repetition': (nonlinear + 7) // 8}


RUST = r'''
use std::{env, fs, io::{self, Read, Write}};
const N: usize = 219;
type H = [u8;32];
type Inputs = [[u8;64];3];
type R<T> = Result<T, &'static str>;
#[link(name="crypto")]
extern "C" { fn SHA256(data:*const u8, len:usize, out:*mut u8)->*mut u8; }
fn hash(parts:&[&[u8]]) -> H {
    let data = parts.concat(); let mut out = [0;32];
    unsafe { SHA256(data.as_ptr(),data.len(),out.as_mut_ptr()); } out
}
fn expand(label:&[u8], seed:&H, len:usize)->Vec<u8> {
    let mut out=Vec::with_capacity(len+32);
    for i in 0..len.div_ceil(32) {out.extend(hash(&[label,seed,&(i as u32).to_le_bytes()]));}
    out.truncate(len); out
}
fn challenges(root:&H)->Vec<usize> {
    let mut out=Vec::new();
    for i in 0u32.. {for v in hash(&[b"SCM1/challenges",root,&i.to_le_bytes()]) {
        if v<255 {out.push((v%3) as usize); if out.len()==N {return out;}}
    }} unreachable!()
}
fn take<'a>(input:&mut &'a [u8], n:usize)->R<&'a [u8]> {
    if input.len()<n {return Err("truncated");}
    let (a,b)=input.split_at(n); *input=b; Ok(a)
}
fn fixed<const L:usize>(input:&mut &[u8])->R<[u8;L]> {Ok(take(input,L)?.try_into().unwrap())}
fn u32le(b:&mut &[u8])->R<u32> {Ok(u32::from_le_bytes(fixed(b)?))}
struct Circuit {id:H, ops:Vec<(u32,u32)>, out:Vec<u32>, ands:usize}
impl Circuit {
    fn load(raw:&[u8])->R<Self> {
        let mut b=raw; if take(&mut b,4)?!=b"BC01" || u32le(&mut b)?>1 {return Err("circuit header");}
        let n=u32le(&mut b)? as usize; if b.len()!=8*n+1024 {return Err("circuit length");}
        let mut ops=Vec::with_capacity(n); let mut ands=0;
        for i in 0..n {let a=u32le(&mut b)?; let v=u32le(&mut b)?;
            if (a>>1) as usize>=513+i || ((v&0x7fffffff)>>1) as usize>=513+i {return Err("gate order");}
            ands+=(v>>31) as usize; ops.push((a,v));
        }
        let mut out=Vec::new(); for _ in 0..256 {let v=u32le(&mut b)?;
            if (v>>1) as usize>=513+n {return Err("output wire");} out.push(v);
        } Ok(Self{id:hash(&[raw]),ops,out,ands})
    }
    fn width(&self)->usize {self.ands.div_ceil(8)}
}
fn bit(b:&[u8],i:usize)->u8 {(b[i/8]>>(i%8))&1}
fn put(b:&mut [u8],i:usize,v:u8) {b[i/8]|=(v&1)<<(i%8);}
fn rot(x:u8)->u8 {(x>>1)|((x&1)<<2)}
fn wire(values:&[u8],v:u32)->u8 {values[(v>>1) as usize] ^ (7*(v as u8&1))}
fn input_share(s:&H)->[u8;64] {expand(b"SCM1/input",s,64).try_into().unwrap()}
struct Views {g:[Vec<u8>;3], y:[H;3]}
// Lanes i and i+1 determine party i's AND output. In verification the
// neighboring party's AND outputs come from its committed transcript.
fn evaluate(c:&Circuit,s:&[H;3],x:&Inputs,neighbor:Option<(usize,&[u8])>)->Views {
    let w=c.width(); let tape=s.map(|v|expand(b"SCM1/tape",&v,w));
    let mut g:[Vec<u8>;3]=std::array::from_fn(|_|vec![0;w]);
    let mut v=Vec::with_capacity(513+c.ops.len()); v.push(0);
    for i in 0..512 {v.push(bit(&x[0],i)|(bit(&x[1],i)<<1)|(bit(&x[2],i)<<2));}
    let mut k=0; for &(left,right) in &c.ops {
        let a=wire(&v,left); let b=wire(&v,right&0x7fffffff);
        if right>>31==0 {v.push(a^b); continue;}
        let r=bit(&tape[0],k)|(bit(&tape[1],k)<<1)|(bit(&tape[2],k)<<2);
        let mut z=(a&b)^(a&rot(b))^(rot(a)&b)^r^rot(r);
        if let Some((j,record))=neighbor {z=(z & !(1<<j)) | (bit(record,k)<<j);}
        for p in 0..3 {put(&mut g[p],k,z>>p);} k+=1; v.push(z);
    }
    let mut y=[[0;32];3]; for (i,&o) in c.out.iter().enumerate() {
        let z=wire(&v,o); for p in 0..3 {put(&mut y[p],i,z>>p);}
    } Views{g,y}
}
fn commit(c:&Circuit,i:usize,p:usize,s:&H,x:&[u8;64],g:&[u8],y:&H)->H {
    hash(&[b"SCM1/view",&c.id,&(i as u32).to_le_bytes(),&[p as u8],s,x,g,y])
}
fn append_row(rows:&mut Vec<u8>,h:&[H;3],y:&[H;3]) {
    for p in 0..3 {rows.extend(h[p]); rows.extend(y[p]);}
}
fn root(c:&Circuit,cc:&H,rows:&[u8])->H {hash(&[b"SCM1/fs",&c.id,&(N as u32).to_le_bytes(),cc,rows])}
struct Round {s:[H;3], x2:[u8;64], h:[H;3], g:[Vec<u8>;3]}
fn prove(c:&Circuit,cc:&H,seed:&[u8;64])->R<Vec<u8>> {
    let mut rng=fs::File::open("/dev/urandom").map_err(|_|"entropy")?;
    let mut rounds=Vec::new(); let mut rows=Vec::new();
    for i in 0..N {
        let mut s=[[0;32];3]; for t in &mut s {rng.read_exact(t).map_err(|_|"entropy")?;}
        let mut x=[input_share(&s[0]),input_share(&s[1]),*seed];
        for b in 0..64 {x[2][b]=seed[b]^x[0][b]^x[1][b];}
        let Views{g,y}=evaluate(c,&s,&x,None);
        if (0..32).any(|b|y[0][b]^y[1][b]^y[2][b]!=cc[b]) {return Err("independent HMAC mismatch");}
        let h=std::array::from_fn(|p|commit(c,i,p,&s[p],&x[p],&g[p],&y[p]));
        append_row(&mut rows,&h,&y); rounds.push(Round{s,x2:x[2],h,g});
    }
    let digest=root(c,cc,&rows); let mut proof=b"SCM1".to_vec(); proof.extend(digest);
    for (e,r) in challenges(&digest).into_iter().zip(rounds) {
        let j=(e+1)%3; let k=(e+2)%3;
        proof.extend(r.h[k]); proof.extend(r.s[e]); proof.extend(r.s[j]);
        if k!=2 {proof.extend(r.x2);} proof.extend(&r.g[j]);
    } Ok(proof)
}
fn verify(c:&Circuit,cc:&H,mut proof:&[u8])->R<()> {
    if take(&mut proof,4)?!=b"SCM1" {return Err("proof header");}
    let digest:H=fixed(&mut proof)?; let choices=challenges(&digest);
    let expected=N*(96+c.width())+64*choices.iter().filter(|&&e|e!=0).count();
    if proof.len()!=expected {return Err("proof length");}
    let mut rows=Vec::new();
    for (i,e) in choices.into_iter().enumerate() {
        let j=(e+1)%3; let k=(e+2)%3; let mut h=[[0;32];3]; h[k]=fixed(&mut proof)?;
        let mut s=[[0;32];3]; s[e]=fixed(&mut proof)?; s[j]=fixed(&mut proof)?;
        let mut x=[[0;64];3]; for p in [e,j] {x[p]=if p==2 {fixed(&mut proof)?} else {input_share(&s[p])};}
        let record=take(&mut proof,c.width())?;
        if c.ands%8!=0 && record.last().unwrap()>>(c.ands%8)!=0 {return Err("padding");}
        let Views{g,mut y}=evaluate(c,&s,&x,Some((j,record)));
        for b in 0..32 {y[k][b]=cc[b]^y[e][b]^y[j][b];}
        for p in [e,j] {h[p]=commit(c,i,p,&s[p],&x[p],&g[p],&y[p]);}
        append_row(&mut rows,&h,&y);
    }
    if root(c,cc,&rows)!=digest {return Err("transcript binding");} Ok(())
}
fn run()->R<()> {
    let args:Vec<_>=env::args().collect(); if args.len()!=4 {return Err("mode circuit chaincode");}
    let c=Circuit::load(&fs::read(&args[2]).map_err(|_|"circuit read")?)?;
    let cc:H=fs::read(&args[3]).map_err(|_|"public input read")?.try_into().map_err(|_|"public input width")?;
    let mut input=Vec::new(); io::stdin().take((N*(160+c.width())+37) as u64).read_to_end(&mut input).map_err(|_|"stdin")?;
    match args[1].as_str() {
        "prove"=>{let seed=input.try_into().map_err(|_|"seed width")?; let proof=prove(&c,&cc,&seed)?;
            io::stdout().write_all(&proof).map_err(|_|"stdout")},
        "verify"=>verify(&c,&cc,&input), _=>Err("unknown mode")
    }
}
fn main(){if let Err(e)=run(){eprintln!("{}",e);std::process::exit(1);}}
'''


def cpu_seconds():
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    return r.ru_utime + r.ru_stime


def invoke(exe, mode, circuit, public, data, reject=None):
    before = cpu_seconds()
    p = subprocess.run([exe, mode, circuit, public], input=data, capture_output=True)
    ms = 1000 * (cpu_seconds() - before)
    if reject is None and p.returncode != 0:
        raise RuntimeError(p.stderr.decode(errors='replace'))
    if reject is not None and (p.returncode != 1 or p.stderr.decode().strip() != reject):
        raise RuntimeError(f'control expected {reject}, got {p.returncode} {p.stderr!r}')
    return p.stdout, ms


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = []
    seed = hashlib.sha512(b'Sitoshi public synthetic witness / pruned HMAC v1').digest()
    cc = hmac.digest(b'Bitcoin seed', seed, 'sha512')[32:]
    with tempfile.TemporaryDirectory() as td:
        d = Path(td)
        src, exe = d / 'main.rs', d / 'mith'
        src.write_text(RUST, encoding='utf-8')
        rustc = subprocess.check_output(['rustc', '--version'], text=True).strip()
        subprocess.run(['rustc', '--edition=2021', '-C', 'opt-level=3', src, '-o', exe], check=True)
        public, wrong = d / 'public', d / 'wrong'
        public.write_bytes(cc)
        wrong.write_bytes(bytes([cc[0] ^ 1]) + cc[1:])
        for prune in (False, True):
            circuit = d / f'circuit-{int(prune)}'
            row = Circuit(prune).write(circuit)
            proof, prover_ms = invoke(exe, 'prove', circuit, public, seed)
            times = [invoke(exe, 'verify', circuit, public, proof)[1] for _ in range(3)]
            invoke(exe, 'verify', circuit, wrong, proof, 'transcript binding')
            invoke(exe, 'verify', circuit, public, proof[:-1], 'proof length')
            invoke(exe, 'verify', circuit, public, proof + b'\0', 'proof length')
            changed = bytearray(proof)
            changed[-1] ^= 1
            invoke(exe, 'verify', circuit, public, changed, 'transcript binding')
            transcript = REPS * row['neighbor_transcript_bytes_per_repetition']
            fixed_bytes = 36 + 96 * REPS
            explicit_shares = len(proof) - fixed_bytes - transcript
            assert 0 <= explicit_shares <= 64 * REPS and explicit_shares % 64 == 0
            row.update(mode='pruned' if prune else 'ordinary', proof_bytes=len(proof), proof_sha256=hashlib.sha256(proof).hexdigest(), header_bytes=36, hidden_commitment_bytes=32 * REPS, opened_tape_seed_bytes=64 * REPS, explicit_input_share_bytes=explicit_shares, neighbor_transcript_bytes=transcript, prover_process_cpu_ms=prover_ms, verifier_process_cpu_ms=times, median_verifier_process_cpu_ms=statistics.median(times), below_30000_bytes=len(proof) < 30000, rejection_controls=['other chain code', 'truncation', 'trailing byte', 'changed neighbor transcript'])
            rows.append(row)
    ordinary, pruned = rows
    assert pruned['and_gates'] < ordinary['and_gates']
    result = {'status': 'PASS', 'statement': '64-byte seed -> rightmost 32 bytes of master HMAC-SHA512', 'public_chaincode_hex': cc.hex(), 'synthetic_seed_hex': seed.hex(), 'repetitions': REPS, 'cpu_affinity': [cpu], 'machine': platform.machine(), 'rustc': rustc, 'timing_scope': 'fresh native process including circuit read, validation, hashing, stdin and exit; excludes Python circuit generation', 'rows': rows, 'paired_transcript_bytes_saved': ordinary['neighbor_transcript_bytes'] - pruned['neighbor_transcript_bytes'], 'paired_total_bytes_saved': ordinary['proof_bytes'] - pruned['proof_bytes'], 'turn1394_reported_bytes': PRIOR_BYTES, 'turn1394_minus_pruned_bytes': PRIOR_BYTES - pruned['proof_bytes'], 'scope': 'Paired modes use fresh tape seeds. Challenge-dependent input-share counts may differ. Historical comparison includes protocol and framing differences. Bitcoin output binding, protocol security review and QROM analysis remain open.'}
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False, encoding='utf-8') as f:
        json.dump(result, f, indent=2, allow_nan=False)
        f.write('\n')
        tmp = Path(f.name)
    try:
        assert json.loads(tmp.read_text()) == result
        os.replace(tmp, DATA)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATA.relative_to(ROOT)), **result}, allow_nan=False))


if __name__ == '__main__':
    main()
