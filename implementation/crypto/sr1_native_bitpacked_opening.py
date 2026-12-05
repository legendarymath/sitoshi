"""Build and measure a native three-party MPC-in-the-head opening of SR-1 R4.

Public statement: HMAC-SHA512('Bitcoin seed', seed64) || context32.
The fixture context is opaque. Bitcoin transaction parsing, BIP-86 derivation,
QROM soundness and production zero-knowledge assurance are outside this test.
The verifier runs in separate processes and receives only statement and proof.
"""
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import tempfile


RUST = r'''
use std::{convert::TryInto, env, fs, io::Read, time::Instant};
include!("constants.rs");
#[link(name="crypto")]
extern "C" { fn SHA256(p: *const u8, n: usize, out: *mut u8) -> *mut u8; }
type Digest = [u8; 32];
type Word = [u32; 64];
const REPS: usize = 219;
fn hash(x: &[u8]) -> Digest {
    let mut d = [0; 32];
    unsafe { SHA256(x.as_ptr(), x.len(), d.as_mut_ptr()); }
    d
}
fn packed(n: usize) -> usize { (n + 7) / 8 }
fn get(x: &[u8], i: usize) -> u8 { (x[i / 8] >> (i % 8)) & 1 }
fn put(x: &mut [u8], i: usize, b: u8) { x[i / 8] |= (b & 1) << (i % 8); }
fn word(x: u64) -> Word { std::array::from_fn(|i| ((x >> i) & 1) as u32) }
fn shift(x: Word, n: usize) -> Word { std::array::from_fn(|i| if i+n < 64 { x[i+n] } else { 0 }) }
fn rot(x: Word, n: usize) -> Word { std::array::from_fn(|i| x[(i+n)%64]) }

// Literals 0 and 1 are constants. Toggling the low bit complements a literal.
// Wires 1..=512 hold input bits. All later wire indices follow gate order.
struct Gate { a: u32, b: u32, nonlinear: bool }
struct Circuit { gates: Vec<Gate>, ands: usize }
impl Circuit {
    fn gate(&mut self, a: u32, b: u32, nonlinear: bool) -> u32 {
        let id = 2 * (513 + self.gates.len() as u32);
        self.gates.push(Gate { a, b, nonlinear });
        self.ands += nonlinear as usize;
        id
    }
    fn xor(&mut self, a: u32, b: u32) -> u32 {
        if a < 2 || b < 2 { return a ^ b; }
        if a >> 1 == b >> 1 { return (a ^ b) & 1; }
        self.gate(a, b, false)
    }
    fn and(&mut self, a: u32, b: u32) -> u32 {
        if a == 0 || b == 0 || (a ^ b) == 1 { return 0; }
        if a == 1 || a == b { return b; }
        if b == 1 { return a; }
        self.gate(a, b, true)
    }
    fn majority(&mut self, a: u32, b: u32, c: u32) -> u32 {
        let (p,q,r) = if b < 2 { (b,a,c) } else if c < 2 { (c,a,b) } else { (a,b,c) };
        let u = self.xor(p,q); let v = self.xor(p,r);
        let uv = self.and(u,v); self.xor(p,uv)
    }
    fn add(&mut self, a: Word, b: Word) -> Word {
        let mut out = [0;64]; let mut carry = 0;
        for i in 0..64 {
            let s = self.xor(a[i], b[i]); out[i] = self.xor(s,carry);
            if i != 63 { carry = self.majority(a[i],b[i],carry); }
        }
        out
    }
    fn sum(&mut self, xs: &[Word]) -> Word { xs.iter().copied().fold(word(0), |a,b| self.add(a,b)) }
    fn xor3(&mut self, a: Word, b: Word, c: Word) -> Word {
        std::array::from_fn(|i| { let x = self.xor(a[i],b[i]); self.xor(x,c[i]) })
    }
    fn compress(&mut self, iv: [Word;8], m: [Word;16], feed: bool) -> [Word;8] {
        let mut w = m.to_vec();
        for t in 16..80 {
            let x=w[t-15]; let y=w[t-2];
            let s0=self.xor3(rot(x,1),rot(x,8),shift(x,7));
            let s1=self.xor3(rot(y,19),rot(y,61),shift(y,6));
            w.push(self.sum(&[w[t-16],s0,w[t-7],s1]));
        }
        let mut state=iv;
        for t in 0..80 {
            let [a,b,c,d,e,f,g,h]=state;
            let s1=self.xor3(rot(e,14),rot(e,18),rot(e,41));
            let ch=std::array::from_fn(|i| {
                let u=self.xor(f[i],g[i]); let v=self.and(e[i],u); self.xor(g[i],v)
            });
            let t1=self.sum(&[word(K[t]),w[t],h,s1,ch]);
            let s0=self.xor3(rot(a,28),rot(a,34),rot(a,39));
            let maj=std::array::from_fn(|i| self.majority(a[i],b[i],c[i]));
            let t2=self.add(s0,maj);
            state=[self.add(t1,t2),a,b,c,self.add(d,t1),e,f,g];
        }
        if feed { std::array::from_fn(|i| self.add(iv[i],state[i])) } else { state }
    }
}
fn mid(c: &mut Circuit, pad: u8) -> [Word;8] {
    let mut b=[pad;128]; for (i,x) in b"Bitcoin seed".iter().enumerate() { b[i]^=x; }
    let block=std::array::from_fn(|i| word(u64::from_be_bytes(b[i*8..i*8+8].try_into().unwrap())));
    c.compress(IV.map(word),block,true)
}
fn final_block(data: [Word;8]) -> [Word;16] {
    let mut b=[[0;64];16]; b[..8].copy_from_slice(&data);
    b[8]=word(1u64<<63); b[15]=word(192*8); b
}
struct Relation { c: Circuit, output: [Word;8], outer_mid: [u64;8] }
fn relation() -> Relation {
    let mut c=Circuit { gates: Vec::new(), ands: 0 };
    let inner=mid(&mut c,0x36); let outer=mid(&mut c,0x5c);
    assert!(c.gates.is_empty());
    let seed=std::array::from_fn(|w| std::array::from_fn(|i| {
        let wire=1+(8*w+7-i/8)*8+i%8; 2*wire as u32
    }));
    let inner_digest=c.compress(inner,final_block(seed),true);
    let output=c.compress(outer,final_block(inner_digest),false);
    let outer_mid=outer.map(|w| w.iter().enumerate().map(|(i,b)| (*b as u64)<<i).sum());
    Relation { c, output, outer_mid }
}
fn target(r: &Relation, statement: &[u8]) -> Vec<u8> {
    statement[..64].chunks_exact(8).zip(r.outer_mid.iter()).flat_map(|(x,m)| {
        u64::from_be_bytes(x.try_into().unwrap()).wrapping_sub(*m).to_be_bytes()
    }).collect()
}
fn lit(values: &[u8], wire: u32) -> u8 {
    values[(wire>>1) as usize] ^ (7 * ((wire&1) as u8))
}
fn output(r: &Relation, values: &[u8], lane: usize) -> Vec<u8> {
    let mut b=vec![0;64];
    for w in 0..8 { for i in 0..64 {
        let j=(8*w+7-i/8)*8+i%8; put(&mut b,j,lit(values,r.output[w][i])>>lane);
    }} b
}
fn prefix(tag: &[u8], round: usize, party: usize) -> Vec<u8> {
    let mut x=b"Sitoshi/SR1-MPC-opening/v1/".to_vec(); x.extend(tag);
    x.extend((round as u32).to_be_bytes()); x.push(party as u8); x
}
fn tape(seed: &Digest, round: usize, party: usize, n: usize) -> Vec<u8> {
    let mut x=prefix(b"tape",round,party); x.extend(seed); let base=x.len();
    let mut out=Vec::with_capacity(n+32);
    for i in 0..((n+31)/32) { x.truncate(base); x.extend((i as u32).to_be_bytes()); out.extend(hash(&x)); }
    out.truncate(n); out
}
fn commit(round: usize, p: usize, seed: &Digest, delta: &[u8], msg: &[u8], out: &[u8]) -> Digest {
    let mut x=prefix(b"view",round,p); x.extend(seed);
    if p==2 { x.extend(delta); } x.extend(msg); x.extend(out); hash(&x)
}
fn root_input(statement: &[u8]) -> Vec<u8> {
    let mut x=prefix(b"root",REPS,0); x.extend(statement); x
}
fn absorb(x: &mut Vec<u8>, commits: &[Digest;3], outs: &[Vec<u8>;3]) {
    for p in 0..3 { x.extend(commits[p]); x.extend(&outs[p]); }
}
fn challenges(root: &Digest) -> Vec<usize> {
    let mut result=Vec::new();
    for i in 0.. { let mut x=prefix(b"challenge",i,0); x.extend(root);
        for b in hash(&x) { if b<255 { result.push((b%3) as usize); if result.len()==REPS { return result; } } }
    } unreachable!()
}
fn next(x: u8) -> u8 { ((x>>1)|((x&1)<<2))&7 }
struct Record { seeds: [Digest;3], delta: Vec<u8>, msgs: [Vec<u8>;3], commits: [Digest;3] }
fn prove(r: &Relation, seed: &[u8], statement: &[u8]) -> Vec<u8> {
    let mut rng=fs::File::open("/dev/urandom").unwrap(); let size=packed(r.c.ands);
    let mut transcript=root_input(statement); let expected=target(r,statement);
    let mut records=Vec::new();
    for round in 0..REPS {
        let mut seeds=[[0;32];3]; for s in &mut seeds { rng.read_exact(s).unwrap(); }
        let tapes: [Vec<u8>;3]=std::array::from_fn(|p| tape(&seeds[p],round,p,64+size));
        let delta: Vec<u8>=(0..64).map(|i| seed[i]^tapes[0][i]^tapes[1][i]^tapes[2][i]).collect();
        let mut v=Vec::with_capacity(513+r.c.gates.len()); v.push(0);
        for i in 0..512 { v.push(get(&tapes[0],i)|(get(&tapes[1],i)<<1)|((get(&tapes[2],i)^get(&delta,i))<<2)); }
        let mut msgs: [Vec<u8>;3]=std::array::from_fn(|_| vec![0;size]); let mut j=0;
        for g in &r.c.gates {
            let a=lit(&v,g.a); let b=lit(&v,g.b);
            let z=if g.nonlinear {
                let k=512+j; let mask=get(&tapes[0],k)|(get(&tapes[1],k)<<1)|(get(&tapes[2],k)<<2);
                let z=(a&b)^(a&next(b))^(next(a)&b)^mask^next(mask);
                for p in 0..3 { put(&mut msgs[p],j,z>>p); } j+=1; z
            } else { a^b }; v.push(z);
        }
        let outs: [Vec<u8>;3]=std::array::from_fn(|p| output(r,&v,p));
        assert!((0..64).all(|i| (outs[0][i]^outs[1][i]^outs[2][i])==expected[i]));
        let commits=std::array::from_fn(|p| commit(round,p,&seeds[p],&delta,&msgs[p],&outs[p]));
        absorb(&mut transcript,&commits,&outs); records.push(Record{seeds,delta,msgs,commits});
    }
    let root=hash(&transcript); let mut proof=root.to_vec();
    for (p,rec) in challenges(&root).into_iter().zip(records) {
        let q=(p+1)%3; proof.extend(rec.seeds[p]); proof.extend(rec.seeds[q]); proof.extend(rec.commits[(q+1)%3]);
        proof.extend(&rec.msgs[q]); if p==2 || q==2 { proof.extend(rec.delta); }
    } proof
}
fn verify(r: &Relation, statement: &[u8], proof: &[u8]) -> bool {
    if proof.len()<32 { return false; } let root: Digest=proof[..32].try_into().unwrap();
    let cs=challenges(&root); let size=packed(r.c.ands);
    let needed=32+REPS*(96+size)+64*cs.iter().filter(|&&p| p!=0).count();
    if proof.len()!=needed { return false; }
    let mut offset=32; let mut read=|n: usize| { let start=offset; offset+=n; &proof[start..offset] };
    let mut transcript=root_input(statement); let expected=target(r,statement);
    for (round,p) in cs.into_iter().enumerate() {
        let q=(p+1)%3; let h=(p+2)%3; let sp=&read(32).try_into().unwrap(); let sq=&read(32).try_into().unwrap();
        let hidden: Digest=read(32).try_into().unwrap(); let mq=read(size);
        if r.c.ands%8!=0 && mq[size-1]>>(r.c.ands%8)!=0 { return false; }
        let delta=if p==2 || q==2 { read(64) } else { &[] };
        let tp=tape(sp,round,p,64+size); let tq=tape(sq,round,q,64+size);
        let input=|t: &[u8],party: usize,i: usize| get(t,i)^if party==2 { get(delta,i) } else { 0 };
        let mut v=Vec::with_capacity(513+r.c.gates.len()); v.push(0);
        for i in 0..512 { v.push(input(&tp,p,i)|(input(&tq,q,i)<<1)); }
        let mut mp=vec![0;size]; let mut j=0;
        for g in &r.c.gates {
            let a=lit(&v,g.a); let b=lit(&v,g.b);
            let z=if g.nonlinear {
                let ap=a&1; let bp=b&1; let aq=(a>>1)&1; let bq=(b>>1)&1;
                let zp=(ap&bp)^(ap&bq)^(aq&bp)^get(&tp,512+j)^get(&tq,512+j);
                put(&mut mp,j,zp); let pair=zp|(get(mq,j)<<1); j+=1; pair
            } else { (a^b)&3 }; v.push(z);
        }
        let mut outs: [Vec<u8>;3]=std::array::from_fn(|_| Vec::new());
        outs[p]=output(r,&v,0); outs[q]=output(r,&v,1);
        outs[h]=(0..64).map(|i| expected[i]^outs[p][i]^outs[q][i]).collect();
        let mut commits=[[0;32];3]; commits[h]=hidden;
        commits[p]=commit(round,p,sp,delta,&mp,&outs[p]); commits[q]=commit(round,q,sq,delta,mq,&outs[q]);
        absorb(&mut transcript,&commits,&outs);
    }
    hash(&transcript)==root
}
fn main() {
    let a: Vec<String>=env::args().collect(); let t=Instant::now(); let r=relation();
    let statement=fs::read(&a[2]).unwrap(); assert_eq!(statement.len(),96);
    if a[1]=="prove" {
        let seed=fs::read(&a[4]).unwrap(); assert_eq!(seed.len(),64);
        let proof=prove(&r,&seed,&statement); fs::write(&a[3],proof).unwrap();
        println!("{} {}",r.c.ands,r.c.gates.len());
    } else {
        assert_eq!(a[1],"verify");
        let limit=32+REPS*(96+packed(r.c.ands)+64);
        let mut proof=Vec::new(); fs::File::open(&a[3]).unwrap().take((limit+1) as u64).read_to_end(&mut proof).unwrap();
        let start=Instant::now(); let ok=verify(&r,&statement,&proof); let inner=start.elapsed().as_nanos();
        if !ok { std::process::exit(2); } println!("{} {}",inner,t.elapsed().as_nanos());
    }
}
'''


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    mask = (1 << 64) - 1
    iv = [math.isqrt(p << 128) & mask for p in primes[:8]]
    k = [cube_root(p << 192) & mask for p in primes]
    return f'const IV: [u64;8] = {iv};\nconst K: [u64;80] = {k};\n'


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        (work / 'main.rs').write_text(RUST)
        (work / 'constants.rs').write_text(constants())
        exe = work / 'opening'
        subprocess.run(['rustc', '--edition=2021', '-O', work / 'main.rs', '-o', exe], check=True)
        statement, proof, witness = (work / x for x in ('statement', 'proof', 'fixture'))
        seed = hashlib.sha512(b'Sitoshi public SR1 native bitpacked fixture v1').digest()
        digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
        context = hashlib.sha256(b'Sitoshi synthetic payment context v1').digest()
        statement.write_bytes(digest + context)
        witness.write_bytes(seed)
        result = subprocess.check_output([exe, 'prove', statement, proof, witness], text=True)
        ands, gates = map(int, result.split())
        witness.unlink()
        raw = proof.read_bytes()
        cmd = [exe, 'verify', statement, proof]
        timings = [list(map(int, subprocess.check_output(cmd, text=True).split())) for _ in range(5)]
        controls = []

        def reject(label, public, frame):
            statement.write_bytes(public)
            proof.write_bytes(frame)
            rc = subprocess.run(cmd, capture_output=True).returncode
            if rc != 2:
                raise RuntimeError(f'{label} returned {rc}, expected verifier rejection 2')
            controls.append(label)

        def flip(data, pos):
            buf = bytearray(data)
            buf[pos] ^= 1
            return bytes(buf)

        public = digest + context
        for pos, label in [(0, 'master_scalar_bytes'), (63, 'chain_code_bytes'), (95, 'context')]:
            reject(label, flip(public, pos), raw)
        for pos, label in [(0, 'challenge_root'), (32, 'first_seed'), (64, 'second_seed'),
                           (96, 'hidden_commitment'), (128, 'and_transcript')]:
            reject(label, public, flip(raw, pos))
        reject('truncated', public, raw[:-1])
        reject('trailing_byte', public, raw + b'\x00')
        tape_bytes = (ands + 7) // 8
        delta_total = len(raw) - 32 - 219 * (96 + tape_bytes)
        if not (0 <= delta_total <= 64 * 219 and delta_total % 64 == 0):
            raise RuntimeError('independent proof byte accounting failed')
        print(json.dumps({'status': 'PASS', 'repetitions': 219, 'and_gates': ands,
              'xor_and_gates_total': gates, 'challenge_root_bytes': 32,
              'opened_seeds_and_hidden_commitment_bytes': 219 * 96,
              'packed_and_transcript_bytes': 219 * tape_bytes, 'input_correction_bytes': delta_total,
              'proof_bytes': len(raw), 'under_30000_bytes': len(raw) < 30000,
              'difference_from_T1086_estimate_bytes': len(raw) - 3070420,
              'verify_ms_median': statistics.median(t[0] for t in timings) / 1e6,
              'verify_with_circuit_build_and_input_io_ms_median': statistics.median(t[1] for t in timings) / 1e6,
              'verify_ns_pairs': timings, 'cpu': cpu, 'negative_controls': controls,
              'statement_hex': public.hex(), 'proof_sha256': hashlib.sha256(raw).hexdigest(),
              'rustc': subprocess.check_output(['rustc', '--version'], text=True).strip(),
              'scope': 'Fresh prover coins each run. Verifier processes share the circuit definition. Timings use one pinned host core. A public context digest is transcript-bound. Bitcoin spend eligibility, a formal ZK proof and quantum soundness are open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
