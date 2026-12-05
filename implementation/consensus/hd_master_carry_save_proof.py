"""Measure two SHA-512 adder networks with the same three-party proof encoding.

Run from the repository root with Python 3, rustc and OpenSSL libcrypto.
All seeds used as wallet fixtures are public test data. The verifier process
receives only a chain code, circuit profile and proof. This experiment makes
no security-level, wallet-ownership or production-protocol claim.
"""

import hashlib
import hmac
import json
import os
import platform
import statistics
import subprocess
import tempfile
from pathlib import Path


RUST = r'''
use std::collections::VecDeque;
use std::convert::TryInto;
use std::env;
use std::fs::{self, File};
use std::io::Read;
use std::time::Instant;

#[link(name="crypto")]
extern "C" { fn SHA256(p: *const u8, n: usize, out: *mut u8) -> *mut u8; }

const ROUNDS: usize = 219;
const IV: [u64;8] = [0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179];
const K: [u64;80] = [
0x428a2f98d728ae22,0x7137449123ef65cd,0xb5c0fbcfec4d3b2f,0xe9b5dba58189dbbc,
0x3956c25bf348b538,0x59f111f1b605d019,0x923f82a4af194f9b,0xab1c5ed5da6d8118,
0xd807aa98a3030242,0x12835b0145706fbe,0x243185be4ee4b28c,0x550c7dc3d5ffb4e2,
0x72be5d74f27b896f,0x80deb1fe3b1696b1,0x9bdc06a725c71235,0xc19bf174cf692694,
0xe49b69c19ef14ad2,0xefbe4786384f25e3,0x0fc19dc68b8cd5b5,0x240ca1cc77ac9c65,
0x2de92c6f592b0275,0x4a7484aa6ea6e483,0x5cb0a9dcbd41fbd4,0x76f988da831153b5,
0x983e5152ee66dfab,0xa831c66d2db43210,0xb00327c898fb213f,0xbf597fc7beef0ee4,
0xc6e00bf33da88fc2,0xd5a79147930aa725,0x06ca6351e003826f,0x142929670a0e6e70,
0x27b70a8546d22ffc,0x2e1b21385c26c926,0x4d2c6dfc5ac42aed,0x53380d139d95b3df,
0x650a73548baf63de,0x766a0abb3c77b2a8,0x81c2c92e47edaee6,0x92722c851482353b,
0xa2bfe8a14cf10364,0xa81a664bbc423001,0xc24b8b70d0f89791,0xc76c51a30654be30,
0xd192e819d6ef5218,0xd69906245565a910,0xf40e35855771202a,0x106aa07032bbd1b8,
0x19a4c116b8d2d0c8,0x1e376c085141ab53,0x2748774cdf8eeb99,0x34b0bcb5e19b48a8,
0x391c0cb3c5c95a63,0x4ed8aa4ae3418acb,0x5b9cca4f7763e373,0x682e6ff3d6b2b8a3,
0x748f82ee5defb2fc,0x78a5636f43172f60,0x84c87814a1f0ab72,0x8cc702081a6439ec,
0x90befffa23631e28,0xa4506cebde82bde9,0xbef9a3f7b2c67915,0xc67178f2e372532b,
0xca273eceea26619c,0xd186b8c721c0c207,0xeada7dd6cde0eb1e,0xf57d4f7fee6ed178,
0x06f067aa72176fba,0x0a637dc5a2c898a6,0x113f9804bef90dae,0x1b710b35131c471b,
0x28db77f523047d84,0x32caab7b40c72493,0x3c9ebe0a15c9bebc,0x431d67c49c100d4c,
0x4cc5d4becb3e42b6,0x597f299cfc657e2a,0x5fcb6fab3ad6faec,0x6c44198c4a475817];

type Word = [usize;64];
type Digest = [u8;32];
#[derive(Clone,Copy)]
enum Gate { Const(u8), Input(usize), Xor(usize,usize), And(usize,usize) }
struct Circuit { gates: Vec<Gate>, outputs: Vec<usize>, ands: usize, csa: bool }
fn word(v:u64) -> Word { std::array::from_fn(|i| ((v >> i) & 1) as usize) }

impl Circuit {
    fn push(&mut self, g:Gate) -> usize { self.gates.push(g); self.gates.len()-1 }
    fn xor(&mut self, a:usize, b:usize) -> usize {
        if a==b {0} else if a==0 {b} else if b==0 {a} else {self.push(Gate::Xor(a,b))}
    }
    fn and(&mut self, a:usize, b:usize) -> usize {
        if a==0 || b==0 {0} else if a==b || b==1 {a} else if a==1 {b} else {self.push(Gate::And(a,b))}
    }
    fn maj(&mut self, a:usize, b:usize, c:usize) -> usize {
        let ab=self.xor(a,b); let ac=self.xor(a,c); let both=self.and(ab,ac);
        self.xor(a,both)
    }
    fn add(&mut self, a:Word, b:Word) -> Word {
        let mut carry=0;
        std::array::from_fn(|i| {
            let ab=self.xor(a[i],b[i]); let sum=self.xor(ab,carry);
            if i<63 {carry=self.maj(a[i],b[i],carry);}
            sum
        })
    }
    fn sum(&mut self, terms:&[Word]) -> Word {
        if !self.csa {return terms[1..].iter().fold(terms[0], |a,b| self.add(a,*b));}
        let mut q:VecDeque<Word>=terms.iter().copied().collect();
        while q.len()>2 {
            let a=q.pop_front().unwrap(); let b=q.pop_front().unwrap(); let c=q.pop_front().unwrap();
            let s=std::array::from_fn(|i| {let ab=self.xor(a[i],b[i]); self.xor(ab,c[i])});
            let carry=std::array::from_fn(|i| if i==0 {0} else {self.maj(a[i-1],b[i-1],c[i-1])});
            q.push_back(s); q.push_back(carry);
        }
        self.add(q[0],q[1])
    }
    fn sigma(&mut self, a:Word, r:usize, s:usize, t:usize, shift:bool) -> Word {
        std::array::from_fn(|i| {
            let pair=self.xor(a[(i+r)%64],a[(i+s)%64]);
            self.xor(pair, if shift && i+t>=64 {0} else {a[(i+t)%64]})
        })
    }
    fn compress(&mut self, state:[Word;8], block:[Word;16]) -> [Word;8] {
        let mut w=block.to_vec();
        for i in 16..80 {
            let s0=self.sigma(w[i-15],1,8,7,true); let s1=self.sigma(w[i-2],19,61,6,true);
            w.push(self.sum(&[w[i-16],s0,w[i-7],s1]));
        }
        let mut v=state;
        for i in 0..80 {
            let [a,b,c,d,e,f,g,h]=v;
            let upper=self.sigma(e,14,18,41,false);
            let choose=std::array::from_fn(|j| {let fg=self.xor(f[j],g[j]); let pick=self.and(e[j],fg); self.xor(g[j],pick)});
            let t1=self.sum(&[h,upper,choose,word(K[i]),w[i]]);
            let lower=self.sigma(a,28,34,39,false);
            let majority=std::array::from_fn(|j| self.maj(a[j],b[j],c[j]));
            let t2=self.add(lower,majority);
            v=[self.add(t1,t2),a,b,c,self.add(d,t1),e,f,g];
        }
        std::array::from_fn(|i| self.add(state[i],v[i]))
    }
    fn hmac_half(&mut self, pad:u8, message:[Word;8]) -> [Word;8] {
        let mut key=[pad;128];
        for (i,b) in b"Bitcoin seed".iter().enumerate() {key[i]^=*b;}
        let key_block=std::array::from_fn(|i| word(u64::from_be_bytes(key[i*8..i*8+8].try_into().unwrap())));
        let state=self.compress(IV.map(word),key_block);
        let mut block=[word(0);16]; block[..8].copy_from_slice(&message);
        block[8]=word(1<<63); block[15]=word(192*8);
        self.compress(state,block)
    }
    fn prune(&mut self) {
        let mut keep=vec![false;self.gates.len()];
        for &i in &self.outputs {keep[i]=true;}
        for i in (0..self.gates.len()).rev() {
            if keep[i] {if let Gate::Xor(a,b)|Gate::And(a,b)=self.gates[i] {keep[a]=true;keep[b]=true;}}
        }
        let mut map=vec![0;keep.len()]; let mut compact=Vec::new();
        for (i,g) in self.gates.iter().enumerate() {
            if !keep[i] {continue;}
            map[i]=compact.len();
            compact.push(match *g {
                Gate::Xor(a,b)=>Gate::Xor(map[a],map[b]),
                Gate::And(a,b)=>{self.ands+=1; Gate::And(map[a],map[b])}, other=>other
            });
        }
        for i in &mut self.outputs {*i=map[*i];}
        self.gates=compact;
    }
    fn build(csa:bool) -> Self {
        let mut c=Self{gates:vec![Gate::Const(0),Gate::Const(1)],outputs:vec![],ands:0,csa};
        let seed=std::array::from_fn(|w| std::array::from_fn(|i| c.push(Gate::Input((8*w+7-i/8)*8+i%8))));
        let inner=c.hmac_half(0x36,seed); let outer=c.hmac_half(0x5c,inner);
        for w in &outer[4..] {for byte in (0..8).rev() {c.outputs.extend_from_slice(&w[byte*8..byte*8+8]);}}
        c.prune(); c
    }
    fn log_bytes(&self) -> usize {(self.ands+7)/8}
}

fn hash(data:&[u8]) -> Digest {
    let mut out=[0;32]; unsafe {SHA256(data.as_ptr(),data.len(),out.as_mut_ptr());} out
}
fn expand(domain:u8, seed:&Digest, bytes:usize) -> Vec<u8> {
    let mut data=[0;37]; data[0]=domain; data[1..33].copy_from_slice(seed);
    let mut out=Vec::with_capacity(bytes+32);
    for i in 0..((bytes+31)/32) {data[33..].copy_from_slice(&(i as u32).to_le_bytes());out.extend(hash(&data));}
    out.truncate(bytes); out
}
fn challenges(root:&Digest) -> Vec<usize> {
    let mut out=Vec::with_capacity(ROUNDS); let mut counter=0u32;
    while out.len()<ROUNDS {
        let block=hash(&[&[2u8][..],root.as_slice(),&counter.to_le_bytes()].concat()); counter+=1;
        for x in block {if x<255 {out.push((x%3) as usize); if out.len()==ROUNDS {break;}}}
    }
    out
}
fn bit(buf:&[u8], i:usize) -> u8 {(buf[i/8]>>(i%8))&1}
fn put(buf:&mut [u8], i:usize, v:u8) {buf[i/8]|=v<<(i%8);}
#[derive(Clone,Default)]
struct View {seed:Digest, input:Vec<u8>, log:Vec<u8>, output:Digest}
fn commitment(v:&View) -> Digest {
    hash(&[&[3u8][..],&v.seed,&v.input,&v.log,&v.output].concat())
}

// A party's AND share is local products plus two adjacent random tape bits.
// During verification the next party supplies its committed AND outputs.
fn evaluate(c:&Circuit, views:&mut [View;3], opened:Option<usize>) {
    let tapes:[Vec<u8>;3]=std::array::from_fn(|p| expand(1,&views[p].seed,c.log_bytes()));
    let mut values:Vec<[u8;3]>=Vec::with_capacity(c.gates.len()); let mut n=0;
    for &g in &c.gates {
        let value=match g {
            Gate::Const(b)=>[b;3], Gate::Input(i)=>std::array::from_fn(|p| bit(&views[p].input,i)),
            Gate::Xor(a,b)=>std::array::from_fn(|p| values[a][p]^values[b][p]),
            Gate::And(a,b)=>{
                let x=values[a]; let y=values[b];
                let result=std::array::from_fn(|p| {
                    if let Some(first)=opened {
                        if p==(first+1)%3 {return bit(&views[p].log,n);}
                        if p!=first {return 0;}
                    }
                    let q=(p+1)%3;
                    let v=(x[p]&y[p])^(x[q]&y[p])^(x[p]&y[q])^bit(&tapes[p],n)^bit(&tapes[q],n);
                    put(&mut views[p].log,n,v); v
                }); n+=1; result
            }
        };
        values.push(value);
    }
    for (i,&wire) in c.outputs.iter().enumerate() {for p in 0..3 {put(&mut views[p].output,i,values[wire][p]);}}
}
fn blank(c:&Circuit) -> [View;3] {
    std::array::from_fn(|_| View{input:vec![0;64],log:vec![0;c.log_bytes()],..View::default()})
}
fn prefix(c:&Circuit, statement:&Digest) -> Vec<u8> {
    [b"Sitoshi/HMAC512/adders/MITH/v1".as_slice(), &[c.csa as u8], &(ROUNDS as u32).to_le_bytes(), &(c.ands as u64).to_le_bytes(), statement].concat()
}
fn absorb(transcript:&mut Vec<u8>, commits:&[Digest;3], v:&[View;3]) {
    for p in 0..3 {transcript.extend(commits[p]);transcript.extend(v[p].output);}
}
fn prove(c:&Circuit, witness:&[u8], statement:&Digest) -> Vec<u8> {
    assert_eq!(witness.len(),64);
    let mut rng=File::open("/dev/urandom").unwrap(); let mut records=Vec::new();
    let mut transcript=prefix(c,statement);
    for _ in 0..ROUNDS {
        let mut v=blank(c);
        for party in &mut v {rng.read_exact(&mut party.seed).unwrap();}
        rng.read_exact(&mut v[0].input).unwrap(); rng.read_exact(&mut v[1].input).unwrap();
        for i in 0..64 {v[2].input[i]=witness[i]^v[0].input[i]^v[1].input[i];}
        evaluate(c,&mut v,None);
        for i in 0..32 {assert_eq!(v[0].output[i]^v[1].output[i]^v[2].output[i],statement[i],"HMAC reference mismatch");}
        let commits=std::array::from_fn(|p| commitment(&v[p]));
        absorb(&mut transcript,&commits,&v); records.push((v,commits));
    }
    let root=hash(&transcript); let mut proof=root.to_vec();
    for ((v,commits),p) in records.iter().zip(challenges(&root)) {
        let q=(p+1)%3; proof.extend(commits[(p+2)%3]);
        for j in [p,q] {proof.extend(v[j].seed);proof.extend(&v[j].input);}
        proof.extend(&v[q].log);
    }
    proof
}
fn verify(c:&Circuit, statement:&Digest, proof:&[u8]) -> bool {
    let width=32+2*(32+64)+c.log_bytes();
    if proof.len()!=32+ROUNDS*width {return false;}
    let root:Digest=proof[..32].try_into().unwrap(); let mut transcript=prefix(c,statement);
    for (row,p) in proof[32..].chunks_exact(width).zip(challenges(&root)) {
        let q=(p+1)%3; let hidden=(p+2)%3; let mut v=blank(c); let mut commits=[[0;32];3];
        commits[hidden].copy_from_slice(&row[..32]);
        let mut cursor=32;
        for j in [p,q] {
            v[j].seed.copy_from_slice(&row[cursor..cursor+32]);cursor+=32;
            v[j].input.copy_from_slice(&row[cursor..cursor+64]);cursor+=64;
        }
        v[q].log.copy_from_slice(&row[cursor..]);
        if c.ands%8!=0 && v[q].log.last().unwrap()>>(c.ands%8)!=0 {return false;}
        evaluate(c,&mut v,Some(p));
        commits[p]=commitment(&v[p]); commits[q]=commitment(&v[q]);
        for i in 0..32 {v[hidden].output[i]=statement[i]^v[p].output[i]^v[q].output[i];}
        absorb(&mut transcript,&commits,&v);
    }
    hash(&transcript)==root
}
fn main() {
    let a:Vec<String>=env::args().collect();
    let c=Circuit::build(match a[2].as_str() {"ripple"=>false,"carry_save"=>true,_=>panic!("unknown circuit")});
    let statement:Digest=fs::read(&a[3]).unwrap().try_into().unwrap();
    match a[1].as_str() {
        "prove"=>{
            let witness=fs::read(&a[5]).unwrap(); let start=Instant::now();
            let proof=prove(&c,&witness,&statement); let ns=start.elapsed().as_nanos();
            fs::write(&a[4],&proof).unwrap();
            println!("{} {} {} {}",c.ands,c.gates.len(),proof.len(),ns);
        },
        "verify"=>{
            let proof=fs::read(&a[4]).unwrap(); let start=Instant::now(); let valid=verify(&c,&statement,&proof);
            println!("{}",start.elapsed().as_nanos()); if !valid {std::process::exit(1);}
        },_=>panic!("unknown operation")
    }
}
'''


def check(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def measure(work):
    source = work / 'bench.rs'
    binary = work / 'bench'
    source.write_text(RUST, encoding='utf-8')
    subprocess.run(['rustc', '--edition=2021', '-O', '-Dwarnings', source, '-o', binary], check=True)
    seed = hashlib.sha512(b'Sitoshi public carry-save comparison fixture v1').digest()
    chain = hmac.digest(b'Bitcoin seed', seed, 'sha512')[32:]
    witness = work / 'seed'
    public = work / 'chain'
    wrong = work / 'other-chain'
    witness.write_bytes(seed)
    public.write_bytes(chain)
    wrong.write_bytes(bytes([chain[0] ^ 1]) + chain[1:])
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    profiles = {}
    for name in ('ripple', 'carry_save'):
        path = work / name
        args = [binary, 'prove', name, public, path, witness]
        counts = subprocess.check_output(args, text=True).split()
        ands, gates, reported_size, prove_ns = map(int, counts)
        proof = path.read_bytes()
        log_bytes = (ands + 7) // 8
        check(reported_size == len(proof) == 32 + 219 * (224 + log_bytes), 'proof framing mismatch')
        profiles[name] = dict(and_gates=ands, live_wires=gates, opened_neighbor_log_bytes=log_bytes,
                              proof_bytes=len(proof), under_30000_bytes=len(proof) < 30000,
                              proof_sha256=hashlib.sha256(proof).hexdigest(), prove_ns=prove_ns,
                              verify_ns=[], negative_controls=[])
    witness.unlink()
    for order in [('ripple', 'carry_save'), ('carry_save', 'ripple'), ('ripple', 'carry_save')]:
        for name in order:
            ns = subprocess.check_output([binary, 'verify', name, public, work / name], text=True)
            profiles[name]['verify_ns'].append(int(ns))
    for name, row in profiles.items():
        proof = (work / name).read_bytes()
        # First disclosed input starts after the root, hidden commitment and first tape seed.
        changed = bytearray(proof)
        changed[96] ^= 1
        for label, statement, data in [('wrong_statement', wrong, proof), ('changed_input_share', public, changed),
                                       ('truncated', public, proof[:-1]), ('trailing_byte', public, proof + b'\0')]:
            path = work / 'negative-proof'
            path.write_bytes(data)
            run = subprocess.run([binary, 'verify', name, statement, path], capture_output=True, text=True)
            check(run.returncode == 1 and run.stdout.strip().isdigit(), f'{name}: {label} failed rejection check')
            row['negative_controls'].append(label)
        row['median_verify_ns'] = statistics.median(row['verify_ns'])
    baseline, candidate = profiles['ripple'], profiles['carry_save']
    return dict(status='PASS', fixture='public synthetic 64-byte seed', chain_code_hex=chain.hex(),
                repetitions=219, logical_cpu=cpu, machine=platform.machine(),
                rustc=subprocess.check_output(['rustc', '--version'], text=True).strip(),
                native_source_sha256=hashlib.sha256(RUST.encode()).hexdigest(), profiles=profiles,
                proof_bytes_saved_by_carry_save=baseline['proof_bytes'] - candidate['proof_bytes'],
                median_verify_ns_saved_by_carry_save=baseline['median_verify_ns'] - candidate['median_verify_ns'],
                scope='Both circuits fold constants and prune unused wires. Times exclude circuit construction, process launch and file I/O. Proof generation includes fresh randomness. The common transcript format differs from Turn 1003. Master chain code only. Output ownership, scalar validity and QROM security remain open.')


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-hd-csa-') as scratch:
        result = measure(Path(scratch))
    dest = Path(__file__).resolve().parents[2] / 'benchmarks' / 'hd_master_carry_save_proof.json'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=dest.parent, delete=False) as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, dest)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
