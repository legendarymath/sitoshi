"""Serialize and independently replay a public SHA-512 schedule argument.

Run from any directory with python3. Requires Linux, rustc and libcrypto.
Only disposable public fixtures are supported. This experimental transcript has
no hiding and no assigned security level. Its byte counts cover a component of
SR-1, not a seed proof. All native code is built offline with the system rustc.
"""
import hashlib
import json
import os
import platform
import shutil
import statistics
import struct
import subprocess
import sys
import tempfile
from pathlib import Path


RUST = r'''
use std::collections::{BTreeMap, BTreeSet};
use std::convert::{TryFrom, TryInto};
use std::{env, fs};

// Goldilocks field, 128 trace rows, 4096 evaluation points on a disjoint coset.
// One row holds a schedule word in bits and two two-bit radix-2^32 carries.
type F = u64;
type Hash = [u8; 32];
type RowMap = BTreeMap<usize, Vec<F>>;
const P: F = 18446744069414584321;
const H: usize = 128;
const N: usize = 4096;
const WIDTH: usize = 68;
const QUERIES: usize = 32;
const LAYERS: usize = 4;
const REM: usize = 32;
const G: F = 7;
const MASK: u64 = 0xffffffff;

fn add(a:F,b:F)->F { let (s,c)=a.overflowing_add(b); if c || s>=P {s.wrapping_sub(P)} else {s} }
fn sub(a:F,b:F)->F { if a>=b {a-b} else {P-(b-a)} }
fn mul(a:F,b:F)->F { ((a as u128*b as u128)%P as u128) as F }
fn pow(mut a:F,mut n:u64)->F { let mut r=1; while n!=0 { if n&1!=0 {r=mul(r,a)} a=mul(a,a); n>>=1; } r }
fn inv(a:F)->F { assert_ne!(a,0); pow(a,P-2) }
fn root(n:usize)->F { pow(G,(P-1)/n as u64) }
fn eval(c:&[F],x:F)->F { c.iter().rev().fold(0,|v,&a|add(mul(v,x),a)) }
fn bytes(v:&[F])->Vec<u8> { v.iter().flat_map(|x|x.to_le_bytes()).collect() }

#[link(name="crypto")]
extern "C" { fn SHA256(data:*const u8,len:usize,out:*mut u8)->*mut u8; }
fn hash(data:&[u8])->Hash { let mut h=[0;32]; unsafe { SHA256(data.as_ptr(),data.len(),h.as_mut_ptr()); } h }
fn tagged(tag:u8,parts:&[&[u8]])->Hash {
    let mut b=vec![tag]; for p in parts { b.extend_from_slice(p); } hash(&b)
}
fn leaf(row:&[F])->Hash { tagged(0,&[&bytes(row)]) }
fn node(a:&Hash,b:&Hash)->Hash { tagged(1,&[a,b]) }
struct Coins(Hash);
impl Coins {
    fn new(public:&[F])->Self { Self(tagged(2,&[b"Sitoshi/SR1/public-schedule-FRI/v1",&bytes(public)])) }
    fn absorb(&mut self,data:&[u8]) { self.0=tagged(3,&[&self.0,data]); }
    fn field(&mut self)->F { loop { self.0=tagged(4,&[&self.0]); let x=F::from_le_bytes(self.0[..8].try_into().unwrap()); if x<P {return x} } }
    fn queries(&mut self)->BTreeSet<usize> { let mut q=BTreeSet::new(); while q.len()<QUERIES {q.insert((self.field()%N as u64) as usize);} q }
}

fn fft(v:&mut [F],reverse:bool) {
    let n=v.len(); let mut j=0;
    for i in 1..n { let mut bit=n/2; while j&bit!=0 {j^=bit; bit>>=1;} j^=bit; if i<j {v.swap(i,j);} }
    let mut size=2; while size<=n {
        let w=if reverse {inv(root(size))} else {root(size)};
        for chunk in v.chunks_exact_mut(size) { let mut k=1; for i in 0..size/2 {
            let a=chunk[i]; let b=mul(k,chunk[i+size/2]); chunk[i]=add(a,b); chunk[i+size/2]=sub(a,b); k=mul(k,w);
        } } size*=2;
    }
    if reverse { let scale=inv(n as F); for a in v {*a=mul(*a,scale);} }
}
fn extend(trace:&[Vec<F>])->Vec<Vec<F>> {
    let mut out=vec![vec![0;WIDTH];N];
    for col in 0..WIDTH { let mut c:Vec<F>=trace.iter().map(|r|r[col]).collect(); fft(&mut c,true);
        let mut scale=1; for a in &mut c {*a=mul(*a,scale); scale=mul(scale,G);} c.resize(N,0); fft(&mut c,false);
        for (row,value) in out.iter_mut().zip(c) {row[col]=value;}
    } out
}
fn trace(public:&[F])->Vec<Vec<F>> {
    let mut words=[0u64;80]; words[..16].copy_from_slice(&public[..16]); let mut rows=vec![vec![0;WIDTH];H];
    for t in 0..80 { if t>=16 {
        let a=words[t-15]; let b=words[t-2];
        let terms=[words[t-16],a.rotate_right(1)^a.rotate_right(8)^(a>>7),words[t-7],b.rotate_right(19)^b.rotate_right(61)^(b>>6)];
        let lo=terms.iter().map(|x|x&MASK).sum::<u64>(); let hi=terms.iter().map(|x|x>>32).sum::<u64>()+(lo>>32);
        words[t]=((hi&MASK)<<32)|(lo&MASK); for (j,c) in [lo>>32,hi>>32].iter().enumerate() {rows[t][64+2*j]=c&1; rows[t][65+2*j]=c>>1;}
    } for i in 0..64 {rows[t][i]=(words[t]>>i)&1;} }
    assert_eq!(&words[64..],&public[16..]); rows
}

struct Tree { rows:Vec<Vec<F>>, levels:Vec<Vec<Hash>> }
impl Tree {
    fn new(rows:Vec<Vec<F>>)->Self { let mut levels=vec![rows.iter().map(|r|leaf(r)).collect::<Vec<_>>()];
        while levels.last().unwrap().len()>1 { let next=levels.last().unwrap().chunks_exact(2).map(|p|node(&p[0],&p[1])).collect(); levels.push(next); }
        Self{rows,levels}
    }
    fn top(&self)->Hash {self.levels.last().unwrap()[0]}
    fn open(&self,ids:&BTreeSet<usize>,shared:bool,out:&mut Vec<u8>) {
        for &i in ids {out.extend(bytes(&self.rows[i]));}
        if !shared { for &i in ids {let mut j=i; for level in &self.levels[..self.levels.len()-1] {out.extend(level[j^1]); j/=2;}} return; }
        let mut current=ids.clone(); for level in &self.levels[..self.levels.len()-1] {
            for &i in &current {if !current.contains(&(i^1)) {out.extend(level[i^1]);}}
            current=current.iter().map(|i|i/2).collect();
        }
    }
}
struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self,n:usize)->Result<&'a [u8],String> {if self.0.len()<n {return Err("truncated".into())} let (a,b)=self.0.split_at(n); self.0=b; Ok(a)}
    fn hash(&mut self)->Result<Hash,String> {Ok(self.take(32)?.try_into().unwrap())}
    fn field(&mut self)->Result<F,String> {let x=F::from_le_bytes(self.take(8)?.try_into().unwrap()); if x>=P {Err("noncanonical field".into())} else {Ok(x)}}
}
fn read_open(rd:&mut Reader,ids:&BTreeSet<usize>,n:usize,width:usize,shared:bool,want:Hash)->Result<RowMap,String> {
    let mut rows=RowMap::new(); let mut known=BTreeMap::new(); for &i in ids {let r=(0..width).map(|_|rd.field()).collect::<Result<Vec<_>,_>>()?; known.insert(i,leaf(&r)); rows.insert(i,r);}
    if !shared {for (&i,&start) in &known {let mut j=i; let mut v=start; for _ in 0..n.trailing_zeros() {let s=rd.hash()?; v=if j%2==0 {node(&v,&s)} else {node(&s,&v)}; j/=2;} if v!=want {return Err("individual path".into())}}}
    else {for _ in 0..n.trailing_zeros() {let indices:Vec<_>=known.keys().copied().collect(); for &i in &indices {if !known.contains_key(&(i^1)) {known.insert(i^1,rd.hash()?);}}
        let mut next=BTreeMap::new(); for (&i,a) in &known {if i%2==0 {next.insert(i/2,node(a,&known[&(i+1)]));}} known=next;
    } if known.get(&0)!=Some(&want) {return Err("shared path".into())}}
    Ok(rows)
}

// Interpolate public boundary limbs in Newton form. Public words are u64
// strings, split into limbs before entering the field to avoid modular aliases.
struct Air {active:Vec<F>, boundary:Vec<F>, polys:[Vec<F>;2], alpha:Vec<F>}
impl Air {
    fn new(public:&[F],coins:&mut Coins)->Self {
        let at=|i:usize|pow(root(H),i as u64); let active=(16..80).map(at).collect(); let boundary:Vec<F>=(0..16).chain(64..80).map(at).collect();
        let mut polys=[vec![],vec![]]; for (limb,p) in polys.iter_mut().enumerate() { *p=public.iter().map(|x|(x>>(32*limb))&MASK).collect();
            for k in 1..p.len() {for j in (k..p.len()).rev() {p[j]=mul(sub(p[j],p[j-1]),inv(sub(boundary[j],boundary[j-k])));}}
        } let alpha=(0..2*WIDTH+4).map(|_|coins.field()).collect(); Self{active,boundary,polys,alpha}
    }
    fn boundary_at(&self,l:usize,x:F)->F {let p=&self.polys[l]; let mut y=*p.last().unwrap(); for j in (0..p.len()-1).rev() {y=add(p[j],mul(sub(x,self.boundary[j]),y));} y}
    fn composition(&self,x:F,r:[&[F];5])->F {
        let current=r[0]; let mut linear=0; let mut boolean=0;
        for j in 0..WIDTH {linear=add(linear,mul(self.alpha[j],current[j])); boolean=add(boolean,mul(self.alpha[WIDTH+j],mul(current[j],sub(current[j],1))));}
        let vanish=|points:&[F]|points.iter().fold(1,|v,&p|mul(v,sub(x,p)));
        let mut recurrence=0; let mut boundary=0; let mut carry_in=0;
        for l in 0..2 {let mut output=0; let mut sum=0; for j in (0..32).rev() {let i=j+32*l;
            let s0=sigma(r[3],i,1,8,7); let s1=sigma(r[1],i,19,61,6);
            let terms=add(add(s0,s1),add(r[2][i],r[4][i])); sum=add(add(sum,sum),terms); output=add(add(output,output),current[i]);
        } let carry=add(current[64+2*l],mul(2,current[65+2*l]));
        let identity=sub(add(sum,carry_in),add(output,mul(1<<32,carry))); carry_in=carry;
        recurrence=add(recurrence,mul(self.alpha[2*WIDTH+l],identity)); boundary=add(boundary,mul(self.alpha[2*WIDTH+2+l],sub(output,self.boundary_at(l,x)))); }
        // Trace, Boolean quotient, schedule quotient and boundary quotient
        // have respective degree bounds 127, 126, 317 and 95. Align to 511.
        add(add(mul(pow(x,384),linear),mul(mul(pow(x,385),boolean),inv(sub(pow(x,H as u64),1)))),
            add(mul(mul(pow(x,194),recurrence),inv(vanish(&self.active))),mul(mul(pow(x,416),boundary),inv(vanish(&self.boundary)))))
    }
}
fn xor(a:F,b:F)->F {sub(add(a,b),mul(2,mul(a,b)))}
fn sigma(w:&[F],i:usize,a:usize,b:usize,s:usize)->F {xor(xor(w[(i+a)%64],w[(i+b)%64]),if i+s<64 {w[i+s]} else {0})}
fn neighbors(i:usize)->[usize;5] {[0,2,7,15,16].map(|lag|(i+N-lag*(N/H))%N)}
fn trace_ids(q:&BTreeSet<usize>)->BTreeSet<usize> {q.iter().flat_map(|&i|neighbors(i)).collect()}
fn pair_ids(q:&BTreeSet<usize>,n:usize)->BTreeSet<usize> {q.iter().flat_map(|i|{let j=i%(n/2); [j,j+n/2]}).collect()}
fn fold(a:F,b:F,beta:F,x_inv:F)->F {mul((P/2)+1,add(add(a,b),mul(beta,mul(sub(a,b),x_inv))))}

struct ProofData {trace:Tree, fri:Vec<Tree>, rem:Vec<F>, queries:BTreeSet<usize>}
impl ProofData {
    fn build(public:&[F])->Self {
        let trace=Tree::new(extend(&trace(public))); let mut coins=Coins::new(public); coins.absorb(&trace.top()); let air=Air::new(public,&mut coins);
        let mut x=G; let mut values=Vec::with_capacity(N); for i in 0..N {values.push(air.composition(x,neighbors(i).map(|j|trace.rows[j].as_slice()))); x=mul(x,root_step());}
        let mut offset=G; let mut fri=Vec::new(); for _ in 0..LAYERS {let n=values.len(); let tree=Tree::new(values.iter().map(|v|vec![*v]).collect()); coins.absorb(&tree.top()); let beta=coins.field();
            let step=inv(root(n)); let mut ix=inv(offset); let mut next=Vec::with_capacity(n/2); for i in 0..n/2 {next.push(fold(values[i],values[i+n/2],beta,ix)); ix=mul(ix,step);} values=next; offset=mul(offset,offset); fri.push(tree);
        } fft(&mut values,true); assert!(values[REM..].iter().all(|&v|v==0),"composition exceeded declared degree"); values.truncate(REM);
        let mut scale=1; let step=inv(offset); for c in &mut values {*c=mul(*c,scale); scale=mul(scale,step);} coins.absorb(&bytes(&values)); let queries=coins.queries(); Self{trace,fri,rem:values,queries}
    }
    fn encode(&self,shared:bool)->(Vec<u8>,Vec<usize>) {let mut out=b"SSF1".to_vec(); out.push(shared as u8); out.extend(self.trace.top()); for t in &self.fri {out.extend(t.top());} out.extend(bytes(&self.rem)); let mut lengths=vec![out.len()];
        let mut pos=out.len(); self.trace.open(&trace_ids(&self.queries),shared,&mut out); lengths.push(out.len()-pos);
        for t in &self.fri {pos=out.len(); t.open(&pair_ids(&self.queries,t.rows.len()),shared,&mut out); lengths.push(out.len()-pos);} (out,lengths)
    }
}
fn root_step()->F {root(N)}
fn verify(public:&[F],wire:&[u8])->Result<(),String> {
    let mut rd=Reader(wire); if rd.take(4)?!=b"SSF1" {return Err("magic".into())} let shared=match rd.take(1)?[0] {0=>false,1=>true,_=>return Err("encoding".into())};
    let mut coins=Coins::new(public); let trace_root=rd.hash()?; coins.absorb(&trace_root); let air=Air::new(public,&mut coins); let mut roots=vec![]; let mut challenges=vec![];
    for _ in 0..LAYERS {let h=rd.hash()?; coins.absorb(&h); roots.push(h); challenges.push(coins.field());}
    let rem=(0..REM).map(|_|rd.field()).collect::<Result<Vec<_>,_>>()?; coins.absorb(&bytes(&rem)); let q=coins.queries(); let rows=read_open(&mut rd,&trace_ids(&q),N,WIDTH,shared,trace_root)?;
    let mut fri=vec![]; for (l,h) in roots.into_iter().enumerate() {let n=N>>l; fri.push(read_open(&mut rd,&pair_ids(&q,n),n,1,shared,h)?);} if !rd.0.is_empty() {return Err("trailing data".into())}
    for i in q {let mut x=mul(G,pow(root(N),i as u64)); let mut want=air.composition(x,neighbors(i).map(|j|rows[&j].as_slice())); let mut j=i;
        for l in 0..LAYERS {let n=N>>l; if fri[l][&j][0]!=want {return Err("FRI value".into())} let base=j%(n/2); let left_x=if j==base {x} else {sub(0,x)};
            want=fold(fri[l][&base][0],fri[l][&(base+n/2)][0],challenges[l],inv(left_x)); j=base; x=mul(x,x);
        } if eval(&rem,x)!=want {return Err("FRI remainder".into())}
    } Ok(())
}
#[repr(C)] struct Timespec {sec:std::os::raw::c_long,nsec:std::os::raw::c_long}
extern "C" {fn clock_gettime(clock:i32,value:*mut Timespec)->i32;}
fn cpu_ns()->u64 {let mut t=Timespec{sec:0,nsec:0}; assert_eq!(unsafe{clock_gettime(3,&mut t)},0); u64::try_from(t.sec).unwrap()*1_000_000_000+t.nsec as u64}
fn main() {
    let args:Vec<_>=env::args().collect(); let raw=fs::read(&args[2]).unwrap(); assert_eq!(raw.len(),256); let public:Vec<_>=raw.chunks_exact(8).map(|s|F::from_le_bytes(s.try_into().unwrap())).collect();
    if args[1]=="prove" {let data=ProofData::build(&public); for (p,shared) in [false,true].iter().enumerate() {let (wire,lens)=data.encode(*shared); fs::write(&args[3+p],wire).unwrap(); println!("{:?}",lens);} }
    else if args[1]=="verify" {let wire=fs::read(&args[3]).unwrap(); let t=cpu_ns(); let checked=verify(&public,&wire); let elapsed=cpu_ns()-t; match checked {Ok(())=>println!("{}",elapsed),Err(e)=>{eprintln!("{}",e);std::process::exit(2);}}} else {std::process::exit(1);}
}
'''


def public_input(panel):
    seed = hashlib.sha512(f'Sitoshi public SR1 schedule fixture {panel}'.encode()).digest()
    # The HMAC ipad block has already consumed 128 bytes before this block.
    block = seed + b'\x80' + bytes(47) + (1536).to_bytes(16, 'big')
    initial = list(struct.unpack('>16Q', block))
    words = initial.copy()
    mask = (1 << 64) - 1

    def rotate(word, n):
        return ((word >> n) | (word << (64 - n))) & mask

    for t in range(16, 80):
        a, b = words[t - 15], words[t - 2]
        small0 = rotate(a, 1) ^ rotate(a, 8) ^ (a >> 7)
        small1 = rotate(b, 19) ^ rotate(b, 61) ^ (b >> 6)
        words.append((words[t - 16] + small0 + words[t - 7] + small1) & mask)
    return struct.pack('<32Q', *initial, *words[-16:])


def run_panel(binary, directory, index):
    public = directory / 'public.bin'
    public.write_bytes(public_input(index))
    proofs = [directory / 'paths.bin', directory / 'shared.bin']
    result = subprocess.check_output([binary, 'prove', public, *proofs], text=True)
    sections = [json.loads(line) for line in result.splitlines()]
    wires = [p.read_bytes() for p in proofs]
    if len(sections) != 2 or any(len(row) != 6 for row in sections):
        raise ValueError('unexpected section inventory')
    if any(sum(row) != len(w) for row, w in zip(sections, wires)):
        raise ValueError('serialized section accounting')
    if wires[0][5:sections[0][0]] != wires[1][5:sections[1][0]]:
        raise ValueError('transcript roots or final polynomial differ')
    if len(wires[1]) >= len(wires[0]):
        raise ValueError('shared authentication did not save bytes')
    samples = []
    for trial in range(8):
        order = [0, 1] if trial % 2 == 0 else [1, 0]
        times = [None, None]
        for mode in order:
            times[mode] = int(subprocess.check_output([binary, 'verify', public, proofs[mode]], text=True))
            if times[mode] <= 0:
                raise ValueError('thread CPU clock')
        samples.append({'first': ['individual', 'shared'][order[0]], 'individual_ns': times[0], 'shared_ns': times[1]})

    def rejected(statement, wire):
        bad = directory / 'test.bin'
        bad.write_bytes(wire)
        proc = subprocess.run([binary, 'verify', statement, bad], capture_output=True)
        if proc.returncode != 2:
            raise ValueError(f'expected clean verification failure, got {proc.returncode}')

    changed = directory / 'changed.bin'
    changed_bytes = bytearray(public.read_bytes())
    changed_bytes[-1] ^= 1
    changed.write_bytes(changed_bytes)
    for row, wire in zip(sections, wires):
        rejected(changed, wire)
        rejected(public, wire[:-1])
        rejected(public, wire + b'\x00')
        offsets = [5, 5 + 32, 5 + 5 * 32, row[0], sum(row[:2]), len(wire) - 1]
        for offset in offsets:
            altered = bytearray(wire)
            altered[offset] ^= 1
            rejected(public, altered)
        altered = bytearray(wire)
        altered[row[0]:row[0] + 8] = (18446744069414584321).to_bytes(8, 'little')
        rejected(public, altered)
    return {'fixture': index, 'statement_sha256': hashlib.sha256(public.read_bytes()).hexdigest(),
            'individual_bytes': len(wires[0]), 'shared_bytes': len(wires[1]),
            'saved_bytes': len(wires[0]) - len(wires[1]), 'individual_sections': sections[0],
            'shared_sections': sections[1], 'wire_sha256': [hashlib.sha256(w).hexdigest() for w in wires],
            'negative_checks_per_encoding': 10, 'paired_thread_cpu': samples,
            'median_shared_over_individual_cpu': statistics.median(s['shared_ns'] / s['individual_ns'] for s in samples)}


def main():
    project = Path(__file__).resolve().parents[2]
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    compiler = shutil.which('rustc')
    if not compiler:
        raise RuntimeError('rustc missing')
    flags = ['--edition=2021', '-C', 'opt-level=3']
    with tempfile.TemporaryDirectory(prefix='sr1-schedule-fri-') as tmp:
        work = Path(tmp)
        source = work / 'schedule.rs'
        binary = work / 'schedule'
        source.write_text(RUST, encoding='utf-8')
        subprocess.run([compiler, *flags, source, '-o', binary], check=True)
        panels = [run_panel(binary, work, i) for i in range(3)]
    dataset = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
               'scope': 'Public SHA-512 message-schedule relation for one BIP-32 master inner-HMAC block. Experimental unblinded FRI protocol. No claimed security level, seed recovery or ownership proof.',
               'field': '18446744069414584321', 'trace_rows': 128, 'trace_columns': 68,
               'evaluation_points': 4096, 'composition_degree_bound_inclusive': 511,
               'queries': 32, 'folds': 4, 'final_coefficients': 32,
               'section_order': ['header_roots_remainder', 'trace', 'fri0', 'fri1', 'fri2', 'fri3'],
               'timing': 'Fresh verifier process per observation. CLOCK_THREAD_CPUTIME_ID around parsing, transcript reconstruction, Merkle and field verification. Excludes process startup and file I/O.',
               'cpu_affinity': [core], 'platform': platform.platform(), 'rustc': subprocess.check_output([compiler, '-Vv'], text=True).strip(),
               'compiler_flags': flags, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'panels': panels}
    dest = project / 'benchmarks' / 'sr1_schedule_fri_wire.json'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=dest.parent, prefix='.sr1-schedule-', delete=False) as out:
        tmp_path = Path(out.name)
        json.dump(dataset, out, indent=2, allow_nan=False)
        out.write('\n')
    try:
        tmp_path.replace(dest)
    finally:
        tmp_path.unlink(missing_ok=True)
    print(json.dumps(dataset, allow_nan=False), flush=True)


if __name__ == '__main__':
    main()
