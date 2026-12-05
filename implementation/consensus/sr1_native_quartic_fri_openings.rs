//! Native radix-4 low-degree component benchmark for SR-1. Public synthetic coefficients.
//! The prover folds coefficients. The verifier folds authenticated evaluations by inverse DFT.
//! Each encoding commits to exactly the same leaves. The local transcript uses SHA-256.
//! This experiment implements the R7.5 fold-field predicate, not a complete SR-1 transcript.
use std::collections::{BTreeMap, BTreeSet};
use std::convert::TryInto;
use std::time::Instant;

type Digest = [u8; 32];
type ResultT<T> = Result<T, &'static str>;
const P: u64 = 2013265921;
const GENERATOR: u64 = 31;
const QUERIES: usize = 68;
const TERMINAL: usize = 16;
#[link(name = "crypto")]
extern "C" { fn SHA256(data: *const u8, len: usize, out: *mut u8) -> *mut u8; }
fn hash(data: &[u8]) -> Digest {
    let mut out = [0; 32];
    // All buffers stay live for the synchronous one-shot call, including the caller-owned output.
    let ptr = unsafe { SHA256(data.as_ptr(), data.len(), out.as_mut_ptr()) };
    assert_eq!(ptr, out.as_mut_ptr());
    out
}
fn mul(a: u64, b: u64) -> u64 { a*b % P }
fn pow(mut a: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e > 0 { if e & 1 != 0 { r = mul(r,a); } a = mul(a,a); e >>= 1; }
    r
}
fn omega(n: usize) -> u64 { pow(GENERATOR, (P-1)/n as u64) }
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct E([u32; 4]);
impl E {
    fn base(v: u64) -> Self { Self([v as u32,0,0,0]) }
    fn add(self, b: Self) -> Self {
        let mut r = self;
        for i in 0..4 { r.0[i] = ((self.0[i] as u64 + b.0[i] as u64) % P) as u32; } r
    }
    fn sub(self, b: Self) -> Self {
        let mut r = self;
        for i in 0..4 { r.0[i] = ((self.0[i] as u64 + P - b.0[i] as u64) % P) as u32; } r
    }
    fn scale(self, t: u64) -> Self {
        let mut r = self;
        for x in &mut r.0 { *x = mul(*x as u64,t) as u32; } r
    }
    fn times(self, b: Self) -> Self {
        let mut c = [0u128; 7];
        for i in 0..4 { for j in 0..4 { c[i+j] += self.0[i] as u128 * b.0[j] as u128; } }
        for i in 4..7 { c[i-4] += 11*c[i]; }
        let mut out = [0; 4];
        for i in 0..4 { out[i] = (c[i] % P as u128) as u32; } Self(out)
    }
    fn write(self, out: &mut Vec<u8>, base_only: bool) {
        if base_only { assert_eq!(&self.0[1..], &[0,0,0]); }
        for x in &self.0[..if base_only {1} else {4}] { out.extend_from_slice(&x.to_le_bytes()); }
    }
}
fn eval(coeff: &[E], x: E) -> E {
    coeff.iter().rev().fold(E::default(), |acc, &v| acc.times(x).add(v))
}
fn coset_fft(coeff: &[E], n: usize, shift: u64) -> Vec<E> {
    let mut a = vec![E::default(); n];
    let mut s = 1;
    for (i,&v) in coeff.iter().enumerate() { a[i] = v.scale(s); s = mul(s,shift); }
    let mut j = 0;
    for i in 1..n {
        let mut bit = n/2;
        while j & bit != 0 { j ^= bit; bit >>= 1; } j ^= bit;
        if i < j { a.swap(i,j); }
    }
    let mut width = 2;
    while width <= n {
        let step = omega(width);
        for block in a.chunks_exact_mut(width) {
            let mut w = 1;
            for k in 0..width/2 {
                let lo = block[k]; let hi = block[k+width/2].scale(w);
                block[k] = lo.add(hi); block[k+width/2] = lo.sub(hi); w = mul(w,step);
            }
        } width *= 2;
    } a
}
fn leaf(round: usize, row: &[E;4]) -> Digest {
    let mut data = Vec::with_capacity(66); data.extend([0,round as u8]);
    for &v in row { v.write(&mut data,round == 0); } hash(&data)
}
fn parent(left: &Digest, right: &Digest) -> Digest {
    let mut data = [1;65]; data[1..33].copy_from_slice(left); data[33..].copy_from_slice(right); hash(&data)
}
struct Layer { rows: Vec<[E;4]>, tree: Vec<Vec<Digest>> }
impl Layer {
    fn new(coeff: &[E], n: usize, shift: u64, round: usize) -> Self {
        let values = coset_fft(coeff,n,shift); let m = n/4;
        let rows: Vec<_> = (0..m).map(|i| [values[i],values[i+m],values[i+2*m],values[i+3*m]]).collect();
        let mut tree = vec![rows.iter().map(|r| leaf(round,r)).collect::<Vec<_>>()];
        while tree.last().unwrap().len() > 1 {
            let next = tree.last().unwrap().chunks_exact(2).map(|p| parent(&p[0],&p[1])).collect(); tree.push(next);
        } Self { rows,tree }
    }
    fn root(&self) -> Digest { self.tree.last().unwrap()[0] }
}
fn initial(n: usize, context: &[u8]) -> Digest {
    let mut s = b'S'.to_le_bytes().to_vec(); s.extend_from_slice(b"R1/native-fri-openings/v1");
    for k in [n,n/16,QUERIES,TERMINAL] { s.extend_from_slice(&(k as u64).to_le_bytes()); }
    s.extend_from_slice(context); hash(&s)
}
fn absorb(state: Digest, root: Digest) -> Digest {
    let mut data = [2;65]; data[1..33].copy_from_slice(&state); data[33..].copy_from_slice(&root); hash(&data)
}
fn draw(tag: u8, state: Digest, counter: u32) -> Digest {
    let mut data = [tag;37]; data[1..33].copy_from_slice(&state); data[33..].copy_from_slice(&counter.to_le_bytes()); hash(&data)
}
fn beta(state: Digest) -> ResultT<E> {
    let limit = u64::MAX - u64::MAX % P;
    for counter in 0..256 {
        let h = draw(3,state,counter); let mut v = [0;4]; let mut ok = true;
        for (i,w) in h.chunks_exact(8).enumerate() {
            let x = u64::from_le_bytes(w.try_into().unwrap()); ok &= x < limit; v[i] = (x % P) as u32;
        }
        if ok && (v[1] != 0 || v[3] != 0) { return Ok(E(v)); }
    } Err("fold sampler exhausted")
}
fn query_indices(state: Digest, terminal: &[E], m: usize) -> ResultT<BTreeSet<usize>> {
    let mut data = vec![4]; data.extend(state); for &v in terminal { v.write(&mut data,false); }
    let seed = hash(&data); let mut ids = BTreeSet::new();
    for counter in 0..4096 {
        let h = draw(5,seed,counter); let w = u64::from_le_bytes(h[..8].try_into().unwrap());
        ids.insert((w & (m as u64-1)) as usize); if ids.len() == QUERIES { return Ok(ids); }
    } Err("query sampler exhausted")
}
struct Instance { layers: Vec<Layer>, terminal: Vec<E>, queries: BTreeSet<usize> }
fn build(n: usize, context: &[u8]) -> Instance {
    let mut coeff: Vec<E> = (0..n/16).map(|i| {
        let h = draw(6,initial(n,context),i as u32);
        E::base(u64::from_le_bytes(h[..8].try_into().unwrap()) % P)
    }).collect();
    assert_ne!(coeff.last(),Some(&E::default()));
    let mut len = n; let mut shift = GENERATOR; let mut state = initial(n,context); let mut layers = Vec::new();
    while coeff.len() > TERMINAL {
        let layer = Layer::new(&coeff,len,shift,layers.len()); state = absorb(state,layer.root());
        let challenge = beta(state).unwrap(); coeff = coeff.chunks_exact(4).map(|c| eval(c,challenge)).collect();
        layers.push(layer); len /= 4; shift = pow(shift,4);
    }
    let queries = query_indices(state,&coeff,n/4).unwrap(); Instance { layers,terminal:coeff,queries }
}
// The full format sends all four coordinates per field element. Mixed packs layer zero.
// Reuse also elides individual later values already derived from the previous layer.
fn encode(inst: &Instance, mode: u8) -> (Vec<u8>,usize) {
    let mut out = b"SFR1".to_vec(); out.push(mode);
    for layer in &inst.layers { out.extend(layer.root()); } for &v in &inst.terminal { v.write(&mut out,false); }
    let mut prev = BTreeSet::new(); let mut omitted = 0;
    for (round,layer) in inst.layers.iter().enumerate() {
        let m = layer.rows.len(); let ids: BTreeSet<usize> = if round == 0 { inst.queries.clone() } else { prev.iter().map(|i| i % m).collect() };
        for &i in &ids { for j in 0..4 {
            if mode == 2 && prev.contains(&(i+j*m)) { omitted += 1; }
            else { layer.rows[i][j].write(&mut out,mode != 0 && round == 0); }
        } }
        let mut active = ids.clone();
        for nodes in &layer.tree[..layer.tree.len()-1] {
            for &i in &active { if !active.contains(&(i^1)) { out.extend(nodes[i^1]); } }
            active = active.iter().map(|i| i/2).collect();
        } prev = ids;
    } (out,omitted)
}
struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> ResultT<&'a [u8]> {
        if self.0.len() < n { return Err("truncated"); } let (a,b) = self.0.split_at(n); self.0 = b; Ok(a)
    }
    fn digest(&mut self) -> ResultT<Digest> { Ok(self.take(32)?.try_into().unwrap()) }
    fn field(&mut self, base: bool) -> ResultT<E> {
        let mut v = [0;4]; for x in &mut v[..if base {1} else {4}] {
            *x = u32::from_le_bytes(self.take(4)?.try_into().unwrap()); if *x as u64 >= P { return Err("noncanonical field"); }
        } Ok(E(v))
    }
}
fn verify_tree(mut nodes: BTreeMap<usize,Digest>, mut m: usize, root: Digest, rd: &mut Reader) -> ResultT<()> {
    while m > 1 {
        let mut next = BTreeMap::new();
        for (&i,h) in &nodes {
            if i%2 == 1 && nodes.contains_key(&(i-1)) { continue; }
            let sib = match nodes.get(&(i^1)) { Some(&s) => s, None => rd.digest()? };
            let p = if i%2 == 0 { parent(h,&sib) } else { parent(&sib,h) }; next.insert(i/2,p);
        } nodes = next; m /= 2;
    }
    if nodes.get(&0) != Some(&root) { return Err("Merkle root"); } Ok(())
}
fn folded(row: [E;4], beta: E, inv_x: u64, inv_i: u64) -> E {
    let a = row[0].add(row[2]); let b = row[0].sub(row[2]);
    let c = row[1].add(row[3]); let d = row[1].sub(row[3]).scale(inv_i);
    eval(&[a.add(c), b.add(d), a.sub(c), b.sub(d)], beta.scale(inv_x)).scale((3*P+1)/4)
}
fn verify(wire: &[u8], n: usize, mode: u8, context: &[u8]) -> ResultT<()> {
    let mut rd = Reader(wire);
    if rd.take(4)? != b"SFR1" || rd.take(1)? != [mode] || mode > 2 { return Err("format"); }
    let mut degree_count = n/16; let mut rounds = Vec::new(); let mut state = initial(n,context);
    while degree_count > TERMINAL {
        let root = rd.digest()?; state = absorb(state,root); rounds.push((root,beta(state)?)); degree_count /= 4;
    }
    let terminal: Vec<_> = (0..degree_count).map(|_| rd.field(false)).collect::<ResultT<_>>()?;
    let first = query_indices(state,&terminal,n/4)?; let mut known: BTreeMap<usize,E> = BTreeMap::new();
    let mut len = n; let mut shift = GENERATOR;
    for (round,(root,challenge)) in rounds.into_iter().enumerate() {
        let m = len/4; let inv_w = pow(omega(len),P-2); let inv_s = pow(shift,P-2); let inv_i = pow(inv_w,m as u64);
        let ids: BTreeSet<usize> = if round == 0 { first.clone() } else { known.keys().map(|i| i % m).collect() };
        let mut hashes = BTreeMap::new(); let mut next = BTreeMap::new();
        for i in ids {
            let mut row = [E::default();4];
            for (j,slot) in row.iter_mut().enumerate() {
                let prior = known.get(&(i+j*m)).copied();
                *slot = match (mode,prior) { (2,Some(v)) => v, _ => rd.field(round == 0 && mode != 0)? };
                if round == 0 && slot.0[1..] != [0,0,0] { return Err("first layer outside base field"); }
                if let Some(v) = prior { if *slot != v { return Err("fold mismatch"); } }
            }
            hashes.insert(i,leaf(round,&row)); next.insert(i,folded(row,challenge,mul(inv_s,pow(inv_w,i as u64)),inv_i));
        }
        verify_tree(hashes,m,root,&mut rd)?; known = next; len = m; shift = pow(shift,4);
    }
    for (i,v) in known { let x = mul(shift,pow(omega(len),i as u64)); if eval(&terminal,E::base(x)) != v { return Err("terminal mismatch"); } }
    if !rd.0.is_empty() { return Err("trailing bytes"); } Ok(())
}
fn hex(data: &[u8]) -> String { data.iter().map(|x| format!("{:02x}",x)).collect() }
fn main() {
    let ctx = b"Sitoshi public synthetic FRI benchmark";
    assert_eq!(pow(omega(1<<19),1<<18),P-1);
    let w = E([0,1,0,0]); assert_eq!(w.times(w).times(w).times(w),E::base(11));
    for n in [16384,524288] {
        let inst = build(n,ctx); let enc: Vec<_> = (0..3).map(|mode| encode(&inst,mode)).collect();
        assert_eq!(enc[0].0.len()-enc[1].0.len(),QUERIES*4*12);
        assert!(enc[2].1 > 0); assert_eq!(enc[1].0.len()-enc[2].0.len(),16*enc[2].1);
        let head = 5+32*inst.layers.len()+16*inst.terminal.len();
        let mut samples = vec![Vec::new();3];
        for mode in 0..3 {
            let proof = &enc[mode].0; let check = |p: &[u8]| verify(p,n,mode as u8,ctx);
            check(proof).unwrap(); assert!(verify(proof,n,mode as u8,b"other statement").is_err());
            assert!(check(&proof[..proof.len()-1]).is_err()); let mut extra = proof.clone(); extra.push(0); assert!(check(&extra).is_err());
            for off in [5,5+32*inst.layers.len(),head,proof.len()-1] {
                let mut changed = proof.clone(); changed[off] ^= 1; assert!(check(&changed).is_err());
            }
            let mut noncanonical = proof.clone(); noncanonical[head..head+4].copy_from_slice(&(P as u32).to_le_bytes());
            assert_eq!(check(&noncanonical),Err("noncanonical field"));
        }
        // Cyclic rotation balances the three measurement positions across nine trials.
        for sample in 0..9 { for j in 0..3 {
            let mode = (sample+j)%3; let start = Instant::now(); verify(&enc[mode].0,n,mode as u8,ctx).unwrap();
            samples[mode].push(start.elapsed().as_nanos());
        } }
        let names = ["full_quartic","base_first","base_first_fold_reuse"];
        for mode in 0..3 {
            println!("{{\"domain\":{},\"coefficient_count\":{},\"rounds\":{},\"queries\":{},\"encoding\":\"{}\",\"first_root\":\"{}\",\"wire_sha256\":\"{}\",\"wire_bytes\":{},\"reconstructed_values\":{},\"verify_wall_ns\":{:?}}}",n,n/16,inst.layers.len(),QUERIES,names[mode],hex(&inst.layers[0].root()),hex(&hash(&enc[mode].0)),enc[mode].0.len(),enc[mode].1,samples[mode]);
        }
    }
}
