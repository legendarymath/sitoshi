use sha2::{Digest, Sha256};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

type Hash = [u8; 32];
type E = [u32; 10];
type Poly = BTreeMap<usize, E>;
type Positions = BTreeSet<usize>;
const P: u64 = 2013265921;
const N: usize = 1 << 19;
const D: usize = 49151;
const Q: usize = 121;
const LAYERS: usize = 7;
const COLS: usize = 16;
const BUDGET: usize = 30720;
const ZERO: E = [0; 10];

fn hash(parts: &[&[u8]]) -> Hash {
    let mut h = Sha256::new();
    for part in parts { h.update(part); }
    h.finalize().into()
}
fn pow(mut x: u64, mut k: u64) -> u64 {
    let mut y = 1;
    while k > 0 {
        if k & 1 != 0 { y = y * x % P; }
        x = x * x % P;
        k >>= 1;
    }
    y
}
fn unit() -> E { let mut a = ZERO; a[0] = 1; a }
fn add(a: E, b: E) -> E {
    std::array::from_fn(|i| ((a[i] as u64 + b[i] as u64) % P) as u32)
}
fn scale(a: E, b: u64) -> E {
    std::array::from_fn(|i| (a[i] as u64 * b % P) as u32)
}
// Research basis F_p[u]/(u^10-31). Wide accumulators reduce after convolution.
fn mul(a: E, b: E) -> E {
    let mut c = [0u128; 19];
    for i in 0..10 { for j in 0..10 { c[i+j] += a[i] as u128 * b[j] as u128; } }
    for i in 10..19 { c[i-10] += 31 * c[i]; }
    std::array::from_fn(|i| (c[i] % P as u128) as u32)
}
fn put_e(out: &mut Vec<u8>, a: E) { for v in a { out.extend(v.to_le_bytes()); } }
fn field_draw(seed: &Hash, id: usize) -> E {
    let mut next = 0u32;
    let mut values = Vec::with_capacity(10);
    while values.len() < 10 {
        let digest = hash(&[b"field", seed, &(id as u64).to_le_bytes(), &next.to_le_bytes()]);
        for word in digest.chunks_exact(4) {
            let v = u32::from_le_bytes(word.try_into().unwrap()) as u64;
            if v < 2 * P { values.push((v % P) as u32); }
            if values.len() == 10 { break; }
        }
        next += 1;
    }
    values.try_into().unwrap()
}
fn generator(len: usize) -> u64 { pow(31, (P-1) / len as u64) }
fn initial_state(n: usize, root: &Hash) -> Hash {
    hash(&[b"SR1 batch transport experiment v1", &(n as u32).to_le_bytes(), root])
}
fn bind_layer(state: Hash, root: &Hash) -> (Hash, E) {
    let next = hash(&[b"fold", &state, root]);
    (next, field_draw(&next, 0))
}
fn positions(state: Hash, terminal: &[u8]) -> Positions {
    let seed = hash(&[b"queries", &state, terminal]);
    let mut out = Positions::new();
    let mut counter = 0u32;
    while out.len() < Q {
        let bytes = hash(&[&seed, &counter.to_le_bytes()]);
        for word in bytes.chunks_exact(4) {
            let v = u32::from_le_bytes(word.try_into().unwrap()) as usize;
            out.insert(v & (N-1));
            if out.len() == Q { break; }
        }
        counter += 1;
    }
    out
}

// Each synthetic column is a + b*x + c*x^D. Its sparse coefficients keep
// fixture generation cheap. Verification operates on authenticated wire values.
fn coefficients(n: usize) -> Vec<[u32; 3]> {
    (0..n*COLS).map(|i| {
        let a = field_draw(&hash(&[b"public synthetic columns"]), i);
        [a[0], a[1], a[2]]
    }).collect()
}
fn row(columns: &[[u32; 3]], x: u64, xd: u64, dst: &mut Vec<u8>) {
    dst.clear();
    for &[a,b,c] in columns {
        let value = ((a as u64 + b as u64*x + c as u64*xd) % P) as u32;
        dst.extend(value.to_le_bytes());
    }
}
fn projected(columns: &[[u32; 3]], weights: &[E]) -> Poly {
    let mut p = Poly::new();
    for (col, &weight) in columns.iter().zip(weights) {
        for (&d, &coeff) in [0,1,D].iter().zip(col) {
            let entry = p.entry(d).or_insert(ZERO);
            *entry = add(*entry, scale(weight, coeff as u64));
        }
    }
    p
}
fn eval(p: &Poly, x: u64) -> E {
    p.iter().fold(ZERO, |acc, (&d,&v)| add(acc, scale(v, pow(x,d as u64))))
}
fn fold_poly(p: &Poly, alpha: E) -> Poly {
    let a2 = mul(alpha, alpha);
    let powers = [unit(), alpha, a2, mul(alpha, a2)];
    let mut next = Poly::new();
    for (&d, &value) in p {
        let entry = next.entry(d / 4).or_insert(ZERO);
        *entry = add(*entry, mul(value, powers[d % 4]));
    }
    next
}
// Inverse four-point DFT on one coset, evaluated at the fold challenge.
// This is independent of the prover's coefficient-fold routine.
fn fold_wire(v: [E; 4], x: u64, alpha: E) -> E {
    let omega_inv = pow(generator(4), P-2);
    let step = scale(alpha, pow(x, P-2));
    let mut result = ZERO;
    for j in (0..4).rev() {
        let mut sum = ZERO;
        for t in 0..4 { sum = add(sum, scale(v[t], pow(omega_inv, (j*t) as u64))); }
        result = add(mul(result, step), scale(sum, (3*P+1)/4));
    }
    result
}
fn quartet(p: &Poly, len: usize, i: usize) -> [E; 4] {
    let x = pow(generator(len), i as u64);
    let omega = generator(4);
    std::array::from_fn(|t| eval(p, x * pow(omega,t as u64) % P))
}
fn quartet_hash(values: [E; 4]) -> Hash {
    let mut raw = [0u8; 160];
    for (word, out) in values.iter().flatten().zip(raw.chunks_exact_mut(4)) {
        out.copy_from_slice(&word.to_le_bytes());
    }
    hash(&[b"quartet", &raw])
}
fn parent(a: &Hash, b: &Hash) -> Hash { hash(&[b"node", a, b]) }
struct Tree { levels: Vec<Vec<Hash>> }
impl Tree {
    fn new(leaves: Vec<Hash>) -> Self {
        assert!(leaves.len().is_power_of_two());
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let next = levels.last().unwrap().chunks_exact(2).map(|v| parent(&v[0],&v[1])).collect();
            levels.push(next);
        }
        Self { levels }
    }
    fn root(&self) -> Hash { self.levels.last().unwrap()[0] }
    fn open(&self, ids: &Positions, out: &mut Vec<u8>) {
        let mut active = ids.clone();
        for level in &self.levels[..self.levels.len()-1] {
            for &i in &active { if !active.contains(&(i^1)) { out.extend(level[i^1]); } }
            active = active.iter().map(|i| i/2).collect();
        }
    }
}
struct Reader<'a> { src: &'a [u8], pos: usize }
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], &'static str> {
        let data = self.src.get(self.pos..self.pos+n).ok_or("short wire")?;
        self.pos += n;
        Ok(data)
    }
    fn hash(&mut self) -> Result<Hash, &'static str> { Ok(self.take(32)?.try_into().unwrap()) }
    fn field(&mut self) -> Result<E, &'static str> {
        let mut a = ZERO;
        for v in &mut a {
            *v = u32::from_le_bytes(self.take(4)?.try_into().unwrap());
            if *v as u64 >= P { return Err("field encoding"); }
        }
        Ok(a)
    }
}
fn authenticate(mut nodes: BTreeMap<usize, Hash>, len: usize, root: Hash, r: &mut Reader) -> Result<(), &'static str> {
    for _ in 0..len.trailing_zeros() {
        let mut next = BTreeMap::new();
        for (&i, &h) in &nodes {
            if i%2 == 1 && nodes.contains_key(&(i^1)) { continue; }
            let sibling = match nodes.get(&(i^1)) { Some(v) => *v, None => r.hash()? };
            next.insert(i/2, if i%2 == 0 { parent(&h,&sibling) } else { parent(&sibling,&h) });
        }
        nodes = next;
    }
    if nodes.get(&0) != Some(&root) { return Err("Merkle root"); }
    Ok(())
}
struct Packet { wire: Vec<u8>, root: Hash, header: usize, trace_end: usize, layer_bytes: Vec<usize> }
fn build(n: usize) -> Packet {
    let columns = coefficients(n);
    let g = generator(N);
    let gd = pow(g,D as u64);
    let (mut x, mut xd) = (1,1);
    let mut buf = Vec::with_capacity(n*64);
    let mut leaves = Vec::with_capacity(N);
    for _ in 0..N {
        row(&columns, x, xd, &mut buf);
        leaves.push(hash(&[b"row", &buf]));
        x = x*g%P; xd = xd*gd%P;
    }
    let trace = Tree::new(leaves);
    let root = trace.root();
    let mut state = initial_state(n,&root);
    let weights: Vec<_> = (0..n*COLS).map(|i| field_draw(&state,i)).collect();
    let mut p = projected(&columns,&weights);
    let mut wire = b"SBF1".to_vec();
    wire.extend((n as u32).to_le_bytes()); wire.extend(root);
    let mut layers = Vec::new();
    let mut len = N;
    for _ in 0..LAYERS {
        let tree = Tree::new((0..len/4).map(|i| quartet_hash(quartet(&p,len,i))).collect());
        wire.extend(tree.root());
        let (s,alpha) = bind_layer(state,&tree.root()); state = s;
        let next = fold_poly(&p,alpha);
        layers.push((len,tree,p)); p = next; len /= 4;
    }
    assert_eq!(D / 4usize.pow(LAYERS as u32), 2);
    let mut terminal = Vec::new();
    for j in 0..3 { put_e(&mut terminal, *p.get(&j).unwrap_or(&ZERO)); }
    let mut ids = positions(state,&terminal);
    wire.extend(&terminal);
    let header = wire.len();
    for &i in &ids { row(&columns,pow(g,i as u64),pow(gd,i as u64),&mut buf); wire.extend(&buf); }
    trace.open(&ids,&mut wire);
    let trace_end = wire.len();
    let mut layer_bytes = Vec::new();
    for (len,tree,poly) in layers {
        let start = wire.len();
        let m = len/4;
        let groups: Positions = ids.iter().map(|i| i%m).collect();
        for &i in &groups {
            for (t,&v) in quartet(&poly,len,i).iter().enumerate() {
                if !ids.contains(&(i+t*m)) { put_e(&mut wire,v); }
            }
        }
        tree.open(&groups,&mut wire);
        ids = groups;
        layer_bytes.push(wire.len()-start);
    }
    Packet { wire,root,header,trace_end,layer_bytes }
}
fn verify(wire: &[u8], n: usize, expected: Hash) -> Result<(), &'static str> {
    let mut r = Reader { src: wire, pos: 0 };
    if r.take(4)? != b"SBF1" || r.take(4)? != (n as u32).to_le_bytes() || r.hash()? != expected { return Err("statement header"); }
    let mut state = initial_state(n,&expected);
    let weights: Vec<_> = (0..n*COLS).map(|i| field_draw(&state,i)).collect();
    let mut rounds = Vec::new();
    for _ in 0..LAYERS {
        let root = r.hash()?;
        let (s,alpha) = bind_layer(state,&root); state = s;
        rounds.push((root,alpha));
    }
    let start = r.pos;
    let term = [r.field()?,r.field()?,r.field()?];
    let ids = positions(state,&wire[start..r.pos]);
    let mut leaves = BTreeMap::new();
    let mut known = BTreeMap::new();
    for i in ids {
        let raw = r.take(n*64)?;
        leaves.insert(i, hash(&[b"row",raw]));
        let mut y = ZERO;
        for (bytes,&w) in raw.chunks_exact(4).zip(&weights) {
            let v = u32::from_le_bytes(bytes.try_into().unwrap()) as u64;
            if v >= P { return Err("row encoding"); }
            y = add(y,scale(w,v));
        }
        known.insert(i,y);
    }
    authenticate(leaves,N,expected,&mut r)?;
    let mut len = N;
    for (root,alpha) in rounds {
        let m = len/4;
        let groups: Positions = known.keys().map(|i| i%m).collect();
        let mut leaves = BTreeMap::new();
        let mut next = BTreeMap::new();
        for i in groups {
            let mut values = [ZERO;4];
            for t in 0..4 {
                values[t] = match known.get(&(i+t*m)) { Some(v) => *v, None => r.field()? };
            }
            leaves.insert(i,quartet_hash(values));
            next.insert(i,fold_wire(values,pow(generator(len),i as u64),alpha));
        }
        authenticate(leaves,m,root,&mut r)?;
        known = next; len = m;
    }
    for (i,y) in known {
        let x = pow(generator(len),i as u64);
        if add(term[0],scale(add(term[1],scale(term[2],x)),x)) != y { return Err("terminal evaluation"); }
    }
    if r.pos != wire.len() { return Err("trailing data"); }
    Ok(())
}
fn panel(n: usize) -> Value {
    let packet = build(n);
    let wire = &packet.wire;
    verify(wire,n,packet.root).expect("honest replay");
    let mut samples = Vec::new();
    for _ in 0..7 {
        let start = Instant::now();
        verify(std::hint::black_box(wire),n,packet.root).expect("timed replay");
        samples.push(start.elapsed().as_nanos() as u64);
    }
    assert!(samples.iter().all(|&t| t>0));
    let mut ordered = samples.clone(); ordered.sort_unstable();
    for i in [8,40,packet.header-1,packet.header,packet.trace_end-1,packet.trace_end,wire.len()-1] {
        let mut changed = wire.clone(); changed[i] ^= 1;
        assert!(verify(&changed,n,packet.root).is_err());
    }
    let mut extra = wire.clone(); extra.push(0);
    assert!(verify(&extra,n,packet.root).is_err());
    assert!(verify(&wire[..wire.len()-1],n,packet.root).is_err());
    let trace_bytes = packet.trace_end-packet.header;
    let fri_bytes: usize = packet.layer_bytes.iter().sum();
    assert_eq!(packet.header + trace_bytes + fri_bytes,wire.len());
    json!({"statements":n,"total_bytes":wire.len(),"bytes_per_statement":wire.len() as f64/n as f64,
           "within_amortized_target":wire.len()<=n*BUDGET,"header_and_terminal_bytes":packet.header,
           "trace_row_bytes":n*Q*64,"trace_path_bytes":trace_bytes-n*Q*64,
           "fri_payload_and_path_bytes_by_layer":packet.layer_bytes,"verify_wall_ns":samples,
           "median_verify_wall_ns":ordered[3],"wire_sha256":hex(&hash(&[wire])),"rejected_wire_controls":9})
}
fn hex(bytes: &[u8]) -> String { bytes.iter().map(|v| format!("{v:02x}")).collect() }
fn main() {
    // p-1 = 2^27 * 3 * 5. A primitive element meets the binomial
    // irreducibility criterion for X^10-31 (10 is square-free).
    assert_eq!(pow(31,P-1),1);
    for q in [2,3,5] { assert_ne!(pow(31,(P-1)/q),1); }
    assert_eq!(pow(generator(N),N as u64),1);
    assert_ne!(pow(generator(N),(N/2) as u64),1);
    let mut u = ZERO; u[1] = 1;
    let mut v = unit(); for _ in 0..10 { v = mul(v,u); }
    assert_eq!(v,scale(unit(),31));
    let panels: Vec<_> = [1,2,3,4,8,16].into_iter().map(panel).collect();
    let first = panels.iter().find(|p| p["within_amortized_target"]==true).map(|p| p["statements"].clone());
    println!("{}",json!({"status":"PASS","experiment":"sr1_shared_batch_fri_wire_v1","domain_rows":N,
        "queries":Q,"folds":LAYERS,"degree_bound_inclusive":D,"budget_bytes_per_statement":BUDGET,
        "smallest_passing_tested_batch":first,"panels":panels,
        "scope":"One root-derived query panel per batch size. Public sparse polynomial fixtures with 16 canonical BabyBear limbs per 64-byte row. Single-point trace openings and a shared random projection use an experimental degree-10 basis. This measures authenticated low-degree transport. Recovery AIR, ZK masks, quotient, DEEP, transaction overhead and concrete soundness are outside the measurement."}));
}
