//! Research encoding of ordinary FIPS 205 SLH-DSA-SHA2-128s signatures.
//! Public keys, ordered 32-byte messages and their count come from the caller.
//! Wire: four-byte codec identifier, u16 BE count, then signatures in input order.
//! R and FORS are literal. A WOTS signature or path node is implicit precisely
//! when its address is already known for this public key. SWA2 also computes a
//! parent when both children become known. Dictionaries expire after one batch.
//! The encoder checks all implicit bytes. The verifier checks every reconstructed
//! signature with independent liboqs code before accepting the batch.
use std::collections::{HashMap, HashSet};
use std::ffi::{c_char, c_int, c_void};
use std::time::Instant;

const N: usize = 16;
const PREFIX: usize = N + 14 * (12 + 1) * N;
const WOTS: usize = 35 * N;
const SIG: usize = PREFIX + 7 * (WOTS + 9 * N);
const MAX: usize = 1024;
type Pk = [u8; 32];
type Sk = [u8; 64];
type Message = [u8; 32];
type Context = (Pk, Message);
type Node = [u8; N];
type ResultT<T> = Result<T, &'static str>;

#[link(name = "oqs")]
extern "C" {
    fn OQS_init();
    fn OQS_SIG_new(name: *const c_char) -> *mut c_void;
    fn OQS_SIG_free(s: *mut c_void);
    fn OQS_SIG_keypair(s: *const c_void, pk: *mut u8, sk: *mut u8) -> c_int;
    fn OQS_SIG_sign(s: *const c_void, out: *mut u8, len: *mut usize, msg: *const u8, mlen: usize, sk: *const u8) -> c_int;
    fn OQS_SIG_verify(s: *const c_void, msg: *const u8, mlen: usize, sig: *const u8, slen: usize, pk: *const u8) -> c_int;
}
#[link(name = "crypto")]
extern "C" { fn SHA256(data: *const u8, len: usize, out: *mut u8) -> *mut u8; }
extern "C" {
    fn sched_getaffinity(pid: c_int, size: usize, mask: *mut u8) -> c_int;
    fn sched_setaffinity(pid: c_int, size: usize, mask: *const u8) -> c_int;
}
struct Scheme(*mut c_void);
impl Scheme {
    fn new() -> Self {
        let p = unsafe { OQS_SIG_new(b"SLH_DSA_PURE_SHA2_128S\0".as_ptr().cast()) };
        assert!(!p.is_null(), "pure SHA2-128s mechanism unavailable");
        Self(p)
    }
    fn keys(&self) -> (Pk, Sk) {
        let (mut pk, mut sk) = ([0; 32], [0; 64]);
        assert_eq!(unsafe { OQS_SIG_keypair(self.0, pk.as_mut_ptr(), sk.as_mut_ptr()) }, 0);
        (pk, sk)
    }
    fn sign(&self, sk: &Sk, msg: &Message) -> Vec<u8> {
        let mut sig = vec![0; SIG];
        let mut len = 0;
        assert_eq!(unsafe { OQS_SIG_sign(self.0, sig.as_mut_ptr(), &mut len, msg.as_ptr(), msg.len(), sk.as_ptr()) }, 0);
        assert_eq!(len, SIG);
        sig
    }
    fn verifies(&self, (pk, msg): &Context, sig: &[u8]) -> bool {
        unsafe { OQS_SIG_verify(self.0, msg.as_ptr(), msg.len(), sig.as_ptr(), sig.len(), pk.as_ptr()) == 0 }
    }
}
impl Drop for Scheme { fn drop(&mut self) { unsafe { OQS_SIG_free(self.0) } } }
fn sha(data: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    assert!(!unsafe { SHA256(data.as_ptr(), data.len(), out.as_mut_ptr()) }.is_null());
    out
}
fn first_address(pk: &Pk, msg: &Message, r: &[u8]) -> (u64, u32) {
    // Pure FIPS 205 prepends the mode byte and the empty-context length.
    let inner = sha(&[r, pk.as_slice(), &[0, 0], msg.as_slice()].concat());
    let digest = sha(&[r, &pk[..N], &inner, &[0; 4]].concat());
    let mut tree_bytes = [0; 8];
    tree_bytes[1..].copy_from_slice(&digest[21..28]);
    let tree = u64::from_be_bytes(tree_bytes) & ((1u64 << 54) - 1);
    let leaf = u16::from_be_bytes([digest[28], digest[29]]) & 511;
    (tree, leaf.into())
}
#[derive(Clone, Copy, Eq, Hash, PartialEq)]
struct Address { pk: Pk, layer: u8, tree: u64, height: u8, index: u32 }
fn parent_hash(parent: Address, left: Node, right: Node) -> Node {
    // SHA2-128s H: seed padded to a SHA-256 block, compressed TREE address,
    // left child, right child. Height and index below are the parent's.
    let mut input = [0u8; 64 + 22 + 2 * N];
    input[..N].copy_from_slice(&parent.pk[..N]);
    input[64] = parent.layer;
    input[65..73].copy_from_slice(&parent.tree.to_be_bytes());
    input[73] = 2;
    input[78..82].copy_from_slice(&u32::from(parent.height).to_be_bytes());
    input[82..86].copy_from_slice(&parent.index.to_be_bytes());
    input[86..102].copy_from_slice(&left);
    input[102..].copy_from_slice(&right);
    sha(&input)[..N].try_into().unwrap()
}
#[derive(Default)]
struct Cache { wots: HashMap<Address, Vec<u8>>, nodes: HashMap<Address, Node> }
impl Cache {
    fn learn(&mut self, mut a: Address, mut value: Node, derive: bool) -> ResultT<()> {
        loop {
            if let Some(old) = self.nodes.get(&a) {
                return if *old == value { Ok(()) } else { Err("conflicting Merkle node") };
            }
            self.nodes.insert(a, value);
            if !derive || a.height >= 8 { return Ok(()); }
            let sibling = Address { index: a.index ^ 1, ..a };
            let Some(&other) = self.nodes.get(&sibling) else { return Ok(()); };
            let (left, right) = if a.index & 1 == 0 { (value, other) } else { (other, value) };
            a = Address { height: a.height + 1, index: a.index >> 1, ..a };
            value = parent_hash(a, left, right);
        }
    }
}
fn take<'a>(input: &mut &'a [u8], n: usize) -> ResultT<&'a [u8]> {
    if input.len() < n { return Err("truncated input"); }
    let (part, tail) = input.split_at(n);
    *input = tail;
    Ok(part)
}
fn repeated_keys(contexts: &[Context]) -> HashSet<Pk> {
    let mut seen = HashSet::new();
    let mut repeated = HashSet::new();
    for (pk, _) in contexts { if !seen.insert(*pk) { repeated.insert(*pk); } }
    repeated
}
fn process<F>(ctx: &Context, repeated: bool, cache: &mut Cache, derive: bool, mut field: F) -> ResultT<()>
where F: FnMut(usize, Option<&[u8]>) -> ResultT<Vec<u8>> {
    if !repeated { field(SIG, None)?; return Ok(()); }
    let (pk, msg) = ctx;
    let prefix = field(PREFIX, None)?;
    let (mut tree, mut leaf) = first_address(pk, msg, &prefix[..N]);
    for layer in 0..7 {
        let a = Address { pk: *pk, layer, tree, height: 0, index: leaf };
        let known = cache.wots.get(&a).map(Vec::as_slice);
        let w = field(WOTS, known)?;
        cache.wots.entry(a).or_insert(w);
        for height in 0..9 {
            let s = Address { height, index: (leaf >> height) ^ 1, ..a };
            let known = cache.nodes.get(&s).map(|n| n.as_slice());
            let bytes = field(N, known)?;
            cache.learn(s, bytes.as_slice().try_into().unwrap(), derive)?;
        }
        leaf = (tree & 511) as u32;
        tree >>= 9;
    }
    Ok(())
}
fn magic(derive: bool) -> &'static [u8; 4] { if derive { b"SWA2" } else { b"SWA1" } }
fn encode(contexts: &[Context], sigs: &[Vec<u8>], derive: bool) -> ResultT<Vec<u8>> {
    let n = contexts.len();
    if n == 0 || n > MAX || n != sigs.len() { return Err("invalid batch count"); }
    let mut out = magic(derive).to_vec();
    out.extend_from_slice(&(n as u16).to_be_bytes());
    let repeated = repeated_keys(contexts);
    let mut cache = Cache::default();
    for (ctx, sig) in contexts.iter().zip(sigs) {
        let mut src = sig.as_slice();
        process(ctx, repeated.contains(&ctx.0), &mut cache, derive, |len, known| {
            let part = take(&mut src, len)?;
            match known {
                Some(expected) if expected != part => return Err("implicit field differs from original"),
                Some(_) => (),
                None => out.extend_from_slice(part),
            }
            Ok(part.to_vec())
        })?;
        if !src.is_empty() { return Err("trailing signature bytes"); }
    }
    Ok(out)
}
fn verify_batch(scheme: &Scheme, contexts: &[Context], mut src: &[u8], derive: bool, originals: Option<&[Vec<u8>]>) -> ResultT<()> {
    if take(&mut src, 4)? != magic(derive) { return Err("codec id"); }
    let n = u16::from_be_bytes(take(&mut src, 2)?.try_into().unwrap()) as usize;
    if n == 0 || n > MAX || n != contexts.len() { return Err("context count"); }
    let repeated = repeated_keys(contexts);
    let mut cache = Cache::default();
    let mut sig = Vec::with_capacity(SIG);
    for (i, ctx) in contexts.iter().enumerate() {
        sig.clear();
        process(ctx, repeated.contains(&ctx.0), &mut cache, derive, |len, known| {
            let part = match known { Some(v) => v, None => take(&mut src, len)? };
            sig.extend_from_slice(part);
            Ok(part.to_vec())
        })?;
        if sig.len() != SIG || !scheme.verifies(ctx, &sig) { return Err("ordinary SLH verification failed"); }
        if let Some(raw) = originals { if raw[i] != sig { return Err("round-trip mismatch"); } }
    }
    if !src.is_empty() { return Err("trailing batch bytes"); }
    Ok(())
}
fn fixtures(shared: bool) -> (Vec<Context>, Vec<Vec<u8>>) {
    let master = Scheme::new().keys();
    let workers = std::thread::available_parallelism().unwrap().get().min(24);
    let mut rows = std::thread::scope(|scope| {
        let mut jobs = Vec::new();
        for worker in 0..workers {
            let key = &master;
            jobs.push(scope.spawn(move || {
                let s = Scheme::new();
                let mut rows = Vec::new();
                for i in (worker..MAX).step_by(workers) {
                    let (pk, sk) = if shared { *key } else { s.keys() };
                    let msg = sha(format!("Sitoshi/SLH-batch/{shared}/{i}").as_bytes());
                    rows.push((i, (pk, msg), s.sign(&sk, &msg)));
                }
                rows
            }));
        }
        jobs.into_iter().flat_map(|j| j.join().unwrap()).collect::<Vec<_>>()
    });
    rows.sort_by_key(|row| row.0);
    rows.into_iter().map(|(_, c, sig)| (c, sig)).unzip()
}
fn pin_one_core() -> usize {
    let mut allowed = [0u8; 128];
    assert_eq!(unsafe { sched_getaffinity(0, allowed.len(), allowed.as_mut_ptr()) }, 0);
    let cpu = (0..allowed.len()*8).find(|i| allowed[i/8] & (1 << (i%8)) != 0).unwrap();
    let mut one = [0u8; 128];
    one[cpu/8] = 1 << (cpu%8);
    assert_eq!(unsafe { sched_setaffinity(0, one.len(), one.as_ptr()) }, 0);
    assert_eq!(unsafe { sched_getaffinity(0, allowed.len(), allowed.as_mut_ptr()) }, 0);
    assert_eq!(allowed, one);
    cpu
}
fn median(mut ns: [u128; 3]) -> u128 { ns.sort_unstable(); ns[1] }
fn main() {
    unsafe { OQS_init() };
    let panels = [(true, fixtures(true)), (false, fixtures(false))];
    let cpu = pin_one_core();
    let scheme = Scheme::new();
    for (shared, (contexts, signatures)) in panels {
        assert_eq!(contexts.iter().map(|c| c.0).collect::<HashSet<_>>().len(), if shared { 1 } else { MAX });
        assert_eq!(contexts.iter().map(|c| c.1).collect::<HashSet<_>>().len(), MAX);
        for n in [16, 64, 256, MAX] {
            let ctx = &contexts[..n];
            let raw = &signatures[..n];
            let literal = encode(ctx, raw, false).unwrap();
            let wire = encode(ctx, raw, true).unwrap();
            verify_batch(&scheme, ctx, &literal, false, Some(raw)).unwrap();
            verify_batch(&scheme, ctx, &wire, true, Some(raw)).unwrap();
            assert!(wire.len() <= literal.len() && literal.len() <= 6 + n * SIG);
            if !shared { assert_eq!(wire.len(), 6 + n * SIG); }
            if n == 16 {
                let mut wrong = ctx.to_vec(); wrong[n-1].1[0] ^= 1;
                assert!(verify_batch(&scheme, &wrong, &wire, true, None).is_err());
                assert!(verify_batch(&scheme, ctx, &wire[..wire.len()-1], true, None).is_err());
                let mut extra = wire.clone(); extra.push(0);
                assert!(verify_batch(&scheme, ctx, &extra, true, None).is_err());
                let mut corrupt = wire.clone(); corrupt[6 + N] ^= 1;
                assert!(verify_batch(&scheme, ctx, &corrupt, true, None).is_err());
            }
            let mut times = [[0u128; 3]; 3];
            for round in 0..3 {
                for step in 0..3 {
                    let mode = (round + step) % 3;
                    let start = Instant::now();
                    match mode {
                        0 => assert!(ctx.iter().zip(raw).all(|(c,s)| scheme.verifies(c,s))),
                        1 => verify_batch(&scheme, ctx, &literal, false, None).unwrap(),
                        _ => verify_batch(&scheme, ctx, &wire, true, None).unwrap(),
                    }
                    times[mode][round] = start.elapsed().as_nanos();
                }
            }
            println!("{{\"shared_key\":{},\"inputs\":{},\"cpu\":{},\"raw_signature_bytes\":{},\"literal_cache_wire_bytes\":{},\"derived_cache_wire_bytes\":{},\"additional_bytes_saved_by_derivation\":{},\"mandatory_prefix_bytes\":{},\"raw_verify_median_ms\":{:.3},\"literal_decode_verify_median_ms\":{:.3},\"derived_decode_verify_median_ms\":{:.3}}}", shared,n,cpu,n*SIG,literal.len(),wire.len(),literal.len()-wire.len(),n*PREFIX,median(times[0]) as f64/1e6,median(times[1]) as f64/1e6,median(times[2]) as f64/1e6);
        }
    }
    println!("PASS: both key distributions round-tripped and independently verified at every batch size. Bytes cover signatures and the codec header. Synthetic messages, public keys, Bitcoin framing and script execution are external to the wire measurement.");
}
