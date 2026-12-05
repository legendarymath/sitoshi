//! Compare RFC 8554 LMS paths with a shared Merkle proof over the same LM-OTS signatures.
//! Run the verify_cmd to pin one CPU, build with rustc, and save the measured dataset.
//! Public deterministic test keys. Every leaf signs one message, then all comparisons reuse those bytes.
use std::collections::{BTreeMap, BTreeSet};
use std::convert::TryInto;
use std::hint::black_box;
use std::time::Instant;

const LEAVES: usize = 1024;
const HEIGHT: usize = 10;
const P: usize = 34;
const LMS: u32 = 6; // LMS_SHA256_M32_H10
const OTS: u32 = 4; // LMOTS_SHA256_N32_W8
const ID: [u8; 16] = *b"Sitoshi LMS tree";
type Hash = [u8; 32];
type Nodes = BTreeMap<usize, Hash>;
type Check<T> = Result<T, &'static str>;

#[link(name = "crypto")]
extern "C" { fn SHA256(data: *const u8, len: usize, out: *mut u8) -> *mut u8; }

fn hash(data: &[u8]) -> Hash {
    let mut out = [0; 32];
    // OpenSSL's one-shot function writes SHA256_DIGEST_LENGTH bytes into caller storage.
    let result = unsafe { SHA256(data.as_ptr(), data.len(), out.as_mut_ptr()) };
    assert_eq!(result, out.as_mut_ptr());
    out
}

fn joined(parts: &[&[u8]]) -> Hash {
    hash(&parts.concat())
}

fn message(q: usize) -> Hash {
    joined(&[b"Sitoshi/LMS/payment-fixture/v1", &(q as u32).to_be_bytes()])
}

fn coefficients(q: usize, c: &Hash, msg: &Hash) -> [u8; P] {
    let digest = joined(&[&ID, &(q as u32).to_be_bytes(), &[0x81, 0x81], c, msg]);
    let checksum: u16 = digest.iter().map(|&v| 255 - v as u16).sum();
    let mut a = [0; P];
    a[..32].copy_from_slice(&digest);
    a[32..].copy_from_slice(&checksum.to_be_bytes());
    a
}

fn chain(q: usize, i: usize, from: u8, until: u8, mut value: Hash) -> Hash {
    let mut buf = [0u8; 55];
    buf[..16].copy_from_slice(&ID);
    buf[16..20].copy_from_slice(&(q as u32).to_be_bytes());
    buf[20..22].copy_from_slice(&(i as u16).to_be_bytes());
    for j in from..until {
        buf[22] = j;
        buf[23..].copy_from_slice(&value);
        value = hash(&buf);
    }
    value
}

fn leaf(q: usize, ends: &[Hash; P]) -> Hash {
    let mut input = Vec::with_capacity(22 + P * 32);
    input.extend_from_slice(&ID);
    input.extend_from_slice(&(q as u32).to_be_bytes());
    input.extend_from_slice(&[0x80, 0x80]);
    for end in ends { input.extend_from_slice(end); }
    joined(&[&ID, &((LEAVES + q) as u32).to_be_bytes(), &[0x82, 0x82], &hash(&input)])
}

fn parent(r: usize, left: &Hash, right: &Hash) -> Hash {
    joined(&[&ID, &(r as u32).to_be_bytes(), &[0x83, 0x83], left, right])
}

struct Fixture { records: Vec<Vec<u8>>, tree: Vec<Hash> }

impl Fixture {
    fn build() -> Self {
        let seed = hash(b"Sitoshi/LMS/public-fixture-seed/v1");
        let mut tree = vec![[0; 32]; LEAVES * 2];
        let mut records = Vec::new();
        for q in 0..LEAVES {
            let qb = (q as u32).to_be_bytes();
            let c = joined(&[b"Sitoshi/LMS/test-randomizer/v1", &seed, &qb]);
            let a = coefficients(q, &c, &message(q));
            let mut record = Vec::new();
            record.extend_from_slice(&qb);
            record.extend_from_slice(&OTS.to_be_bytes());
            record.extend_from_slice(&c);
            let mut ends = [[0; 32]; P];
            for i in 0..P {
                let x = joined(&[&ID, &qb, &(i as u16).to_be_bytes(), &[0xff], &seed]);
                let y = chain(q, i, 0, a[i], x);
                record.extend_from_slice(&y);
                ends[i] = chain(q, i, a[i], 255, y);
            }
            record.extend_from_slice(&LMS.to_be_bytes());
            records.push(record);
            tree[LEAVES + q] = leaf(q, &ends);
        }
        for r in (1..LEAVES).rev() { tree[r] = parent(r, &tree[2*r], &tree[2*r+1]); }
        Self { records, tree }
    }

    fn encode(&self, indices: &[usize], shared: bool) -> Vec<u8> {
        let mut wire = Vec::new();
        wire.extend_from_slice(if shared { b"LMSM" } else { b"LMSR" });
        wire.extend_from_slice(&(indices.len() as u32).to_be_bytes());
        for &q in indices {
            wire.extend_from_slice(&self.records[q]);
            if !shared {
                let mut r = LEAVES + q;
                for _ in 0..HEIGHT {
                    wire.extend_from_slice(&self.tree[r ^ 1]);
                    r /= 2;
                }
            }
        }
        if shared {
            // At each height visit touched parents in increasing heap-index order.
            let mut active: BTreeSet<_> = indices.iter().map(|q| LEAVES + q).collect();
            for _ in 0..HEIGHT {
                let parents: BTreeSet<_> = active.iter().map(|r| r/2).collect();
                for &p in &parents {
                    for r in [2*p, 2*p+1] {
                        if !active.contains(&r) { wire.extend_from_slice(&self.tree[r]); }
                    }
                }
                active = parents;
            }
        }
        wire
    }
}

fn take<const N: usize>(wire: &mut &[u8]) -> Check<[u8; N]> {
    let part = wire.get(..N).ok_or("truncated")?.try_into().map_err(|_| "length")?;
    *wire = &wire[N..];
    Ok(part)
}

fn read_u32(wire: &mut &[u8]) -> Check<u32> { Ok(u32::from_be_bytes(take(wire)?)) }

#[derive(Debug, Default, PartialEq, Eq)]
struct Work { proof_nodes: usize, parent_hashes: usize }

fn proof_node(wire: &mut &[u8], work: &mut Work) -> Check<Hash> {
    let value = take(wire)?;
    work.proof_nodes += 1;
    Ok(value)
}

fn verify(mut wire: &[u8], messages: &[Hash], root: &Hash, shared: bool) -> Check<Work> {
    let magic: [u8; 4] = take(&mut wire)?;
    if &magic != if shared { b"LMSM" } else { b"LMSR" } { return Err("format"); }
    let count = read_u32(&mut wire)? as usize;
    if count == 0 || count > LEAVES || count != messages.len() { return Err("count"); }
    let mut known = Nodes::new();
    let mut previous = None;
    let mut work = Work::default();
    for msg in messages {
        let q = read_u32(&mut wire)? as usize;
        if q >= LEAVES || previous.is_some_and(|v| q <= v) { return Err("leaf order"); }
        previous = Some(q);
        if read_u32(&mut wire)? != OTS { return Err("LMOTS type"); }
        let c = take(&mut wire)?;
        let a = coefficients(q, &c, msg);
        let mut ends = [[0; 32]; P];
        for i in 0..P { ends[i] = chain(q, i, a[i], 255, take(&mut wire)?); }
        if read_u32(&mut wire)? != LMS { return Err("LMS type"); }
        let mut value = leaf(q, &ends);
        let mut r = LEAVES + q;
        if shared { known.insert(r, value); } else {
            while r > 1 {
                let adjacent = proof_node(&mut wire, &mut work)?;
                value = if r % 2 == 0 { parent(r/2, &value, &adjacent) } else { parent(r/2, &adjacent, &value) };
                r /= 2;
                work.parent_hashes += 1;
            }
            if &value != root { return Err("root"); }
        }
    }
    if shared {
        for _ in 0..HEIGHT {
            let mut next = Nodes::new();
            while let Some((r, v)) = known.pop_first() {
                let (left, right) = if r % 2 == 1 {
                    (proof_node(&mut wire, &mut work)?, v)
                } else {
                    let other = match known.remove(&(r+1)) { Some(h) => h, None => proof_node(&mut wire, &mut work)? };
                    (v, other)
                };
                next.insert(r/2, parent(r/2, &left, &right));
                work.parent_hashes += 1;
            }
            known = next;
        }
        if known.len() != 1 || known.get(&1) != Some(root) { return Err("root"); }
    }
    if !wire.is_empty() { return Err("trailing bytes"); }
    Ok(work)
}

fn controls(wire: &[u8], messages: &[Hash], root: &Hash, shared: bool) {
    let rejects = |bytes: &[u8]| assert!(verify(bytes, messages, root, shared).is_err());
    rejects(&wire[..wire.len()-1]);
    let mut extra = wire.to_vec(); extra.push(0); rejects(&extra);
    for offset in [0, 7, 8, 15, 16, 48, wire.len()-1] {
        let mut changed = wire.to_vec(); changed[offset] ^= 1; rejects(&changed);
    }
    let record = 4 + 4 + 32 + P*32 + 4;
    let second = 8 + record + if shared { 0 } else { HEIGHT*32 };
    let mut duplicate = wire.to_vec(); duplicate[second..second+4].copy_from_slice(&wire[8..12]); rejects(&duplicate);
    let mut swapped = messages.to_vec(); swapped.swap(0, 1);
    assert!(verify(wire, &swapped, root, shared).is_err());
    let mut wrong_root = *root; wrong_root[0] ^= 1;
    assert!(verify(wire, messages, &wrong_root, shared).is_err());
}

fn measure(f: &Fixture, ids: &[usize], layout: &str) -> String {
    let messages: Vec<_> = ids.iter().map(|&q| message(q)).collect();
    let wires = [f.encode(ids, false), f.encode(ids, true)];
    let root = &f.tree[1];
    let work = [verify(&wires[0], &messages, root, false).unwrap(), verify(&wires[1], &messages, root, true).unwrap()];
    assert_eq!(work[0].proof_nodes, ids.len()*HEIGHT);
    assert_eq!(work[1].parent_hashes + 1, ids.len() + work[1].proof_nodes);
    assert_eq!(wires[0].len()-wires[1].len(), 32*(work[0].proof_nodes-work[1].proof_nodes));
    if layout == "aligned" { assert_eq!(work[1].proof_nodes, HEIGHT - ids.len().ilog2() as usize); }
    if ids.len() == LEAVES { assert_eq!(work[1].proof_nodes, 0); }
    if ids.len() == 16 { for k in 0..2 { controls(&wires[k], &messages, root, k == 1); } }
    let mut samples = [Vec::new(), Vec::new()];
    for repeat in 0..4 {
        for position in 0..2 {
            let k = (repeat + position) % 2;
            let start = Instant::now();
            let checked = verify(black_box(&wires[k]), black_box(&messages), black_box(root), k == 1).unwrap();
            let ns = start.elapsed().as_nanos();
            assert_eq!(checked, work[k]);
            samples[k].push(ns);
        }
    }
    format!(r#"{{"layout":"{}","messages":{},"raw_bytes":{},"shared_bytes":{},"raw_sibling_words":{},"shared_sibling_words":{},"raw_merkle_parent_hashes":{},"shared_merkle_parent_hashes":{},"raw_verify_wall_ns":{:?},"shared_verify_wall_ns":{:?},"shared_under_50000_B":{},"shared_under_50_KiB":{}}}"#, layout, ids.len(), wires[0].len(), wires[1].len(), work[0].proof_nodes, work[1].proof_nodes, work[0].parent_hashes, work[1].parent_hashes, samples[0], samples[1], wires[1].len()<50_000, wires[1].len()<51_200)
}

fn main() {
    let f = Fixture::build();
    let mut order: Vec<_> = (0..LEAVES).collect();
    order.sort_by_key(|&q| joined(&[b"Sitoshi/LMS/layout/v1", &(q as u32).to_be_bytes()]));
    let mut rows = Vec::new();
    for n in [16, 64, 256, 1024] {
        let aligned: Vec<_> = (0..n).collect();
        rows.push(measure(&f, &aligned, if n == LEAVES { "whole_tree" } else { "aligned" }));
        if n < LEAVES {
            let mut scattered = order[..n].to_vec(); scattered.sort_unstable();
            rows.push(measure(&f, &scattered, "scattered"));
        }
    }
    let root: String = f.tree[1].iter().map(|b| format!("{b:02x}")).collect();
    println!(r#"{{"status":"PASS","tree_root_hex":"{}","lms_type":{},"lmots_type":{},"rows":[{}]}}"#, root, LMS, OTS, rows.join(","));
}
