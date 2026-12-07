// Shared-key SLH-DSA-SHA2-128f batch experiment. Build with rustc --edition=2021 -O.
// Public inputs are one raw public key and an ordered list of 32-byte messages.
// Wire header: mode:u8, count:u32be. Bodies follow in public message order.
// 0 = full signatures, 1 = stop at a known WOTS input, 2 = also stop at a known XMSS node.
// All caches start empty. A successful payment authenticates entries for later payments.
use std::collections::{HashMap, HashSet};
use std::hint::black_box;
use std::process::Command;
use std::time::Instant;

type Word = [u8; 16];
type PublicKey = [u8; 32];
type Cert = (u32, u64, u32); // layer, tree, key pair
type Node = (u32, u64, u32, u32); // layer, tree, height, index
type Checked<T> = Result<T, &'static str>;
const K: usize = 33;
const A: usize = 6;
const D: u32 = 22;
const H: u32 = 3;
const WOTS: usize = 35 * 16;
const FORS: usize = K * (A + 1) * 16;
const SIGNATURE: usize = 16 + FORS + D as usize * (WOTS + H as usize * 16);
const FIXTURE_COUNT: usize = 1024;

#[link(name = "crypto")]
extern "C" { fn SHA256(data: *const u8, len: usize, out: *mut u8) -> *mut u8; }
fn sha(data: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    // Both pointers are valid for the duration of this synchronous one-shot call.
    let result = unsafe { SHA256(data.as_ptr(), data.len(), out.as_mut_ptr()) };
    assert_eq!(result, out.as_mut_ptr());
    out
}
fn take<'a>(wire: &mut &'a [u8], len: usize) -> Checked<&'a [u8]> {
    let remaining = *wire;
    if remaining.len() < len { return Err("truncated field"); }
    let (field, rest) = remaining.split_at(len);
    *wire = rest;
    Ok(field)
}
fn word(bytes: &[u8]) -> Word { bytes.try_into().expect("fixed-width field") }
fn coordinates(pk: &PublicKey, r: &[u8], msg: &[u8; 32]) -> ([u8; 25], u64, u32) {
    // FIPS 205 pure signing, empty context. For n=16 the SHA2 suite uses MGF1-SHA256.
    let inner = sha(&[r, &pk[..], &[0, 0], &msg[..]].concat());
    let mut seed = [0; 68];
    seed[..16].copy_from_slice(r);
    seed[16..32].copy_from_slice(&pk[..16]);
    seed[32..64].copy_from_slice(&inner);
    let first = sha(&seed);
    seed[67] = 1;
    let second = sha(&seed);
    let mut tree = [0; 8];
    tree[..7].copy_from_slice(&first[25..]);
    tree[7] = second[0];
    (first[..25].try_into().unwrap(), u64::from_be_bytes(tree) & (u64::MAX >> 1), (second[1] & 7) as u32)
}
fn th(pk: &PublicKey, loc: Cert, kind: u8, a: u32, b: u32, input: &[u8]) -> Word {
    // SHA256(PK.seed || zero padding to one block || ADRSc || input), truncated to n.
    let mut buf = [0; 86 + WOTS];
    buf[..16].copy_from_slice(&pk[..16]);
    buf[64] = loc.0 as u8;
    buf[65..73].copy_from_slice(&loc.1.to_be_bytes());
    buf[73] = kind;
    buf[74..78].copy_from_slice(&loc.2.to_be_bytes());
    buf[78..82].copy_from_slice(&a.to_be_bytes());
    buf[82..86].copy_from_slice(&b.to_be_bytes());
    let end = 86 + input.len();
    buf[86..end].copy_from_slice(input);
    word(&sha(&buf[..end])[..16])
}
fn parent(pk: &PublicKey, loc: Cert, kind: u8, height: u32, index: u32, child: Word, sibling: Word) -> Word {
    let (left, right) = if index & 1 == 0 { (child, sibling) } else { (sibling, child) };
    let mut pair = [0; 32];
    pair[..16].copy_from_slice(&left);
    pair[16..].copy_from_slice(&right);
    th(pk, loc, kind, height + 1, index >> 1, &pair)
}
fn fors(pk: &PublicKey, loc: Cert, digest: &[u8; 25], wire: &mut &[u8]) -> Checked<Word> {
    let mut roots = [0; K * 16];
    for i in 0..K {
        let mut index = i as u32;
        for bit in i*A..(i+1)*A {
            index = (index << 1) | ((digest[bit/8] >> (7-bit%8)) & 1) as u32;
        }
        let mut value = th(pk, loc, 3, 0, index, take(wire, 16)?);
        for height in 0..A as u32 {
            value = parent(pk, loc, 3, height, index, value, word(take(wire, 16)?));
            index >>= 1;
        }
        roots[i*16..(i+1)*16].copy_from_slice(&value);
    }
    Ok(th(pk, loc, 4, 0, 0, &roots))
}
fn wots(pk: &PublicKey, loc: Cert, message: Word, sig: &[u8]) -> Word {
    let mut digits = [0u8; 35];
    let mut checksum = 0u32;
    for (i, byte) in message.iter().copied().enumerate() {
        digits[2*i] = byte >> 4;
        digits[2*i+1] = byte & 15;
        checksum += 30 - (byte >> 4) as u32 - (byte & 15) as u32;
    }
    for j in 0..3 { digits[32+j] = ((checksum >> (8-4*j)) & 15) as u8; }
    let mut ends = [0; WOTS];
    for (chain, (&digit, part)) in digits.iter().zip(sig.chunks_exact(16)).enumerate() {
        let mut value = word(part);
        for step in digit..15 { value = th(pk, loc, 0, chain as u32, step as u32, &value); }
        ends[16*chain..16*(chain+1)].copy_from_slice(&value);
    }
    th(pk, loc, 1, 0, 0, &ends)
}

// The encoder needs only addresses and stock-verified full signature bytes. The verifier
// below receives neither this inventory nor the full signatures behind omitted fields.
fn encode(mode: u8, pk: &PublicKey, messages: &[[u8; 32]], sigs: &[&[u8]]) -> Vec<u8> {
    assert_eq!(messages.len(), sigs.len());
    let mut out = vec![mode];
    out.extend_from_slice(&(messages.len() as u32).to_be_bytes());
    let mut certs = HashSet::<Cert>::new();
    let mut nodes = HashSet::<Node>::new();
    for (msg, &sig) in messages.iter().zip(sigs) {
        assert_eq!(sig.len(), SIGNATURE);
        if mode == 0 { out.extend_from_slice(sig); continue; }
        let (_, mut tree, mut leaf) = coordinates(pk, &sig[..16], msg);
        let mut pos = 16 + FORS;
        out.extend_from_slice(&sig[..pos]);
        'layers: for layer in 0..D {
            if !certs.insert((layer, tree, leaf)) { break; }
            out.extend_from_slice(&sig[pos..pos+WOTS]);
            pos += WOTS;
            for height in 0..=H {
                let index = leaf >> height;
                if mode == 2 && !nodes.insert((layer, tree, height, index)) { break 'layers; }
                if height < H {
                    out.extend_from_slice(&sig[pos..pos+16]);
                    pos += 16;
                    if mode == 2 { nodes.insert((layer, tree, height, index ^ 1)); }
                }
            }
            leaf = (tree & 7) as u32;
            tree >>= H;
        }
    }
    out
}
#[derive(Default, Debug, PartialEq)]
struct Stops { cert: usize, node: usize, root: usize }
fn verify(pk: &PublicKey, messages: &[[u8; 32]], expected_mode: u8, mut wire: &[u8]) -> Checked<Stops> {
    if expected_mode > 2 || take(&mut wire, 1)?[0] != expected_mode { return Err("mode"); }
    let count = u32::from_be_bytes(take(&mut wire, 4)?.try_into().unwrap()) as usize;
    if count != messages.len() || count == 0 || count > 1024 { return Err("count"); }
    let mut certs = HashMap::<Cert, Word>::new();
    let mut nodes = HashMap::<Node, Word>::new();
    let mut stops = Stops::default();
    for msg in messages {
        let r = take(&mut wire, 16)?;
        let (digest, mut tree, mut leaf) = coordinates(pk, r, msg);
        let mut value = fors(pk, (0, tree, leaf), &digest, &mut wire)?;
        let mut new_certs = Vec::new();
        let mut new_nodes = Vec::new();
        'layers: for layer in 0..D {
            let loc = (layer, tree, leaf);
            if expected_mode != 0 {
                if let Some(known) = certs.get(&loc) {
                    if *known != value { return Err("WOTS message mismatch"); }
                    stops.cert += 1;
                    break;
                }
                new_certs.push((loc, value));
            }
            value = wots(pk, loc, value, take(&mut wire, WOTS)?);
            for height in 0..=H {
                let index = leaf >> height;
                let node = (layer, tree, height, index);
                if expected_mode == 2 {
                    if let Some(known) = nodes.get(&node) {
                        if *known != value { return Err("XMSS node mismatch"); }
                        stops.node += 1;
                        break 'layers;
                    }
                    new_nodes.push((node, value));
                }
                if height < H {
                    let sibling = word(take(&mut wire, 16)?);
                    if expected_mode == 2 {
                        let other = (layer, tree, height, index ^ 1);
                        if nodes.get(&other).is_some_and(|old| *old != sibling) { return Err("sibling mismatch"); }
                        new_nodes.push((other, sibling));
                    }
                    value = parent(pk, (layer, tree, 0), 2, height, index, value, sibling);
                }
            }
            if layer + 1 == D {
                if value[..] != pk[16..] { return Err("public root mismatch"); }
                stops.root += 1;
            }
            leaf = (tree & 7) as u32;
            tree >>= H;
        }
        certs.extend(new_certs);
        nodes.extend(new_nodes);
    }
    if !wire.is_empty() { return Err("trailing data"); }
    if stops.cert + stops.node + stops.root != count { return Err("incomplete authentication"); }
    Ok(stops)
}
const FIXTURES: &str = r#"
import hashlib, os, sys, oqs
assert len(os.sched_getaffinity(0)) == 1
names = [name for name in oqs.get_enabled_sig_mechanisms() if ''.join(c for c in name.lower() if c.isalnum()) in ('slhdsapuresha2128f','slhdsasha2128f')]
assert names, 'FIPS 205 pure SLH-DSA-SHA2-128f required'
with os.fdopen(3, 'wb') as out, oqs.Signature(names[0]) as signer, oqs.Signature(names[0]) as verifier:
    pk = signer.generate_keypair()
    assert len(pk) == 32
    sys.stderr.write(f'liboqs scheme={names[0]} cpu={min(os.sched_getaffinity(0))}\n')
    out.write(pk)
    for i in range(int(sys.argv[1])):
        msg = hashlib.sha256(b'Sitoshi/SLH128f/shared-payment/v1' + i.to_bytes(4,'big')).digest()
        sig = signer.sign(msg)
        assert len(sig) == 17088 and verifier.verify(msg, sig, pk)
        out.write(msg + sig)
"#;
fn negative_controls(pk: &PublicKey, msgs: &[[u8; 32]], mode: u8, wire: &[u8], second_start: usize) {
    assert!(verify(pk, msgs, mode, &wire[..wire.len()-1]).is_err());
    let mut longer = wire.to_vec(); longer.push(0);
    assert!(verify(pk, msgs, mode, &longer).is_err());
    let mut changed_key = *pk; changed_key[31] ^= 1;
    assert!(verify(&changed_key, msgs, mode, wire).is_err());
    let mut reordered = msgs.to_vec(); reordered.swap(0, 1);
    assert!(verify(pk, &reordered, mode, wire).is_err());
    // Payment 1 seeds the cache. Corrupt payment 2's FORS secret and check it still has to authenticate.
    let mut damaged = wire.to_vec(); damaged[second_start + 16] ^= 1;
    assert!(verify(pk, msgs, mode, &damaged).is_err());
    assert!(verify(pk, msgs, (mode+1)%3, wire).is_err());
    assert!(verify(pk, &msgs[..msgs.len()-1], mode, wire).is_err());
}
fn main() {
    // Save the captured output pipe on fd 3 before directing Python and native stdout to stderr.
    let fixtures = Command::new("sh")
        .args(["-c", r#"exec python3 -c "$1" "$2" 3>&1 1>&2"#, "fixture-generator", FIXTURES])
        .arg(FIXTURE_COUNT.to_string())
        .output()
        .expect("start liboqs fixture generator");
    eprint!("{}", String::from_utf8_lossy(&fixtures.stderr));
    assert!(fixtures.status.success(), "fixture generation failed");
    let mut input = fixtures.stdout.as_slice();
    assert_eq!(input.len(), 32 + FIXTURE_COUNT * (32 + SIGNATURE), "unexpected fixture byte count");
    let pk: PublicKey = take(&mut input, 32).unwrap().try_into().unwrap();
    let mut messages = Vec::<[u8; 32]>::new();
    let mut sigs = Vec::new();
    for _ in 0..FIXTURE_COUNT {
        messages.push(take(&mut input, 32).unwrap().try_into().unwrap());
        sigs.push(take(&mut input, SIGNATURE).unwrap());
    }
    assert!(input.is_empty());
    assert_eq!(messages.iter().collect::<HashSet<_>>().len(), messages.len());
    for n in [16, 64, 256, 1024] {
        let msgs = &messages[..n];
        let frames: Vec<_> = (0..3).map(|m| encode(m, &pk, msgs, &sigs[..n])).collect();
        assert_eq!(frames[0].len(), 5 + n * SIGNATURE);
        assert!(frames[2].len() <= frames[1].len() && frames[1].len() <= frames[0].len());
        let mut samples: [Vec<u128>; 3] = Default::default();
        let mut counts: [Stops; 3] = Default::default();
        for pass in 0..3 {
            for offset in 0..3 {
                let mode = (pass + offset) % 3;
                let start = Instant::now();
                let stops = black_box(verify(&pk, msgs, mode as u8, black_box(&frames[mode]))).expect("detached verification");
                samples[mode].push(start.elapsed().as_nanos());
                if pass > 0 { assert_eq!(counts[mode], stops); }
                counts[mode] = stops;
            }
        }
        assert_eq!(counts[0].root, n);
        assert!(counts[1].cert > 0 && counts[2].node > 0);
        for mode in 0..3 {
            if n == 16 { negative_controls(&pk, msgs, mode as u8, &frames[mode], 5+SIGNATURE); }
            let mut sorted = samples[mode].clone(); sorted.sort_unstable();
            println!("{{\"payments\":{},\"mode\":{},\"frame_B\":{},\"saved_vs_full_B\":{},\"verify_elapsed_ns\":{:?},\"median_verify_ms\":{:.6},\"root_checks\":{},\"certificate_matches\":{},\"node_matches\":{}}}", n, mode, frames[mode].len(), frames[0].len()-frames[mode].len(), samples[mode], sorted[1] as f64/1e6, counts[mode].root, counts[mode].cert, counts[mode].node);
        }
    }
    println!("{{\"status\":\"verified\",\"scope\":\"One synthetic public key. Bytes include mode and count. Public key, ordered digests and Bitcoin transaction framing are external. Times include fresh verifier caches and OpenSSL one-shot SHA256 calls. No consensus work charge measured.\"}}");
}
