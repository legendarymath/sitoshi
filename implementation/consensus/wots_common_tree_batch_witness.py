"""Measure a shared Merkle proof over individually verified WOTS+ signatures.

Run: python3 implementation/consensus/wots_common_tree_batch_witness.py
The keys are public deterministic test fixtures. Every leaf signs exactly one digest,
including when the same leaf occurs in different timing panels. This tests one
precommitted tree. Independent wallet roots offer no shared authentication path.
"""
import hashlib
import json
import os
import platform
import subprocess
import tempfile
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
OUTPUT = ROOT / 'benchmarks' / 'wots_common_tree_batch_witness.json'
RUST = r'''
use std::{env, fs, path::Path};
use std::convert::TryInto;
use std::os::raw::{c_int, c_long};

type Hash = [u8; 32];
type Address = [u32; 8];
type Input = (usize, Hash);
const HEIGHT: usize = 10;
const COUNT: usize = 1 << HEIGHT;
const CHAINS: usize = 67;
const OPENING: usize = CHAINS * 32;
const PUBLIC_SEED: Hash = [0x35; 32];
const TEST_SECRET: Hash = [0x91; 32];
#[link(name="crypto")]
extern "C" { fn SHA256(p: *const u8, n: usize, out: *mut u8) -> *mut u8; }
#[repr(C)] struct Timespec { sec: c_long, ns: c_long }
extern "C" { fn clock_gettime(clock: c_int, ts: *mut Timespec) -> c_int; }
fn cpu_ns() -> u64 {
    let mut t = Timespec {sec:0, ns:0};
    assert_eq!(unsafe {clock_gettime(3, &mut t)}, 0); // Linux CLOCK_THREAD_CPUTIME_ID
    t.sec as u64 * 1_000_000_000 + t.ns as u64
}
fn sha(data: &[u8]) -> Hash {
    let mut out = [0;32];
    assert!(!unsafe {SHA256(data.as_ptr(), data.len(), out.as_mut_ptr())}.is_null());
    out
}
fn message(index: usize) -> Hash {
    let mut pre = b"Sitoshi/bench/WOTS/input".to_vec();
    pre.extend_from_slice(&(index as u32).to_be_bytes()); sha(&pre)
}
// RFC 8391 SHA2 n=32 domains, addresses, masked chains and L-tree compression.
// The experiment signs the supplied digest directly. It has no XMSS signature envelope.
fn prf(seed: &Hash, addr: Address, km: u32) -> Hash {
    let mut buf = [0;96]; buf[31] = 3; buf[32..64].copy_from_slice(seed);
    for (i, word) in addr[..7].iter().enumerate() {
        buf[64+4*i..68+4*i].copy_from_slice(&word.to_be_bytes());
    }
    buf[92..96].copy_from_slice(&km.to_be_bytes()); sha(&buf)
}
fn parent(left: &Hash, right: &Hash, addr: Address) -> Hash {
    let mut buf = [0;128]; buf[31] = 1;
    buf[32..64].copy_from_slice(&prf(&PUBLIC_SEED, addr, 0));
    let lm = prf(&PUBLIC_SEED, addr, 1); let rm = prf(&PUBLIC_SEED, addr, 2);
    for i in 0..32 { buf[64+i] = left[i]^lm[i]; buf[96+i] = right[i]^rm[i]; }
    sha(&buf)
}
fn step(value: Hash, addr: Address) -> Hash {
    let mut buf = [0;96]; buf[32..64].copy_from_slice(&prf(&PUBLIC_SEED, addr, 0));
    let mask = prf(&PUBLIC_SEED, addr, 1);
    for i in 0..32 { buf[64+i] = value[i]^mask[i]; } sha(&buf)
}
fn digits(msg: &Hash) -> [u8; CHAINS] {
    let mut out = [0;CHAINS]; let mut sum = 0u16;
    for (i, b) in msg.iter().enumerate() {
        out[2*i] = b >> 4; out[2*i+1] = b & 15;
        sum += 30 - out[2*i] as u16 - out[2*i+1] as u16;
    }
    for j in 0..3 { out[64+j] = ((sum >> (8-4*j)) & 15) as u8; } out
}
fn ots_addr(leaf: usize, chain: usize) -> Address {
    [0,0,0,0,leaf as u32,chain as u32,0,0]
}
fn ltree(leaf: usize, mut peaks: Vec<Hash>) -> Hash {
    let mut h = 0;
    while peaks.len() > 1 {
        let mut next = Vec::with_capacity((peaks.len()+1)/2);
        for (i, pair) in peaks.chunks(2).enumerate() {
            next.push(if pair.len()==1 { pair[0] } else {
                parent(&pair[0], &pair[1], [0,0,0,1,leaf as u32,h,i as u32,0])
            });
        }
        peaks = next; h += 1;
    } peaks[0]
}
fn tree_parent(h: usize, index: usize, left: &Hash, right: &Hash) -> Hash {
    parent(left, right, [0,0,0,2,0,(h-1) as u32,index as u32,0])
}
fn make_leaf(leaf: usize) -> (Hash, Vec<u8>) {
    let ds = digits(&message(leaf)); let mut peaks = Vec::with_capacity(CHAINS);
    let mut signature = Vec::with_capacity(OPENING);
    for (chain, &d) in ds.iter().enumerate() {
        let mut addr = ots_addr(leaf, chain); let mut v = prf(&TEST_SECRET, addr, 0);
        for j in 0..=15 { if j == d { signature.extend_from_slice(&v); }
            if j < 15 { addr[6]=j as u32; v=step(v,addr); }
        } peaks.push(v);
    } (ltree(leaf, peaks),signature)
}
fn recover(leaf: usize, msg: &Hash, signature: &[u8]) -> Hash {
    let mut peaks = Vec::with_capacity(CHAINS);
    for (chain, (&d, start)) in digits(msg).iter().zip(signature.chunks_exact(32)).enumerate() {
        let mut v: Hash = start.try_into().unwrap(); let mut addr = ots_addr(leaf,chain);
        for j in d..15 { addr[6]=j as u32; v=step(v,addr); } peaks.push(v);
    } ltree(leaf,peaks)
}
// Producer emits the roots of unselected subtrees in left-to-right order.
fn frontier(h: usize, pos: usize, ids: &[usize], tree: &[Vec<Hash>], out: &mut Vec<u8>) {
    if ids.is_empty() { out.extend_from_slice(&tree[h][pos]); return; }
    if h==0 { return; } let mid=(2*pos+1) << (h-1);
    let k=ids.partition_point(|&i| i<mid);
    frontier(h-1,2*pos,&ids[..k],tree,out); frontier(h-1,2*pos+1,&ids[k..],tree,out);
}
fn take<'a>(src: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    if src.len()<n { return None; } let (first,rest)=src.split_at(n); *src=rest; Some(first)
}
// Consumer scans the public leaf positions. It has no access to the producer's tree.
fn rebuild(h: usize, pos: usize, leaves: &mut &[(usize,Hash)], wire: &mut &[u8]) -> Option<Hash> {
    let end=(pos+1)<<h;
    if leaves.first().map_or(true, |p| p.0>=end) { return take(wire,32)?.try_into().ok(); }
    if h==0 { let (item,rest)=leaves.split_first()?; if item.0!=pos { return None; }
        *leaves=rest; return Some(item.1); }
    let left=rebuild(h-1,2*pos,leaves,wire)?; let right=rebuild(h-1,2*pos+1,leaves,wire)?;
    Some(tree_parent(h,pos,&left,&right))
}
fn verify(root: &Hash, inputs: &[Input], mut wire: &[u8], packed: bool) -> bool {
    if inputs.is_empty() || inputs.last().unwrap().0>=COUNT || inputs.windows(2).any(|p| p[0].0>=p[1].0) { return false; }
    let mut leaves=Vec::with_capacity(if packed { inputs.len() } else {0});
    for (index,msg) in inputs {
        let sig=match take(&mut wire,OPENING) {Some(s)=>s,None=>return false};
        let mut node=recover(*index,msg,sig);
        if packed { leaves.push((*index,node)); continue; }
        let mut pos=*index;
        for h in 1..=HEIGHT {
            let sib: &Hash=match take(&mut wire,32) {Some(s)=>s.try_into().unwrap(),None=>return false};
            node=if pos%2==0 {tree_parent(h,pos/2,&node,sib)} else {tree_parent(h,pos/2,sib,&node)}; pos/=2;
        } if node!=*root {return false;}
    }
    if packed {let mut pending=leaves.as_slice(); if rebuild(HEIGHT,0,&mut pending,&mut wire)!=Some(*root) || !pending.is_empty() {return false;}}
    wire.is_empty()
}
fn main() {
    let args: Vec<_>=env::args().collect(); let dir=Path::new(&args[1]);
    assert_eq!(&sha(b"abc")[..4], &[0xba,0x78,0x16,0xbf]);
    assert_eq!(&digits(&[0;32])[64..], &[3,12,0]); assert_eq!(&digits(&[255;32])[64..], &[0,0,0]);
    let (leaves,sigs): (Vec<_>,Vec<_>)=(0..COUNT).map(make_leaf).unzip(); let mut tree=vec![leaves];
    for h in 1..=HEIGHT { let level=tree[h-1].chunks_exact(2).enumerate().map(|(i,p)| tree_parent(h,i,&p[0],&p[1])).collect(); tree.push(level); }
    let root=tree[HEIGHT][0]; fs::write(dir.join("root.bin"),root).unwrap();
    for n in [16usize,64,256,1024] { for layout in ["consecutive","spread"] {
        if n==COUNT && layout=="spread" { continue; }
        let mut ids:Vec<_>=(0..n).map(|i| if layout=="consecutive" {i} else {i*(COUNT/n)}).collect(); ids.sort_unstable();
        let inputs:Vec<_>=ids.iter().map(|&i|(i,message(i))).collect();
        let mut separate=Vec::new(); let mut packed=Vec::new();
        for &id in &ids { separate.extend_from_slice(&sigs[id]); packed.extend_from_slice(&sigs[id]);
            for h in 0..HEIGHT { separate.extend_from_slice(&tree[h][(id>>h)^1]); }
        } frontier(HEIGHT,0,&ids,&tree,&mut packed);
        let mut times=[[0u64;2];4];
        for round in 0..4 { for mode in [round%2,1-round%2] {
            let bytes=if mode==0 {&separate} else {&packed}; let start=cpu_ns();
            let valid=verify(&root,&inputs,bytes,mode==1); times[round][mode]=cpu_ns()-start; assert!(valid);
        }}
        if n==16 { for (mode,bytes) in [(false,&separate),(true,&packed)] {
            let mut changed=bytes.clone(); changed[0]^=1; assert!(!verify(&root,&inputs,&changed,mode));
            changed=bytes.clone(); *changed.last_mut().unwrap()^=1; assert!(!verify(&root,&inputs,&changed,mode));
            assert!(!verify(&root,&inputs,&bytes[..bytes.len()-1],mode));
            changed=bytes.clone(); changed.push(0); assert!(!verify(&root,&inputs,&changed,mode));
            let mut wrong=inputs.clone(); wrong[0].1[0]^=1; assert!(!verify(&root,&wrong,bytes,mode));
            wrong=inputs.clone(); wrong[1]=wrong[0]; assert!(!verify(&root,&wrong,bytes,mode));
        }}
        fs::write(dir.join(format!("{}-{}-separate",n,layout)),&separate).unwrap();
        fs::write(dir.join(format!("{}-{}-packed",n,layout)),&packed).unwrap();
        println!("{{\"n\":{},\"layout\":\"{}\",\"opening_B\":{},\"cpu_ns_separate_packed\":{:?}}}",n,layout,n*sigs[0].len(),times);
    }}
}
'''


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    return b'\xfe' + n.to_bytes(4, 'little')


def item(data):
    return compact(len(data)) + data


def digest(i):
    return hashlib.sha256(b'Sitoshi/bench/WOTS/input' + i.to_bytes(4, 'big')).digest()


def weight(body, stacks):
    # body contains input count through outputs. Version and locktime add eight bytes.
    stripped = 8 + len(body)
    witnesses = b''.join(compact(len(s)) + b''.join(item(x) for x in s) for s in stacks)
    return 4 * stripped + 2 + len(witnesses)


def block_shape(n, wire, packed):
    # Size fixture only. Its synthetic signatures do not authorize Bitcoin transactions.
    # One fresh output per input. The aggregate uses the first input's witness stack.
    inputs = b''.join(digest(i) + bytes(4) + b'\x00' + b'\xff'*4 for i in range(n))
    outputs = b''.join((1000).to_bytes(8, 'little') + item(b'\x53\x20' + digest(i)) for i in range(n))
    if packed:
        stacks = [[wire]] + [[] for _ in range(n-1)]
    else:
        width, rem = divmod(len(wire), n)
        check(rem == 0, 'unequal independent proofs')
        stacks = [[wire[i:i+width]] for i in range(0, len(wire), width)]
    tx = weight(compact(n) + inputs + compact(n) + outputs, stacks)
    coinbase_input = bytes(32) + b'\xff'*4 + item(b'\x02\xc8\x00') + b'\xff'*4
    commitment_output = bytes(8) + item(bytes.fromhex('6a24aa21a9ed') + bytes(32))
    cb = weight(b'\x01' + coinbase_input + b'\x01' + commitment_output, [[bytes(32)]])
    def total(k):
        return 320 + 4*len(compact(k+1)) + cb + k*tx
    k = max(0, (4000000 - 320 - cb) // tx)
    while total(k) > 4000000:
        k -= 1
    check(total(k) <= 4000000 < total(k+1), 'block crossing')
    return {'serialized_tx_WU': tx, 'coinbase_WU': cb, 'whole_batches_per_block': k,
            'payments_per_block': n*k, 'modeled_payments_per_s_at_600_s': n*k/600,
            'modeled_batch_transactions_per_s_at_600_s': k/600}


def ml_control():
    # Same 1,024 digest values as the Rust fixture, ordered by leaf index.
    messages = [digest(i) for i in range(1024)]
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        signatures = [signer.sign(msg) for msg in messages]
        with oqs.Signature('ML-DSA-44') as verifier:
            check(all(verifier.verify(m, s, pk) for m, s in zip(messages, signatures)), 'ML control')
            check(not verifier.verify(messages[1], signatures[0], pk), 'ML message binding')
    sizes = [len(s) for s in signatures]
    return {'algorithm': 'SIT-BIP-0002 ML-DSA-44 primitive', 'key_B': len(pk),
            'verified_signatures': len(sizes), 'signature_sizes_B': sorted(set(sizes)),
            'signature_payload_B_by_consecutive_input_count': {n: sum(sizes[:n]) for n in (16,64,256,1024)},
            'scope': 'Same public key for all inputs. Signature payload only. Key disclosure, script, transaction framing and verifier charges excluded.'}


def main():
    from statistics import median
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        src, exe = work/'wots.rs', work/'wots'
        src.write_text(RUST, encoding='utf-8')
        subprocess.run(['rustc','--edition=2021','-O',str(src),'-o',str(exe)], check=True)
        run = subprocess.run([str(exe),tmp], capture_output=True, text=True)
        check(run.returncode == 0, run.stderr[-4000:])
        rows = [json.loads(line) for line in run.stdout.splitlines()]
        expected = {(n,layout) for n in (16,64,256) for layout in ('consecutive','spread')} | {(1024,'consecutive')}
        check(len(rows) == len(expected) and {(r['n'],r['layout']) for r in rows} == expected, 'panel coverage')
        root_hex = (work/'root.bin').read_bytes().hex()
        for row in rows:
            n, layout = row['n'], row['layout']
            # Independent bottom-up count of external siblings checks the recursive encoder.
            live = set(range(n)) if layout == 'consecutive' else set(range(0,1024,1024//n))
            siblings = 0
            for _ in range(10):
                siblings += sum((i^1) not in live for i in live)
                live = {i//2 for i in live}
            samples = row['cpu_ns_separate_packed']
            check(len(samples)==4 and all(len(p)==2 and min(p)>0 for p in samples), 'timing pairs')
            row['median_paired_packed_over_separate_cpu'] = median(p[1]/p[0] for p in samples)
            for idx, mode in enumerate(('separate','packed')):
                data = (work/f'{n}-{layout}-{mode}').read_bytes()
                path_bytes = len(data)-row['opening_B']
                check(path_bytes == 32*(10*n if mode=='separate' else siblings), 'authentication bytes')
                row[mode] = {'wire_B':len(data), 'authentication_B':path_bytes,
                             'strictly_below_50000_B':len(data)<50000,
                             'wire_sha256':hashlib.sha256(data).hexdigest(),
                             'median_single_core_verify_ms':median(p[idx] for p in samples)/1e6,
                             'weight_fixture':block_shape(n,data,mode=='packed')}
            row['authentication_bytes_removed'] = row['separate']['wire_B']-row['packed']['wire_B']
        dataset = {'status':'PASS', 'root_hex':root_hex, 'rows':rows, 'ml_dsa_control':ml_control(),
                   'cpu_affinity':[cpu], 'machine':platform.machine(),
                   'rustc':subprocess.check_output(['rustc','--version'],text=True).strip(),
                   'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                   'timing':'Linux thread CPU ns. Four alternating-order pairs. Includes byte parsing, WOTS+ recovery and root checks. Excludes key generation, signing, disk I/O and transaction hashing.',
                   'scope':'Single precommitted height-10 tree, SHA-256 WOTS+ with radix 16. Public input indices and messages are supplied by the verifier caller. The 1,024-input layouts coincide. Proof bytes exclude that public statement. This is an authentication multiproof, with no FRI or STARK layer. The stateful signer still requires one digest per leaf. Block figures describe hypothetical BIP141 serialization with an implicit consecutive index schedule or externally supplied positions. They exclude any added index encoding, CPU charge and relay-policy limits. No Bitcoin Core acceptance test.'}
    OUTPUT.parent.mkdir(exist_ok=True)
    raw = (json.dumps(dataset,indent=2,sort_keys=True)+'\n').encode()
    with tempfile.NamedTemporaryFile(dir=OUTPUT.parent, delete=False) as f:
        tmp_name = f.name
        try:
            f.write(raw); f.flush(); os.fsync(f.fileno())
        except BaseException:
            f.close(); os.unlink(tmp_name); raise
    try:
        os.replace(tmp_name,OUTPUT)
    finally:
        if os.path.exists(tmp_name):
            os.unlink(tmp_name)
    print(json.dumps({'status':'PASS','dataset':str(OUTPUT.relative_to(ROOT)),
                      'sha256':hashlib.sha256(raw).hexdigest(),
                      'rows':[{k:r[k] for k in ('n','layout','opening_B','authentication_bytes_removed')} |
                              {'packed_B':r['packed']['wire_B'],'packed_verify_ms':r['packed']['median_single_core_verify_ms']} for r in rows]}))


if __name__ == '__main__':
    main()
