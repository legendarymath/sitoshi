"""Compare FRI opening schedules for the two secret-dependent BIP-32 blocks.

All inputs are public fixtures. The openings reveal evaluations of witness
columns. This benchmark implements neither masking nor the SHA transition AIR.
Run from any directory with Python 3, Z3, rustc and OpenSSL libcrypto.
"""
import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
P = (1 << 64) - (1 << 32) + 1
MASK = (1 << 64) - 1
N = 1024
ROWS = 128
QUERIES = 32
LAYERS = 7
DOMAIN = b'Sitoshi/SR1/schedule-FRI/fixture/v1'
WIDTH = {1: 2, 2: 2, 3: 4}


def sha(data):
    return hashlib.sha256(data).digest()


def le(value, width=8):
    return value.to_bytes(width, 'little')


def root_of_unity(n):
    root = pow(7, (P - 1) // n, P)
    assert pow(root, n // 2, P) == P - 1
    return root


def field_challenge(state, label):
    counter = 0
    while True:
        value = int.from_bytes(sha(state + label + le(counter, 4))[:8], 'little')
        if 0 < value < P:
            return value
        counter += 1


def indices(state, last):
    state = sha(b'E' + state + le(last))
    selected = set()
    counter = 0
    while len(selected) < QUERIES:
        digest = sha(state + b'Q' + le(counter, 4))
        selected.add(int.from_bytes(digest[:2], 'little') % (N // 2))
        counter += 1
    return sorted(selected)


def schedule(payload):
    assert len(payload) == 64
    block = payload + b'\x80' + bytes(47) + ((128 + 64) * 8).to_bytes(16, 'big')
    words = [int.from_bytes(block[i:i + 8], 'big') for i in range(0, 128, 8)]
    def rotate(x, r):
        return ((x >> r) | (x << (64 - r))) & MASK
    for i in range(16, 80):
        x, y = words[i - 15], words[i - 2]
        s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        words.append((words[i - 16] + s0 + words[i - 7] + s1) & MASK)
    return words + [0] * (ROWS - len(words))


def extend(rows):
    # Inverse DFT on the trace domain, then Horner evaluation on its extension.
    inverse_root = pow(root_of_unity(ROWS), P - 2, P)
    inverse_rows = pow(ROWS, P - 2, P)
    coeffs = []
    for k in range(ROWS):
        factor = pow(inverse_root, k, P)
        value = 0
        for sample in reversed(rows):
            value = (value * factor + sample) % P
        coeffs.append(value * inverse_rows % P)
    extended = []
    point, omega = 1, root_of_unity(N)
    for _ in range(N):
        value = 0
        for coefficient in reversed(coeffs):
            value = (value * point + coefficient) % P
        extended.append(value)
        point = point * omega % P
    assert extended[::N // ROWS] == rows
    return extended


def fixture(number):
    seed = hashlib.sha512(b'Sitoshi public schedule fixture ' + bytes([number])).digest()
    key = b'Bitcoin seed'.ljust(128, b'\0')
    inner = hashlib.sha512(bytes(x ^ 0x36 for x in key) + seed).digest()
    full = hashlib.sha512(bytes(x ^ 0x5c for x in key) + inner).digest()
    assert full == hmac.digest(b'Bitcoin seed', seed, 'sha512')
    columns = []
    for payload in (seed, inner):
        words = schedule(payload)
        columns.append(extend([w & 0xffffffff for w in words]))
        columns.append(extend([w >> 32 for w in words]))
    return columns


def tree_for(columns):
    half = len(columns[0]) // 2
    leaves = [b''.join(le(col[j]) for j in (i, i + half) for col in columns) for i in range(half)]
    tree = [[sha(b'L' + leaf) for leaf in leaves]]
    while len(tree[-1]) > 1:
        level = tree[-1]
        tree.append([sha(b'N' + level[i] + level[i + 1]) for i in range(0, len(level), 2)])
    return leaves, tree


def open_layer(leaves, tree, positions):
    out = bytearray(b''.join(leaves[i] for i in positions))
    for level in tree[:-1]:
        selected = set(positions)
        for i in positions:
            if (i ^ 1) not in selected:
                out.extend(level[i ^ 1])
        positions = sorted({i // 2 for i in positions})
    return out


def prove(mode, columns, high_degree_control=False):
    assert len(columns) == WIDTH[mode]
    state = sha(DOMAIN + bytes([mode]))
    roots, layers = [], []
    for layer in range(LAYERS):
        leaves, tree = tree_for(columns)
        root = tree[-1][0]
        roots.append(root)
        layers.append((leaves, tree))
        state = sha(b'R' + state + root)
        if layer == 0:
            alpha = field_challenge(state, b'A')
            powers = [pow(alpha, j, P) for j in range(len(columns))]
            values = [sum(c * a for c, a in zip(row, powers)) % P for row in zip(*columns)]
        else:
            values = columns[0]
        beta = field_challenge(state, b'B')
        half = len(leaves)
        inv_x, inv_omega = 1, pow(root_of_unity(2 * half), P - 2, P)
        folded = []
        for i in range(half):
            a, b = values[i], values[i + half]
            folded.append(((a + b) + beta * inv_x * (a - b)) * ((P + 1) // 2) % P)
            inv_x = inv_x * inv_omega % P
        columns = [folded]
    assert len(folded) == 8
    assert (len(set(folded)) > 1) == high_degree_control
    last = folded[0]
    queries = indices(state, last)
    wire = bytearray(b'SFR1' + bytes([mode]) + b''.join(roots) + le(last))
    for leaves, tree in layers:
        positions = sorted({q % len(leaves) for q in queries})
        wire.extend(open_layer(leaves, tree, positions))
    return bytes(wire), roots[0]


# The native reader has its own parser, transcript, Merkle reconstruction and
# folding arithmetic. Its only inputs are the bytes, the expected mode and an
# independently supplied first root. It never imports the Python prover.
VERIFIER = r'''
use std::{collections::{BTreeMap, BTreeSet}, env, fs, time::Instant};
const P:u64 = 0xffffffff00000001;
const DOMAIN:&[u8] = b"Sitoshi/SR1/schedule-FRI/fixture/v1";
type Hash = [u8;32];
type ResultT<T> = Result<T, &'static str>;
#[link(name="crypto")]
extern "C" { fn SHA256(data:*const u8, len:usize, md:*mut u8)->*mut u8; }
fn hash(parts:&[&[u8]])->Hash {
    let data = parts.concat(); let mut out = [0;32];
    unsafe { SHA256(data.as_ptr(),data.len(),out.as_mut_ptr()); } out
}
fn add(x:u64,y:u64)->u64 { ((x as u128+y as u128)%P as u128) as u64 }
fn mul(x:u64,y:u64)->u64 { ((x as u128*y as u128)%P as u128) as u64 }
fn pow(mut x:u64,mut y:u64)->u64 {
    let mut a=1; while y>0 { if y&1==1 { a=mul(a,x); } x=mul(x,x); y>>=1; } a
}
fn challenge(t:&Hash,label:&[u8])->u64 {
    for i in 0u32.. { let d=hash(&[t,label,&i.to_le_bytes()]);
        let v=u64::from_le_bytes(d[..8].try_into().unwrap()); if v>0 && v<P { return v; }
    } unreachable!()
}
struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self,n:usize)->ResultT<&'a [u8]> {
        if n>self.0.len() {return Err("truncated");} let (a,b)=self.0.split_at(n); self.0=b; Ok(a)
    }
    fn digest(&mut self)->ResultT<Hash> {Ok(self.take(32)?.try_into().unwrap())}
}
fn word(bytes:&[u8])->ResultT<u64> {
    let v=u64::from_le_bytes(bytes.try_into().map_err(|_|"word length")?);
    if v>=P {Err("field encoding")} else {Ok(v)}
}
fn authenticate(mut nodes:BTreeMap<usize,Hash>,mut count:usize,r:&mut Reader,root:Hash)->ResultT<()> {
    while count>1 {
        let mut next=BTreeMap::new();
        for (&i,&a) in &nodes {
            if next.contains_key(&(i/2)) {continue;}
            let b=match nodes.get(&(i^1)) {Some(v)=>*v,None=>r.digest()?};
            let parent=if i&1==0 {hash(&[b"N",&a,&b])} else {hash(&[b"N",&b,&a])};
            next.insert(i/2,parent);
        }
        nodes=next; count/=2;
    }
    if nodes.get(&0)==Some(&root) {Ok(())} else {Err("merkle")}
}
fn mix(row:&[u8],alpha:u64)->ResultT<u64> {
    let mut acc=0;
    for part in row.rchunks_exact(8) {acc=add(mul(acc,alpha),word(part)?);}
    Ok(acc)
}
fn verify(data:&[u8],mode:u8,pin:&[u8])->ResultT<()> {
    let mut r=Reader(data);
    if r.take(4)?!=b"SFR1" || r.take(1)?!=[mode] {return Err("header");}
    let width=match mode {1|2=>2,3=>4,_=>return Err("mode")};
    let mut t=hash(&[DOMAIN,&[mode]]); let mut roots=Vec::new();
    let mut betas=Vec::new(); let mut alpha=0;
    for layer in 0..7 {
        let root=r.digest()?;
        if layer==0 && root.as_slice()!=pin {return Err("statement root");}
        roots.push(root); t=hash(&[b"R",&t,&root]);
        if layer==0 {alpha=challenge(&t,b"A");} betas.push(challenge(&t,b"B"));
    }
    let last=word(r.take(8)?)?; t=hash(&[b"E",&t,&last.to_le_bytes()]);
    let mut qs=BTreeSet::new();
    for i in 0u32.. {
        let d=hash(&[&t,b"Q",&i.to_le_bytes()]);
        qs.insert(u16::from_le_bytes([d[0],d[1]]) as usize % 512);
        if qs.len()==32 {break;}
    }
    let mut expected=BTreeMap::<usize,u64>::new();
    for layer in 0..7 {
        let half=512usize>>layer; let bytes=8*if layer==0 {width} else {1};
        let positions:BTreeSet<_>=qs.iter().map(|q|q%half).collect();
        let inv_root=pow(7,(P-1)-(P-1)/(2*half) as u64);
        let mut nodes=BTreeMap::new(); let mut next=BTreeMap::new();
        for i in positions {
            let leaf=r.take(2*bytes)?; nodes.insert(i,hash(&[b"L",leaf]));
            let a=mix(&leaf[..bytes],alpha)?; let b=mix(&leaf[bytes..],alpha)?;
            for (j,value) in [(i,a),(i+half,b)] {
                if let Some(&v)=expected.get(&j) {if v!=value {return Err("fold");}}
            }
            let odd=mul(add(a,P-b),pow(inv_root,i as u64));
            let folded=mul(add(add(a,b),mul(betas[layer],odd)),P/2+1);
            next.insert(i,folded);
        }
        authenticate(nodes,half,&mut r,roots[layer])?; expected=next;
    }
    if expected.values().any(|&v|v!=last) {return Err("final degree");}
    if !r.0.is_empty() {return Err("trailing bytes");} Ok(())
}
fn run()->ResultT<()> {
    let a:Vec<_>=env::args().collect(); if a.len()!=4 {return Err("arguments");}
    let data=fs::read(&a[1]).map_err(|_|"proof file")?;
    let pin=fs::read(&a[2]).map_err(|_|"root file")?;
    let mode=a[3].parse().map_err(|_|"mode argument")?;
    verify(&data,mode,&pin)?;
    let mut ns=Vec::new(); for _ in 0..9 {
        let start=Instant::now(); verify(std::hint::black_box(&data),mode,&pin)?;
        ns.push(start.elapsed().as_nanos());
    }
    ns.sort_unstable(); println!("{}",ns[4]); Ok(())
}
fn main() {if let Err(e)=run() {eprintln!("{}",e); std::process::exit(1);}}
'''


def native(binary, directory, mode, proof, root, error=None):
    wire, pin = directory / 'opening.bin', directory / 'root.bin'
    wire.write_bytes(proof)
    pin.write_bytes(root)
    result = subprocess.run([str(binary), str(wire), str(pin), str(mode)], capture_output=True, text=True)
    if error is not None:
        assert result.returncode == 1 and result.stderr.strip() == error, (result.returncode, result.stderr, error)
        return None
    result.check_returncode()
    return int(result.stdout.strip())


def formal_checks():
    # FIPS 205 SHA2-128s WOTS+ uses 32 base-16 message digits and 3 checksum digits.
    m, n = ([z3.Int(f'{name}{i}') for i in range(32)] for name in ('m', 'n'))
    c, d = ([z3.Int(f'{name}{i}') for i in range(3)] for name in ('c', 'd'))
    solver = z3.Solver()
    for x in m + n + c + d:
        solver.add(x >= 0, x < 16)
    weights = [256, 16, 1]
    for digits, checks in ((m, c), (n, d)):
        solver.add(z3.Sum(digits) + z3.Sum([w*x for w, x in zip(weights, checks)]) == 480)
    solver.add(*[b >= a for a, b in zip(m, n)], z3.Sum(n) > z3.Sum(m))
    assert solver.check() == z3.sat
    solver.add(*[b >= a for a, b in zip(c, d)])
    assert solver.check() == z3.unsat
    # Two canonical 32-bit limbs preserve even the words above the field modulus.
    a, b, c0, d0 = z3.Ints('limb_a limb_b limb_c limb_d')
    solver = z3.Solver()
    for x in (a, b, c0, d0):
        solver.add(0 <= x, x < 2**32)
    solver.add(a + 2**32*b == c0 + 2**32*d0, z3.Or(a != c0, b != d0))
    assert solver.check() == z3.unsat
    return {'WOTS_without_checksum_order': 'sat', 'WOTS_with_checksum_order': 'unsat', 'schedule_limb_collision': 'unsat'}


def released_files():
    directory = ROOT / 'specs/releases'
    expected = {f'Sitoshi-PQ-BTC-v0.{i}.pdf' for i in range(1, 8)}
    actual = {}
    for line in (directory / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        hashes = re.findall(r'\b[0-9a-fA-F]{64}\b', line)
        files = re.findall(r'Sitoshi-PQ-BTC-v[0-9.]+\.pdf', line)
        assert len(hashes) == len(files) == 1 and files[0] not in actual, line
        value = hashlib.sha256((directory / files[0]).read_bytes()).hexdigest()
        assert value == hashes[0].lower(), files[0]
        actual[files[0]] = value
    assert expected <= actual.keys()
    assert actual['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
    return actual


def benchmark(directory):
    source, binary = directory / 'verify.rs', directory / 'verify'
    source.write_text(VERIFIER, encoding='utf-8')
    subprocess.run(['rustc', '--edition=2021', '-O', str(source), '-o', str(binary)], check=True)
    results = []
    for number in range(2):
        columns = fixture(number)
        rows = []
        for mode, panel in ((1, columns[:2]), (2, columns[2:]), (3, columns)):
            proof, root = prove(mode, panel)
            ns = native(binary, directory, mode, proof, root)
            native(binary, directory, mode, proof + b'\0', root, 'trailing bytes')
            native(binary, directory, mode, proof[:-1], root, 'truncated')
            bad_root = bytes([root[0] ^ 1]) + root[1:]
            native(binary, directory, mode, proof, bad_root, 'statement root')
            # Change an opened canonical limb, leaving the root intact.
            offset = 5 + LAYERS * 32 + 8
            altered = bytearray(proof)
            encoded = int.from_bytes(altered[offset:offset+8], 'little')
            altered[offset:offset+8] = le((encoded+1) % P)
            native(binary, directory, mode, altered, root, 'merkle')
            rows.append({'mode': mode, 'proof_B': len(proof), 'median_verify_ns': ns, 'sha256': sha(proof).hex()})
        # Add X^128 to a real column. The root and every intermediate opening are
        # authentic. Only the check that the final degree is zero should fail.
        step = pow(root_of_unity(N), ROWS, P)
        altered = [(y + pow(step, i, P)) % P for i, y in enumerate(columns[0])]
        proof, root = prove(3, [altered, *columns[1:]], high_degree_control=True)
        native(binary, directory, 3, proof, root, 'final degree')
        separate = rows[0]['proof_B'] + rows[1]['proof_B']
        joint = rows[2]['proof_B']
        results.append({'fixture': number, 'rows': rows, 'separate_B': separate, 'joint_B': joint, 'saved_B': separate - joint})
    return results


def update_archive(results, directory):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = draft.read_bytes()
    marker = '// SR1-SCHEDULE-FRI-FIXTURES-V1'
    lines = [marker, '== SIT-BIP-0501 research record: opening the two SHA-512 schedules',
             'Turn 1470 counted 112,960 secret AND gates in its master-HMAC circuit. A backend sending one bit per gate per repetition spends at least 14,120 bytes per repetition on that circuit. Turn 1472 separately encoded the two-block carry record in 90 bytes across 32 seed fixtures.',
             'The schedule experiment used two public seeds. Each block contributed low and high 32-bit limbs for its 80 message words. The remaining 48 rows were zero. Each proof used an eightfold evaluation domain, seven binary folds and 32 sampled pair positions. The independent Rust reader checked every opening against its supplied first root and rejected a committed degree-128 control at the final degree check.']
    for result in results:
        lines.append(f"For fixture {result['fixture']}, separate proofs occupied {result['separate_B']:,} bytes together. The joint proof occupied {result['joint_B']:,} bytes.")
    lines += ['The byte counts include roots, terminal value, evaluations and Merkle siblings. The experiment uses base-field challenges and public, unmasked schedules. A recovery proof still needs transition constraints, binding to the funded key, witness privacy and a quantified soundness bound. The 30,000-byte end-to-end target remains open.',
              'The council keeps SIT-BIP-0413 R8.12.1 under review. Turn 1466 observed fresh issuance in 806 of 806 drained-wallet fixtures using ordinary payments to quarantined addresses. Independent Red-Team disposition remains open. Turn 1471 retained 144 bytes of SLH-DSA authentication data within one guarded 4,096-byte worker page. Across four chosen leaves on two synthetic keys, the median paired child-CPU saving was 79.982 ms. Physical signer latency and leakage remain unmeasured.',
              '// END SR1-SCHEDULE-FRI-FIXTURES-V1']
    section = '\n\n'.join(lines).encode()
    normalized = before.replace(b'\r\n', b'\n')
    if marker.encode() in normalized:
        assert section in normalized, 'existing research record differs from this replay'
        candidate = before
    else:
        candidate = before.rstrip(b'\r\n') + b'\n\n' + section + b'\n'
    temp_path = None
    try:
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as tmp:
            temp_path = Path(tmp.name)
            tmp.write(candidate)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp_path), str(directory / 'private.pdf')], check=True)
        if draft.read_bytes() != before:
            raise RuntimeError('archival draft changed during compilation; rerun against current draft')
        if candidate != before:
            os.chmod(temp_path, draft.stat().st_mode & 0o777)
            os.replace(temp_path, draft)
    finally:
        if temp_path is not None:
            temp_path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('verification requires Python assertions')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    # Reproduce the circuit count used for the comparison from the repository.
    baseline = ROOT / 'specs/drafts/sit_bip_0501_r2_linear_backend_floor.py'
    replay = subprocess.run(['python3', str(baseline)], cwd=ROOT, capture_output=True, text=True, check=True)
    assert re.search(r'secret ANDs\s+112960 of 116240', replay.stdout)
    assert re.search(r'witness floor\s+14120 B', replay.stdout)
    proofs = formal_checks()
    releases = released_files()
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        results = benchmark(directory)
        if args.archive:
            update_archive(results, directory)
    print(json.dumps({'status': 'PASS', 'cpu': cpu, 'z3': proofs, 'R2_reproduced_secret_AND': 112960,
                      'public_fixture_results': results, 'manifest_sha256': releases, 'private_archive_checked': args.archive,
                      'timing': 'Median of nine warm native reader calls on one pinned core. File I/O and process startup excluded.',
                      'scope': 'SHA-512 schedule polynomial low degree only. Distinct Fiat-Shamir transcripts sample distinct query sets. No end-to-end seed proof, zero knowledge, post-quantum security estimate or block throughput measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
