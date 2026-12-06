"""Measure a serialized MPC-in-the-head proof for the BIP-32 master chain code.

Run from the repo with Python 3, rustc, and libcrypto. --keep DIR retains the
native verifier, generated Rust source, public chain code, and last proof for
independent replay: DIR/chaincode verify DIR/chaincode.bin DIR/proof.bin

The public statement fixes I_R only. A funded output must independently bind
that statement before this component could establish recovery authority.
"""
import argparse
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import platform
import resource
import shutil
import statistics
import subprocess
import tempfile


RUST = r'''
use std::{env, fs, io::Read};

const REPS: usize = 219;
const MAGIC: &[u8; 8] = b'SCCMITH1';
type Word = [u64; 3];
type Digest = [u8; 32];
type Input = [u8; 64];
@CONSTANTS@

#[link(name = "crypto")]
extern "C" { fn SHA256(data: *const u8, n: usize, out: *mut u8) -> *mut u8; }
fn hash(data: &[u8]) -> Digest {
    let mut out = [0; 32];
    let result = unsafe { SHA256(data.as_ptr(), data.len(), out.as_mut_ptr()) };
    assert!(!result.is_null());
    out
}
fn xor(a: Word, b: Word) -> Word { std::array::from_fn(|i| a[i] ^ b[i]) }
fn rot(a: Word, n: u32) -> Word { a.map(|x| x.rotate_right(n)) }
fn mix(a: Word, b: Word, c: Word) -> Word { xor(xor(a,b),c) }

struct Tape { seed: Digest, counter: u32, block: Digest, pos: usize }
impl Tape {
    fn new(seed: Digest) -> Self { Self { seed, counter: 0, block: [0;32], pos: 32 } }
    fn word(&mut self) -> u64 {
        if self.pos == 32 {
            let mut input = [0u8; 44];
            input[..8].copy_from_slice(b'SCCtape1');
            input[8..40].copy_from_slice(&self.seed);
            input[40..].copy_from_slice(&self.counter.to_be_bytes());
            self.block = hash(&input);
            self.counter += 1;
            self.pos = 0;
        }
        self.pos += 8;
        u64::from_le_bytes(self.block[self.pos-8..self.pos].try_into().unwrap())
    }
}

#[derive(Clone,Copy,PartialEq)]
enum Mode { Plain, Prove, Verify }
struct Circuit<'a> {
    mode: Mode, tapes: [Tape;3], logs: [Vec<u8>;3], neighbor: &'a [u8], gates: usize,
}
impl<'a> Circuit<'a> {
    fn new(mode: Mode, seeds: [Digest;3], neighbor: &'a [u8]) -> Self {
        Self { mode, tapes: seeds.map(Tape::new), logs: Default::default(), neighbor, gates: 0 }
    }
    fn gate(&mut self) -> (Word,u64) {
        let pos = 8*self.gates;
        self.gates += 1;
        let mut masks = [0;3];
        let count = if self.mode == Mode::Verify { 2 } else { 3 };
        for i in 0..count { masks[i] = self.tapes[i].word(); }
        let hint = if self.mode == Mode::Verify {
            u64::from_le_bytes(self.neighbor[pos..pos+8].try_into().unwrap())
        } else { 0 };
        (masks,hint)
    }
    fn active(&self) -> usize { if self.mode == Mode::Verify { 1 } else { 3 } }
    fn record(&mut self, value: Word) {
        for i in 0..self.active() { self.logs[i].extend_from_slice(&value[i].to_le_bytes()); }
    }
    fn product(x: Word, y: Word, masks: Word, i: usize) -> u64 {
        let j = (i+1)%3;
        (x[i]&y[i]) ^ (x[i]&y[j]) ^ (x[j]&y[i]) ^ masks[i] ^ masks[j]
    }
    fn and(&mut self, x: Word, y: Word) -> Word {
        if self.mode == Mode::Plain { self.gates += 1; return [x[0]&y[0];3]; }
        let (masks,hint) = self.gate();
        let mut out = [0,hint,0];
        for i in 0..self.active() { out[i] = Self::product(x,y,masks,i); }
        self.record(out);
        out
    }
    fn add(&mut self, a: Word, b: Word) -> Word {
        if self.mode == Mode::Plain { self.gates += 1; return [a[0].wrapping_add(b[0]);3]; }
        let (masks,hint) = self.gate();
        let mut carry = [0,hint,0];
        assert_eq!(hint & 1, 0, "carry into bit zero");
        let different = xor(a,b);
        // Carry out = a XOR ((a XOR b) AND (a XOR carry in)). Each bit
        // consumes a fresh mask bit. The carry out of bit 63 is discarded.
        for bit in 0..63 {
            let other = xor(a,carry);
            for i in 0..self.active() {
                let nonlinear = Self::product(different,other,masks,i);
                carry[i] |= ((nonlinear ^ a[i]) & (1u64 << bit)) << 1;
            }
        }
        self.record(carry);
        xor(different,carry)
    }
    fn compress(&mut self, state: [Word;8], block: [Word;16]) -> [Word;8] {
        let mut w = [[0u64;3];80];
        w[..16].copy_from_slice(&block);
        for i in 16..80 {
            let x = w[i-15]; let y = w[i-2];
            let s = mix(rot(x,1),rot(x,8),x.map(|v| v>>7));
            let t = mix(rot(y,19),rot(y,61),y.map(|v| v>>6));
            let left = self.add(w[i-16],s);
            let right = self.add(w[i-7],t);
            w[i] = self.add(left,right);
        }
        let [mut a,mut b,mut c,mut d,mut e,mut f,mut g,mut h] = state;
        for i in 0..80 {
            let sigma_e = mix(rot(e,14),rot(e,18),rot(e,41));
            let choose = xor(g,self.and(e,xor(f,g)));
            let sigma_a = mix(rot(a,28),rot(a,34),rot(a,39));
            let majority = xor(a,self.and(xor(a,b),xor(a,c)));
            let p = self.add(h,sigma_e);
            let q = self.add(choose,[K[i];3]);
            let r = self.add(p,q);
            let t1 = self.add(r,w[i]);
            let t2 = self.add(sigma_a,majority);
            h=g; g=f; f=e; e=self.add(d,t1); d=c; c=b; b=a; a=self.add(t1,t2);
        }
        let final_state = [a,b,c,d,e,f,g,h];
        std::array::from_fn(|i| self.add(state[i],final_state[i]))
    }
}

fn pad_state(pad: u8) -> [Word;8] {
    let mut block = [pad;128];
    for (i,b) in b'Bitcoin seed'.iter().enumerate() { block[i] ^= *b; }
    let words = std::array::from_fn(|i| [u64::from_be_bytes(block[8*i..8*i+8].try_into().unwrap());3]);
    Circuit::new(Mode::Plain,[[0;32];3],&[]).compress(IV.map(|x| [x;3]),words)
}
struct Statement { inner: [Word;8], outer: [Word;8] }
impl Statement {
    fn new() -> Self { Self { inner: pad_state(0x36), outer: pad_state(0x5c) } }
    fn evaluate(&self, c: &mut Circuit, shares: &[Input;3]) -> [Input;3] {
        let mut block = [[0u64;3];16];
        for i in 0..8 {
            block[i] = std::array::from_fn(|j| u64::from_be_bytes(shares[j][8*i..8*i+8].try_into().unwrap()));
        }
        // Both hash inputs are 128 public pad bytes followed by 64 bytes.
        block[8] = [1u64 << 63;3]; block[15] = [192*8;3];
        let inner = c.compress(self.inner,block);
        block[..8].copy_from_slice(&inner);
        let out = c.compress(self.outer,block);
        std::array::from_fn(|party| {
            let mut bytes = [0;64];
            for i in 0..8 { bytes[8*i..8*i+8].copy_from_slice(&out[i][party].to_be_bytes()); }
            bytes
        })
    }
    fn log_size(&self) -> usize {
        let mut c = Circuit::new(Mode::Plain,[[0;32];3],&[]);
        self.evaluate(&mut c,&[[0;64];3]);
        8*c.gates
    }
}

fn commit(round: usize, party: usize, seed: &Digest, input: &Input, output: &[u8], log: &[u8]) -> Digest {
    let mut bytes = Vec::with_capacity(141+log.len());
    bytes.extend_from_slice(b'SCCview1');
    bytes.extend_from_slice(&(round as u32).to_be_bytes()); bytes.push(party as u8);
    bytes.extend_from_slice(seed); bytes.extend_from_slice(input);
    bytes.extend_from_slice(output); bytes.extend_from_slice(log);
    hash(&bytes)
}
fn challenges(public: &[u8], headers: &[u8]) -> Vec<usize> {
    let mut bytes = Vec::from(&b'SCCchal1'[..]);
    bytes.extend_from_slice(&(REPS as u32).to_be_bytes());
    bytes.extend_from_slice(public); bytes.extend_from_slice(headers);
    let root = hash(&bytes);
    let mut trits = Vec::with_capacity(REPS);
    for counter in 0u32.. {
        let mut input = [0u8;44]; input[..8].copy_from_slice(b'SCCdraw1');
        input[8..40].copy_from_slice(&root); input[40..].copy_from_slice(&counter.to_be_bytes());
        for b in hash(&input) {
            if b < 252 { trits.push((b%3) as usize); }
            if trits.len() == REPS { return trits; }
        }
    }
    unreachable!()
}
struct Round { seeds: [Digest;3], shares: [Input;3], logs: [Vec<u8>;3] }
fn prove(s: &Statement, witness: Input, reference: Input) -> Vec<u8> {
    let mut rng = fs::File::open("/dev/urandom").unwrap();
    let mut rounds = Vec::with_capacity(REPS);
    let mut wire = MAGIC.to_vec();
    let log_bytes = s.log_size();
    for round in 0..REPS {
        let mut seeds = [[0;32];3]; let mut shares = [[0;64];3];
        for seed in &mut seeds { rng.read_exact(seed).unwrap(); }
        for share in &mut shares[..2] { rng.read_exact(share).unwrap(); }
        shares[2] = std::array::from_fn(|i| witness[i]^shares[0][i]^shares[1][i]);
        let mut c = Circuit::new(Mode::Prove,seeds,&[]);
        let out = s.evaluate(&mut c,&shares);
        for i in 0..64 { assert_eq!(out[0][i]^out[1][i]^out[2][i],reference[i]); }
        for p in 0..3 {
            assert_eq!(c.logs[p].len(), log_bytes);
            wire.extend_from_slice(&commit(round,p,&seeds[p],&shares[p],&out[p][32..],&c.logs[p]));
        }
        for part in &out { wire.extend_from_slice(&part[32..]); }
        rounds.push(Round { seeds, shares, logs: c.logs });
    }
    let trits = challenges(&reference[32..],&wire);
    for (r,p) in rounds.iter().zip(trits) {
        let q = (p+1)%3;
        for i in [p,q] { wire.extend_from_slice(&r.seeds[i]); wire.extend_from_slice(&r.shares[i]); }
        wire.extend_from_slice(&r.logs[q]);
    }
    wire
}
fn verify(s: &Statement, public: &[u8], wire: &[u8]) -> bool {
    let log_bytes = s.log_size(); let header_end = MAGIC.len()+192*REPS;
    if public.len()!=32 || wire.len()!=header_end+REPS*(192+log_bytes) || !wire.starts_with(MAGIC) { return false; }
    let trits = challenges(public,&wire[..header_end]);
    let mut pos = header_end;
    for (round,p) in trits.into_iter().enumerate() {
        let row = &wire[8+192*round..8+192*(round+1)];
        let outputs = &row[96..];
        if (0..32).any(|i| outputs[i]^outputs[32+i]^outputs[64+i]!=public[i]) { return false; }
        let mut seeds = [[0;32];3]; let mut shares = [[0;64];3];
        for i in 0..2 {
            seeds[i].copy_from_slice(&wire[pos..pos+32]); pos+=32;
            shares[i].copy_from_slice(&wire[pos..pos+64]); pos+=64;
        }
        let hint = &wire[pos..pos+log_bytes]; pos+=log_bytes;
        let mut c = Circuit::new(Mode::Verify,seeds,hint);
        let out = s.evaluate(&mut c,&shares);
        if 8*c.gates != hint.len() { return false; }
        for i in 0..2 {
            let party = (p+i)%3;
            let claimed = &outputs[32*party..32*(party+1)];
            if &out[i][32..] != claimed { return false; }
            let log: &[u8] = if i==0 { &c.logs[0] } else { hint };
            let computed = commit(round,party,&seeds[i],&shares[i],claimed,log);
            if computed.as_slice()!=&row[32*party..32*(party+1)] { return false; }
        }
    }
    pos==wire.len()
}
fn main() {
    let args: Vec<_> = env::args().collect(); let s = Statement::new();
    match args[1].as_str() {
        "prove" => {
            let mut input = [0u8;128]; let mut stdin = std::io::stdin().lock();
            stdin.read_exact(&mut input).unwrap();
            let proof = prove(&s,input[..64].try_into().unwrap(),input[64..].try_into().unwrap());
            fs::write(&args[2],proof).unwrap();
            println!("{}",s.log_size());
        },
        "verify" => {
            let public = fs::read(&args[2]).unwrap(); let path = &args[3];
            let limit = 8 + REPS*(384+s.log_size());
            if fs::metadata(path).unwrap().len() != limit as u64 { std::process::exit(1); }
            let mut wire = Vec::with_capacity(limit);
            fs::File::open(path).unwrap().take(limit as u64+1).read_to_end(&mut wire).unwrap();
            if !verify(&s,&public,&wire) { std::process::exit(1); }
        },
        _ => panic!("expected prove or verify"),
    }
}
'''


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def rust_source():
    primes = []
    candidate = 2
    while len(primes) < 80:
        if all(candidate % p for p in primes if p * p <= candidate):
            primes.append(candidate)
        candidate += 1
    mask = (1 << 64) - 1
    iv = [math.isqrt(p << 128) & mask for p in primes[:8]]
    constants = [cube_root(p << 192) & mask for p in primes]
    assert iv[0] == 0x6a09e667f3bcc908 and constants[-1] == 0x6c44198c4a475817
    tables = f'const IV: [u64;8] = {iv};\nconst K: [u64;80] = {constants};'
    # Convert the ASCII byte-string delimiters used in the embedded listing.
    import re
    return re.sub(r"b'([A-Za-z0-9 ]+)'", r'b"\1"', RUST.replace('@CONSTANTS@', tables))


def child_cpu():
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    return usage.ru_utime + usage.ru_stime


def timed(cmd, data=None):
    start = child_cpu()
    result = subprocess.run(cmd, input=data, check=True, capture_output=True)
    return (child_cpu() - start) * 1000, result.stdout


def reject(cmd):
    result = subprocess.run(cmd, capture_output=True)
    if result.returncode != 1:
        raise RuntimeError(f'expected verifier rejection, got {result.returncode}: {result.stderr[:200]!r}')


def run(work, keep):
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    src, exe = work / 'chaincode.rs', work / 'chaincode'
    src.write_text(rust_source(), encoding='utf-8')
    compiler = subprocess.check_output(['rustc', '--version'], text=True).strip()
    subprocess.run(['rustc', '--edition=2021', '-C', 'opt-level=3', str(src), '-o', str(exe)], check=True)
    proof, public = work / 'proof.bin', work / 'chaincode.bin'
    verifier = [str(exe), 'verify', str(public), str(proof)]
    rows = []
    # Public test seeds of different shapes. Protocol randomness is fresh OS entropy.
    for seed in (bytes(64), bytes(range(64)), hashlib.sha512(b'SIT SR1 chain-code measurement v1').digest()):
        reference = hmac.digest(b'Bitcoin seed', seed, 'sha512')
        public.write_bytes(reference[32:])
        prove_ms, stdout = timed([str(exe), 'prove', str(proof)], seed + reference)
        view_bytes = int(stdout)
        wire = proof.read_bytes()
        if len(wire) != 8 + 219 * (384 + view_bytes):
            raise ValueError('wire ledger mismatch')
        samples = [timed(verifier)[0] for _ in range(5)]
        rows.append({'public_chaincode_hex': public.read_bytes().hex(), 'proof_sha256': hashlib.sha256(wire).hexdigest(),
                     'proof_bytes': len(wire), 'public_input_bytes': public.stat().st_size,
                     'transcript_bytes_per_opened_neighbor': view_bytes, 'prover_cpu_ms': prove_ms,
                     'verify_process_cpu_ms': samples, 'median_verify_process_cpu_ms': statistics.median(samples),
                     'below_30000_bytes': len(wire) < 30000, 'below_30_KiB': len(wire) < 30 * 1024})
    original = proof.read_bytes()
    cc = public.read_bytes()
    public.write_bytes(bytes([cc[0] ^ 1]) + cc[1:])
    reject(verifier)
    public.write_bytes(cc)
    # Commitment, public output share, first opened input and last transcript word.
    for index in (8, 8+96, 8+219*192+32, len(original)-1):
        changed = bytearray(original)
        changed[index] ^= 0x80
        proof.write_bytes(changed)
        reject(verifier)
    for malformed in (original[:-1], original + b'\x00'):
        proof.write_bytes(malformed)
        reject(verifier)
    proof.write_bytes(original)
    subprocess.run(verifier, check=True)
    if keep is not None:
        keep.mkdir(parents=True, exist_ok=False)
        for artifact in (src, exe, proof, public):
            shutil.copy2(artifact, keep / artifact.name)
    return {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
            'statement': 'exists s of length 64 bytes: HMAC-SHA512(Bitcoin seed, s)[32:64] = public master chain code',
            'construction': 'experimental 3-party XOR-sharing MPC-in-the-head, SHA256 view commitments, Fiat-Shamir trits',
            'repetitions': 219, 'cpu_affinity': [core], 'arch': platform.machine(), 'rustc': compiler,
            'source_sha256': hashlib.sha256(src.read_bytes()).hexdigest(), 'rows': rows,
            'rejected_controls': ['wrong chain code', 'changed commitment', 'changed output share', 'changed input share',
                                  'changed neighbor transcript', 'truncated proof', 'trailing byte'],
            'timing_scope': 'Fresh native process on one pinned core, user plus system CPU including startup, file I/O and parsing. Warm filesystem cache.',
            'scope': 'Master-chain-code preimage component only. Account derivation, funded-output linkage, security reduction, QROM analysis and production privacy review remain open.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--keep', type=Path, help='retain the last public fixture and verifier in a new directory')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sr1-chaincode-') as tmp:
        result = run(Path(tmp), args.keep)
    destination = Path(__file__).resolve().parents[2] / 'benchmarks' / 'sr1_master_chaincode_mith_wire.json'
    with tempfile.NamedTemporaryFile('w', dir=destination.parent, delete=False, encoding='utf-8') as out:
        json.dump(result, out, indent=2, allow_nan=False)
        out.write('\n')
        staged = out.name
    os.replace(staged, destination)
    print(json.dumps({'status': result['status'], 'dataset': str(destination), 'rows': result['rows']}))


if __name__ == '__main__':
    main()
