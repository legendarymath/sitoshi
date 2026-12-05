"""Benchmark a public-master seed proof for one disposable BIP-86 regtest spend.

Run from the repository root. Default mode creates an isolated node and publishes
only disposable public-statement material. --replay checks the archived proof,
reconstructs the funded script with Core and rechecks the spend digest. The
experimental proof is checked by a separate native process. Bitcoin Core checks
only the ordinary Schnorr spend. No Bitcoin consensus rule is installed.
"""
import argparse
import base64
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import secrets
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'bip86_spend_bound_seed_proof.json'
RUST = r'''
use std::{array, convert::TryInto, env, fs, io::Read, time::Instant};
include!("params.rs");
type Word = [u64; 3];
type Hash = [u8; 32];
const REPS: usize = 219;
const GATES: usize = 2 * (64 * 3 + 80 * 9 + 8);
const MAGIC: &[u8; 8] = b"SITZKB01";
#[link(name="crypto")]
extern "C" { fn SHA256(data: *const u8, len: usize, out: *mut u8) -> *mut u8; }
fn hash(data: &[u8]) -> Hash {
    let mut out = [0; 32];
    unsafe { SHA256(data.as_ptr(), data.len(), out.as_mut_ptr()); }
    out
}
fn xor(x: Word, y: Word) -> Word { array::from_fn(|i| x[i] ^ y[i]) }
fn constant(x: u64) -> Word { [x,0,0] }
fn mask(seed: &Hash) -> Vec<u64> {
    let mut buf = [0u8; 40];
    buf[..4].copy_from_slice(b"TAPE");
    buf[4..36].copy_from_slice(seed);
    let mut tape = Vec::with_capacity(GATES);
    for i in 0..(GATES+3)/4 {
        buf[36..].copy_from_slice(&(i as u32).to_le_bytes());
        for w in hash(&buf).chunks_exact(8) { tape.push(u64::from_le_bytes(w.try_into().unwrap())); }
    }
    tape
}
struct Circuit<'a> {
    tape: [Vec<u64>;3], views: Vec<Word>, first: Option<usize>, supplied: &'a [u64], valid: bool,
}
impl<'a> Circuit<'a> {
    fn new(seeds: &[Hash;3], first: Option<usize>, supplied: &'a [u64]) -> Self {
        let tape = array::from_fn(|i| if first == Some((i+1)%3) { vec![] } else { mask(&seeds[i]) });
        Self { tape, views: Vec::with_capacity(GATES), first, supplied, valid:true }
    }
    // A word AND uses one transcript word. An addition records the carry-in
    // at each bit. Its low bit is public zero. Each higher carry is an MPC
    // majority of the two operand bits and the preceding carry.
    fn gate(&mut self, x: Word, y: Word, add: bool) -> Word {
        let k = self.views.len();
        let mut z = [0u64;3];
        if let Some(p) = self.first {
            z[(p+1)%3] = self.supplied[k];
            if add && z[(p+1)%3] & 1 != 0 { self.valid = false; }
        }
        let start = self.first.unwrap_or(0);
        let count = if self.first.is_some() {1} else {3};
        let mut masks = [0u64;3];
        for p in start..start+count { masks[p] = self.tape[p][k] ^ self.tape[(p+1)%3][k]; }
        if add {
            for bit in 0..63 {
                let b = 1u64 << bit;
                for p in start..start+count {
                    let q = (p+1)%3;
                    let a = x[p]^z[p]; let d = y[p]^z[p];
                    let next = z[p] ^ (a & d) ^ (a & (y[q]^z[q])) ^ ((x[q]^z[q]) & d) ^ masks[p];
                    z[p] |= (next & b) << 1;
                }
            }
        } else {
            for p in start..start+count {
                let q=(p+1)%3;
                z[p]=(x[p]&y[p])^(x[p]&y[q])^(x[q]&y[p])^masks[p];
            }
        }
        self.views.push(z);
        if add { xor(xor(x,y),z) } else { z }
    }
    fn add(&mut self,x:Word,y:Word)->Word { self.gate(x,y,true) }
    fn compress(&mut self, initial: &[u64;8], input: [Word;8]) -> [Word;8] {
        let mut w = [[0;3];80];
        w[..8].copy_from_slice(&input);
        w[8]=constant(1u64<<63); w[15]=constant(1536);
        for i in 16..80 {
            let s=w[i-15].map(|v| v.rotate_right(1)^v.rotate_right(8)^(v>>7));
            let t=w[i-2].map(|v| v.rotate_right(19)^v.rotate_right(61)^(v>>6));
            let a=self.add(w[i-16],s); let b=self.add(w[i-7],t); w[i]=self.add(a,b);
        }
        let init=initial.map(constant);
        let mut state=init;
        for i in 0..80 {
            let [a,b,c,d,e,f,g,h]=state;
            let big_e=e.map(|v|v.rotate_right(14)^v.rotate_right(18)^v.rotate_right(41));
            let big_a=a.map(|v|v.rotate_right(28)^v.rotate_right(34)^v.rotate_right(39));
            let choose=xor(g,self.gate(e,xor(f,g),false));
            let majority=xor(a,self.gate(xor(a,b),xor(a,c),false));
            let t=self.add(h,big_e); let t=self.add(t,choose); let t=self.add(t,constant(K[i]));
            let t=self.add(t,w[i]); let u=self.add(big_a,majority);
            state=[self.add(t,u),a,b,c,self.add(d,t),e,f,g];
        }
        array::from_fn(|i|self.add(state[i],init[i]))
    }
    fn run(&mut self,shares:&[[u8;64];3])->[[u8;64];3] {
        let input=array::from_fn(|i|array::from_fn(|p|u64::from_be_bytes(shares[p][8*i..8*i+8].try_into().unwrap())));
        let inner=self.compress(&INNER,input); let outer=self.compress(&OUTER,inner);
        assert_eq!(self.views.len(),GATES);
        array::from_fn(|p| { let mut out=[0;64]; for i in 0..8 {out[8*i..8*i+8].copy_from_slice(&outer[i][p].to_be_bytes());} out })
    }
}
struct Round { seeds:[Hash;3], inputs:[[u8;64];3], views:Vec<Word>, commits:[Hash;3] }
fn commit(r:usize,p:usize,seed:&Hash,input:&[u8;64],views:&[Word],output:&[u8;64])->Hash {
    let mut b=b"Sitoshi/seed-proof/v1/view".to_vec(); b.extend((r as u32).to_le_bytes()); b.push(p as u8);
    b.extend(seed); b.extend(input); for w in views { b.extend(w[p].to_le_bytes()); } b.extend(output); hash(&b)
}
fn prefix(digest:&[u8;64],binding:&Hash)->Vec<u8> {
    let mut b=b"Sitoshi/seed-proof/v1/FS".to_vec(); b.extend((REPS as u32).to_le_bytes()); b.extend(digest); b.extend(binding); b
}
fn append_round(b:&mut Vec<u8>,commits:&[Hash;3],outputs:&[[u8;64];3]) {
    for p in 0..3 { b.extend(commits[p]); b.extend(outputs[p]); }
}
fn challenges(root:&Hash)->Vec<usize> {
    let mut trits=vec![]; let mut counter=0u32;
    while trits.len()<REPS {
        let mut b=b"Sitoshi/seed-proof/v1/challenges".to_vec(); b.extend(root); b.extend(counter.to_le_bytes()); counter+=1;
        for v in hash(&b) { if v<252 {trits.push((v%3) as usize);} }
    }
    trits.truncate(REPS); trits
}
fn prove(seed:&[u8;64],digest:&[u8;64],binding:&Hash)->Vec<u8> {
    let mut random=fs::File::open("/dev/urandom").unwrap(); let mut rounds=vec![]; let mut transcript=prefix(digest,binding);
    for r in 0..REPS {
        let mut seeds=[[0u8;32];3]; let mut inputs=[[0u8;64];3];
        for s in &mut seeds {random.read_exact(s).unwrap();}
        for p in 0..2 {random.read_exact(&mut inputs[p]).unwrap();}
        for i in 0..64 { inputs[2][i]=seed[i]^inputs[0][i]^inputs[1][i]; }
        let mut circuit=Circuit::new(&seeds,None,&[]); let outputs=circuit.run(&inputs);
        for i in 0..64 {assert_eq!(outputs[0][i]^outputs[1][i]^outputs[2][i],digest[i]);}
        let commits=array::from_fn(|p|commit(r,p,&seeds[p],&inputs[p],&circuit.views,&outputs[p]));
        append_round(&mut transcript,&commits,&outputs); rounds.push(Round{seeds,inputs,views:circuit.views,commits});
    }
    let root=hash(&transcript); let mut proof=MAGIC.to_vec(); proof.extend(root);
    for (round,p) in rounds.iter().zip(challenges(&root)) {
        let q=(p+1)%3; let hidden=(p+2)%3; proof.extend(round.commits[hidden]);
        for i in [p,q] {proof.extend(round.seeds[i]);proof.extend(round.inputs[i]);}
        for w in &round.views {proof.extend(w[q].to_le_bytes());}
    }
    proof
}
fn take<const N:usize>(bytes:&mut &[u8])->[u8;N] {
    let (a,b)=bytes.split_at(N); *bytes=b; a.try_into().unwrap()
}
fn verify(mut proof:&[u8],digest:&[u8;64],binding:&Hash)->bool {
    if proof.len()!=40+REPS*(32+2*(32+64)+8*GATES) || !proof.starts_with(MAGIC) {return false;}
    proof=&proof[8..]; let root=take::<32>(&mut proof); let mut transcript=prefix(digest,binding);
    for (r,p) in challenges(&root).into_iter().enumerate() {
        let q=(p+1)%3; let hidden=(p+2)%3; let mut commits=[[0u8;32];3]; commits[hidden]=take(&mut proof);
        let mut seeds=[[0u8;32];3]; let mut inputs=[[0u8;64];3];
        for i in [p,q] {seeds[i]=take(&mut proof);inputs[i]=take(&mut proof);}
        let supplied:Vec<u64>=(0..GATES).map(|_|u64::from_le_bytes(take(&mut proof))).collect();
        let mut circuit=Circuit::new(&seeds,Some(p),&supplied); let mut out=circuit.run(&inputs);
        if !circuit.valid {return false;}
        for i in 0..64 {out[hidden][i]=digest[i]^out[p][i]^out[q][i];}
        for i in [p,q] {commits[i]=commit(r,i,&seeds[i],&inputs[i],&circuit.views,&out[i]);}
        append_round(&mut transcript,&commits,&out);
    }
    proof.is_empty() && hash(&transcript)==root
}
fn fixed<const N:usize>(path:&str)->[u8;N] {fs::read(path).unwrap().try_into().unwrap()}
fn main() {
    let digest=fixed("master"); let binding=fixed("binding"); let mode=env::args().nth(1).unwrap();
    if mode=="prove" { let seed=fixed("seed"); let start=Instant::now(); let bytes=prove(&seed,&digest,&binding);
        println!("{}",start.elapsed().as_nanos()); fs::write("proof",bytes).unwrap();
    } else { assert_eq!(mode,"verify"); let bytes=fs::read("proof").unwrap(); let start=Instant::now();
        let ok=verify(&bytes,&digest,&binding); println!("{}",start.elapsed().as_nanos()); if !ok {std::process::exit(2);} }
}
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    return hi if hi**3 <= n else lo


def native_binary(tmp):
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    mask = (1 << 64) - 1
    iv = [math.isqrt(p << 128) & mask for p in primes[:8]]
    constants = [cube_root(p << 192) & mask for p in primes]

    def rotate(x, k):
        return ((x >> k) | (x << (64-k))) & mask

    def key_block(pad):
        words = list(struct.unpack('>16Q', bytes(v ^ pad for v in b'Bitcoin seed'.ljust(128, b'\0'))))
        for i in range(16, 80):
            x, y = words[i-15], words[i-2]
            words.append((words[i-16] + (rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)) + words[i-7] + (rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6))) & mask)
        a, b, c, d, e, f, g, h = iv
        for k, w in zip(constants, words):
            t = (h + (rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)) + ((e & f) ^ (~e & g)) + k + w) & mask
            u = ((rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)) + ((a & b) ^ (a & c) ^ (b & c))) & mask
            a, b, c, d, e, f, g, h = (t+u)&mask, a, b, c, (d+t)&mask, e, f, g
        return [(x+y) & mask for x, y in zip(iv, (a,b,c,d,e,f,g,h))]

    arrays = {'K': constants, 'INNER': key_block(0x36), 'OUTER': key_block(0x5c)}
    (tmp/'params.rs').write_text('\n'.join(f'const {name}: [u64;{len(values)}] = {values};' for name, values in arrays.items()))
    (tmp/'bench.rs').write_text(RUST)
    subprocess.run(['rustc', '--edition=2021', '-C', 'opt-level=3', 'bench.rs', '-o', 'native'], cwd=tmp, check=True)


@contextmanager
def core(tmp):
    datadir = tmp / 'regtest-node'
    datadir.mkdir(mode=0o700)
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    common = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
    node = subprocess.Popen(['bitcoind', *common, '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
    def rpc(method, *args, wallet=False):
        argv = ['bitcoin-cli', *common, '-rpcclienttimeout=90']
        if wallet:
            argv.append('-rpcwallet=bench')
        argv.extend([method, *(a if isinstance(a, str) else json.dumps(a) for a in args)])
        result = subprocess.run(argv, capture_output=True, text=True, timeout=100)
        require(result.returncode == 0, method + ' failed: ' + result.stderr[-500:])
        raw = result.stdout.strip()
        try:
            return json.loads(raw, parse_float=Decimal)
        except json.JSONDecodeError:
            return raw
    try:
        deadline = time.monotonic() + 45
        while True:
            try:
                rpc('getblockchaininfo')
                break
            except ValueError:
                if node.poll() is not None or time.monotonic() > deadline:
                    raise
                time.sleep(0.2)
        yield rpc
    finally:
        if node.poll() is None:
            try:
                rpc('stop')
            except (ValueError, subprocess.TimeoutExpired):
                node.terminate()
            try:
                node.wait(timeout=15)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()


def derived(rpc, master, index):
    # BIP-32 testnet extended private key, depth 0. This is public in the
    # research statement. The caller generates a fresh disposable regtest seed.
    raw = bytes.fromhex('04358394') + bytes(9) + master[32:] + b'\0' + master[:32]
    value = int.from_bytes(raw + sha(sha(raw))[:4], 'big')
    chars = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    encoded = ''
    while value:
        value, digit = divmod(value, 58)
        encoded = chars[digit] + encoded
    desc = f'tr({encoded}/86h/1h/0h/0/{index})'
    desc += '#' + rpc('getdescriptorinfo', desc)['checksum']
    addr, = rpc('deriveaddresses', desc)
    script = bytes.fromhex(rpc('validateaddress', addr)['scriptPubKey'])
    require(script[:2] == b'\x51\x20' and len(script) == 34, 'BIP-86 script')
    return desc, addr, script


def transaction(f):
    # One input and one output. BIP-341 DEFAULT, ext_flag=0, no annex.
    outpoint = bytes.fromhex(f['txid'])[::-1] + struct.pack('<I', f['vout'])
    amount = struct.pack('<Q', f['sats'])
    script = bytes.fromhex(f['script'])
    dest = bytes.fromhex(f['dest'])
    require(len(script) == len(dest) == 34, 'fixture script lengths')
    script = bytes([len(script)]) + script
    output = struct.pack('<Q', f['pay_sats']) + bytes([len(dest)]) + dest
    seq, ver, lock = struct.pack('<I', 0xfffffffd), struct.pack('<I', 2), bytes(4)
    stripped = ver + b'\x01' + outpoint + b'\x00' + seq + b'\x01' + output + lock
    sigmsg = b'\x00' + ver + lock + sha(outpoint) + sha(amount) + sha(script) + sha(seq) + sha(output) + b'\x00' + bytes(4)
    tag = sha(b'TapSighash')
    return stripped, sha(tag + tag + b'\0' + sigmsg)


def fresh_fixture(rpc, master):
    desc, address, script = derived(rpc, master, 0)
    _, change, dest = derived(rpc, master, 1)
    rpc('createwallet', 'bench')
    imported, = rpc('importdescriptors', [{'desc':desc, 'timestamp':'now'}], wallet=True)
    require(imported['success'], 'wallet descriptor import')
    block, = rpc('generatetoaddress', 1, address)
    rpc('generatetoaddress', 100, change)
    cb = rpc('getblock', block, 2)['tx'][0]
    vout, = [o['n'] for o in cb['vout'] if o['scriptPubKey']['hex'] == script.hex()]
    coin = rpc('gettxout', cb['txid'], vout)
    require(coin['coinbase'] and coin['confirmations'] >= 101 and coin['scriptPubKey']['hex'] == script.hex(), 'live coin mismatch')
    sats = int(coin['value'] * 100_000_000)
    f = dict(txid=cb['txid'], vout=vout, sats=sats, script=script.hex(), dest=dest.hex(), pay_sats=sats-1000)
    unsigned, _ = transaction(f)
    signed = rpc('signrawtransactionwithwallet', unsigned.hex(), wallet=True)
    require(signed['complete'], 'ordinary key-path signing')
    accepted, = rpc('testmempoolaccept', [signed['hex']])
    require(accepted.get('allowed'), 'ordinary spend failed Core mempool validation')
    decoded = rpc('decoderawtransaction', signed['hex'])
    require(decoded['txid'] == sha(sha(unsigned))[::-1].hex(), 'stripped transaction mismatch')
    require([len(bytes.fromhex(x)) for x in decoded['vin'][0]['txinwitness']] == [64], 'expected DEFAULT Schnorr key-path witness')
    return f, dict(signed_hex=signed['hex'], weight_wu=decoded['weight'], txid=decoded['txid'], funding_block=block, core_version=rpc('getnetworkinfo')['subversion'])


def invoke(tmp, mode, valid=True):
    result = subprocess.run([str(tmp/'native'), mode], cwd=tmp, capture_output=True, text=True, timeout=240)
    require(result.returncode == (0 if valid else 2), f'{mode} unexpected exit {result.returncode}: {result.stderr[-300:]}')
    return int(result.stdout.strip())


def run(replay):
    original_affinity = os.sched_getaffinity(0)
    try:
        with tempfile.TemporaryDirectory(prefix='sitoshi-seed-') as td:
            tmp = Path(td)
            native_binary(tmp)
            with core(tmp) as rpc:
                if replay:
                    row = json.loads(DATA.read_text())
                    master = bytes.fromhex(row['public_master_digest_hex'])
                    fixture = row['fixture']
                    proof = base64.b64decode(row['proof_b64'], validate=True)
                    require(len(proof) == row['proof_bytes'] and sha(proof).hex() == row['proof_sha256'], 'archived proof integrity')
                    _, _, script = derived(rpc, master, 0)
                    require(script.hex() == fixture['script'], 'public master does not derive archived prevout script')
                    signed = rpc('decoderawtransaction', row['ordinary_core_spend']['signed_hex'])
                    require(signed['txid'] == sha(sha(transaction(fixture)[0]))[::-1].hex(), 'archived spend txid')
                    (tmp/'proof').write_bytes(proof)
                else:
                    seed = secrets.token_bytes(64)
                    master = hmac.digest(b'Bitcoin seed', seed, 'sha512')
                    fixture, ordinary = fresh_fixture(rpc, master)
                    (tmp/'seed').write_bytes(seed)
            _, binding = transaction(fixture)
            (tmp/'master').write_bytes(master)
            (tmp/'binding').write_bytes(binding)
            cpu = min(original_affinity)
            os.sched_setaffinity(0, {cpu})
            if replay:
                require(binding.hex() == row['tap_sighash_default'], 'archived payment digest')
                invoke(tmp, 'verify')
                return dict(status='PASS', replay=True, proof_sha256=sha(proof).hex(), proof_bytes=len(proof))
            prove_ns = invoke(tmp, 'prove')
            (tmp/'seed').unlink()
            proof = (tmp/'proof').read_bytes()
            samples = [invoke(tmp, 'verify') for _ in range(5)]
            controls = {}
            alt_txid = bytes([int(fixture['txid'][:2],16)^1]).hex() + fixture['txid'][2:]
            for field, value in [('txid',alt_txid), ('sats',fixture['sats']-1), ('pay_sats',fixture['pay_sats']-1), ('dest',fixture['script'])]:
                _, changed = transaction(dict(fixture, **{field:value}))
                require(changed != binding, 'control duplicated original digest')
                (tmp/'binding').write_bytes(changed)
                invoke(tmp,'verify',False)
                controls[field]='rejected'
            (tmp/'binding').write_bytes(binding)
            for pos, name in [(0,'master_scalar'),(32,'master_chain_code')]:
                changed = bytearray(master); changed[pos] ^= 1
                (tmp/'master').write_bytes(changed)
                invoke(tmp,'verify',False)
                controls[name]='rejected'
            (tmp/'master').write_bytes(master)
            for data, name in [(proof[:-1],'truncation'),(proof+b'\0','trailing_byte'),(proof[:-1]+bytes([proof[-1]^1]),'transcript_bit')]:
                (tmp/'proof').write_bytes(data)
                invoke(tmp,'verify',False)
                controls[name]='rejected'
            row = dict(status='PASS', schema=1, public_master_digest_hex=master.hex(), fixture=fixture, ordinary_core_spend=ordinary, tap_sighash_default=binding.hex(), proof_bytes=len(proof), below_30000_bytes=len(proof)<30000, proof_sha256=sha(proof).hex(), proof_b64=base64.b64encode(proof).decode(), prover_ns=prove_ns, verify_ns=samples, median_verify_ms=statistics.median(samples)/1e6, logical_cpu=cpu, host_machine=os.uname().machine, rustc=subprocess.check_output(['rustc','--version'],text=True).strip(), source_sha256=sha(Path(__file__).read_bytes()).hex(), controls=controls, repetitions=219, replay_cmd='python3 implementation/consensus/bip86_spend_bound_seed_proof.py --replay', scope='Disposable public master, fixed 64-byte seed, one BIP-86 path and one DEFAULT key-path spend. Timings cover native transcript construction or verification on one pinned CPU and exclude file I/O, Core descriptor evaluation and UTXO lookup. Core validated the ordinary Schnorr spend. The research proof has no deployed consensus encoding or independent security review. The 30 KB comparison uses decimal bytes. Public-master disclosure requires the separate sunset assumption. Replay checks archived fixture consistency offline from the original regtest chain.')
            DATA.parent.mkdir(parents=True, exist_ok=True)
            with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False) as out:
                json.dump(row,out,sort_keys=True,separators=(',',':')); out.write('\n')
                pending = out.name
            os.replace(pending,DATA)
            return {k:row[k] for k in ['status','proof_bytes','below_30000_bytes','median_verify_ms','prover_ns','proof_sha256','controls']}
    finally:
        os.sched_setaffinity(0, original_affinity)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--replay', action='store_true')
    print(json.dumps(run(parser.parse_args().replay), sort_keys=True))
