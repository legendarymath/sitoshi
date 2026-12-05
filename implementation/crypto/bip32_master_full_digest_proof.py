"""Native MPC-in-the-head experiment for the full BIP-32 master HMAC relation.

Run with Python 3, rustc and OpenSSL libcrypto. All keys are public test fixtures.
The public instance is HMAC-SHA512('Bitcoin seed', seed) || context32. The
context is opaque. A Bitcoin verifier would have to construct it from the actual
spend and SR-1 record, validate scalar eligibility and enforce the public suffix.
"""
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile

MASK = (1 << 64) - 1
ROUNDS = 219


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    iv = [math.isqrt(p << 128) & MASK for p in primes[:8]]
    rk = [cube_root(p << 192) & MASK for p in primes]
    return iv, rk


def rotate(x, n):
    return ((x >> n) | (x << (64 - n))) & MASK


def pad_state(pad, iv, rk):
    key = b'Bitcoin seed'.ljust(128, b'\0')
    block = bytes(b ^ pad for b in key)
    w = [int.from_bytes(block[i:i + 8], 'big') for i in range(0, 128, 8)]
    for i in range(16, 80):
        x, y = w[i - 15], w[i - 2]
        s0 = rotate(x, 1) ^ rotate(x, 8) ^ (x >> 7)
        s1 = rotate(y, 19) ^ rotate(y, 61) ^ (y >> 6)
        w.append((w[i - 16] + s0 + w[i - 7] + s1) & MASK)
    a, b, c, d, e, f, g, h = iv
    for k, word in zip(rk, w):
        t1 = h + (rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)) + (g ^ (e & (f ^ g))) + k + word
        t2 = (rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)) + (a ^ ((a ^ b) & (a ^ c)))
        a, b, c, d, e, f, g, h = (t1 + t2) & MASK, a, b, c, (d + t1) & MASK, e, f, g
    return [(x + y) & MASK for x, y in zip(iv, (a, b, c, d, e, f, g, h))]


RUST = r'''
use std::{array,env,fs,time::Instant};
#[link(name="crypto")]
extern "C" {
    fn SHA256(p:*const u8,n:usize,out:*mut u8)->*mut u8;
    fn RAND_bytes(out:*mut u8,n:i32)->i32;
}
type W = [u64;3];
type Out = [u8;64];
type Seed = [u8;32];
const REPS:usize=219;
const FULL_GATES:usize=2*(64*3+80*9+8);
const PREFIX:&[u8]=b"Sitoshi/BIP32/full-master/ZKBoo-lab/v1";
fn hash(b:&[u8])->Seed { let mut d=[0;32]; unsafe {SHA256(b.as_ptr(),b.len(),d.as_mut_ptr());} d }
fn random<const N:usize>()->[u8;N] { let mut b=[0;N]; assert_eq!(unsafe{RAND_bytes(b.as_mut_ptr(),N as i32)},1); b }
fn xor(x:W,y:W)->W {array::from_fn(|i|x[i]^y[i])}
fn tape(seed:&Seed, gates:usize)->Vec<u64> {
    let mut out=Vec::with_capacity(gates+3);
    let mut input=b"Sitoshi/master-proof/tape/v1".to_vec(); input.extend(seed); input.extend([0;4]);
    let off=input.len()-4;
    for block in 0..gates.div_ceil(4) {
        input[off..].copy_from_slice(&(block as u32).to_be_bytes());
        for chunk in hash(&input).chunks_exact(8) {out.push(u64::from_be_bytes(chunk.try_into().unwrap()));}
    }
    out
}
struct Mpc<'a> { tapes:[Vec<u64>;3], logs:[Vec<u64>;3], supplied:Option<&'a [u64]>, gate:usize }
impl Mpc<'_> {
    fn nonlinear(&mut self,a:W,b:W,addition:bool)->W {
        let gate=self.gate; self.gate+=1;
        let active=if self.supplied.is_some(){1}else{3};
        let mut msg=[0;3];
        if let Some(other)=self.supplied {msg[1]=other[gate]; if addition {assert_eq!(msg[1]&1,0);}}
        if addition {
            // Each party logs all carry-in bits as one word. Bit zero is public.
            for bit in 0..63 {
                let old=msg;
                for i in 0..active {
                    let j=(i+1)%3;
                    let (x,y,u,v)=(a[i]^old[i],b[i]^old[i],a[j]^old[j],b[j]^old[j]);
                    let next=(x&y)^(x&v)^(u&y)^old[i]^self.tapes[i][gate]^self.tapes[j][gate];
                    msg[i]|=(next & (1u64<<bit))<<1;
                }
            }
        } else {
            for i in 0..active {
                let j=(i+1)%3;
                msg[i]=(a[i]&b[i])^(a[i]&b[j])^(a[j]&b[i])^self.tapes[i][gate]^self.tapes[j][gate];
            }
        }
        let count=if self.supplied.is_some(){2}else{3};
        for i in 0..count {self.logs[i].push(msg[i]);}
        if addition {xor(xor(a,b),msg)} else {msg}
    }
    fn add(&mut self,a:W,b:W)->W {self.nonlinear(a,b,true)}
    fn and(&mut self,a:W,b:W)->W {self.nonlinear(a,b,false)}
}
fn compress(m:&mut Mpc,input:[W;8],iv:[u64;8],feed:bool)->[W;8] {
    let mut w=[[0;3];80]; w[..8].copy_from_slice(&input);
    w[8]=[1u64<<63;3]; w[15]=[1536;3]; // one public pad block plus a 64-byte message
    for i in 16..80 {
        let x=w[i-15].map(|v|v.rotate_right(1)^v.rotate_right(8)^(v>>7));
        let y=w[i-2].map(|v|v.rotate_right(19)^v.rotate_right(61)^(v>>6));
        let left=m.add(w[i-16],x); let right=m.add(w[i-7],y); w[i]=m.add(left,right);
    }
    let mut s=iv.map(|x|[x;3]);
    for i in 0..80 {
        let [a,b,c,d,e,f,g,h]=s;
        let upper=e.map(|v|v.rotate_right(14)^v.rotate_right(18)^v.rotate_right(41));
        let lower=a.map(|v|v.rotate_right(28)^v.rotate_right(34)^v.rotate_right(39));
        let ch=xor(g,m.and(e,xor(f,g))); let maj=xor(a,m.and(xor(a,b),xor(a,c)));
        let hw=m.add(h,w[i]); let ck=m.add(ch,[K[i];3]); let partial=m.add(hw,ck);
        let t1=m.add(partial,upper); let t2=m.add(lower,maj);
        s=[m.add(t1,t2),a,b,c,m.add(d,t1),e,f,g];
    }
    if feed {for i in 0..8 {s[i]=m.add(s[i],[iv[i];3]);}} s
}
fn eval(seeds:[Seed;3],shares:[Out;3],other:Option<&[u64]>,fold:bool)->([Out;3],[Vec<u64>;3]) {
    let n=FULL_GATES-if fold{8}else{0};
    let mut m=Mpc{tapes:array::from_fn(|i|if other.is_some()&&i==2{vec![]}else{tape(&seeds[i],n)}),logs:array::from_fn(|_|Vec::with_capacity(n)),supplied:other,gate:0};
    let words=array::from_fn(|w|array::from_fn(|p|u64::from_be_bytes(shares[p][8*w..8*w+8].try_into().unwrap())));
    let inner=compress(&mut m,words,IPAD,true); let final_state=compress(&mut m,inner,OPAD,!fold);
    assert_eq!(m.gate,n);
    let mut outputs=[[0;64];3]; for p in 0..3 {for w in 0..8 {outputs[p][8*w..8*w+8].copy_from_slice(&final_state[w][p].to_be_bytes());}}
    (outputs,m.logs)
}
fn target(stmt:&[u8],fold:bool)->Out {
    assert_eq!(stmt.len(),96); let mut t:Out=stmt[..64].try_into().unwrap();
    if fold {for (w,iv) in t.chunks_exact_mut(8).zip(OPAD) {let v=u64::from_be_bytes(w[..].try_into().unwrap()); w.copy_from_slice(&v.wrapping_sub(iv).to_be_bytes());}} t
}
fn commit(r:usize,p:usize,s:&Seed,x:&Out,y:&Out,log:&[u64])->Seed {
    let mut b=PREFIX.to_vec(); b.extend(b"/view"); b.extend((r as u32).to_be_bytes()); b.push(p as u8);
    b.extend(s); b.extend(x); b.extend(y); for v in log {b.extend(v.to_be_bytes());} hash(&b)
}
fn challenges(header:&[u8],stmt:&[u8],fold:bool)->Vec<usize> {
    let mut b=PREFIX.to_vec(); b.extend(b"/challenge"); b.push(fold as u8); b.extend(stmt); b.extend(header);
    let root=hash(&b); let mut es=Vec::with_capacity(REPS);
    for i in 0u32.. {let mut q=root.to_vec(); q.extend(i.to_be_bytes()); for v in hash(&q) {if v!=255 {es.push((v%3) as usize); if es.len()==REPS{return es;}}}} unreachable!()
}
fn same_target(ys:&[Out;3],t:&Out)->bool {(0..64).all(|k|ys[0][k]^ys[1][k]^ys[2][k]==t[k])}
fn prove(w:&Out,stmt:&[u8],fold:bool)->Vec<u8> {
    let mut header=vec![]; let mut pending=Vec::new(); let wanted=target(stmt,fold);
    for r in 0..REPS {
        let seeds:[Seed;3]=array::from_fn(|_|random()); let a:Out=random(); let b:Out=random();
        let xs=[a,b,array::from_fn(|i|w[i]^a[i]^b[i])]; let (ys,logs)=eval(seeds,xs,None,fold);
        assert!(same_target(&ys,&wanted),"full HMAC instance mismatch");
        for p in 0..3 {header.extend(commit(r,p,&seeds[p],&xs[p],&ys[p],&logs[p]));}
        for y in ys {header.extend(y);} pending.push((seeds,xs,logs));
    }
    let es=challenges(&header,stmt,fold); let mut proof=header;
    for ((seeds,xs,logs),i) in pending.into_iter().zip(es) {let j=(i+1)%3;
        for p in [i,j] {proof.extend(seeds[p]); proof.extend(xs[p]);}
        for v in &logs[j] {proof.extend(v.to_be_bytes());}
    } proof
}
fn verify(proof:&[u8],stmt:&[u8],fold:bool)->bool {
    let n=FULL_GATES-if fold{8}else{0}; let stride=192+8*n; let hdr=288*REPS;
    if stmt.len()!=96 || proof.len()!=hdr+REPS*stride {return false;}
    let wanted=target(stmt,fold); let es=challenges(&proof[..hdr],stmt,fold);
    for (r,i) in es.into_iter().enumerate() {
        let j=(i+1)%3; let h=&proof[r*288..(r+1)*288];
        let ys:[Out;3]=array::from_fn(|p|h[96+p*64..160+p*64].try_into().unwrap());
        if !same_target(&ys,&wanted){return false;}
        let o=&proof[hdr+r*stride..hdr+(r+1)*stride];
        let seeds=[o[..32].try_into().unwrap(),o[96..128].try_into().unwrap(),[0;32]];
        let xs=[o[32..96].try_into().unwrap(),o[128..192].try_into().unwrap(),[0;64]];
        let supplied:Vec<u64>=o[192..].chunks_exact(8).map(|s|u64::from_be_bytes(s.try_into().unwrap())).collect();
        let (opened,logs)=eval(seeds,xs,Some(&supplied),fold);
        for (slot,p) in [i,j].into_iter().enumerate() {
            if opened[slot]!=ys[p] || commit(r,p,&seeds[slot],&xs[slot],&opened[slot],&logs[slot])[..]!=h[p*32..p*32+32] {return false;}
        }
    } true
}
fn main(){
    let a:Vec<_>=env::args().collect(); let stmt=fs::read(&a[3]).unwrap();
    let fold=match &a[2][..]{"fold"=>true,"full"=>false,_=>panic!("profile")};
    match &a[1][..] {
        "prove"=>{let w:Out=fs::read(&a[5]).unwrap().try_into().unwrap(); let start=Instant::now(); let bytes=prove(&w,&stmt,fold); let ns=start.elapsed().as_nanos(); fs::write(&a[4],bytes).unwrap(); println!("{}",ns);},
        "verify"=>{let bytes=fs::read(&a[4]).unwrap(); let start=Instant::now();
            // A malformed carry word rejects cleanly, including in a hostile opening.
            let ok=std::panic::catch_unwind(||verify(&bytes,&stmt,fold)).unwrap_or(false);
            if !ok {std::process::exit(2);} println!("{}",start.elapsed().as_nanos());},
        _=>panic!("operation")
    }
}
'''


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    iv, rk = constants()
    tables = {'K': rk, 'IPAD': pad_state(0x36, iv, rk), 'OPAD': pad_state(0x5c, iv, rk)}
    source = RUST + '\n'.join(f'const {k}:[u64;{len(v)}]={v!r};' for k, v in tables.items())
    witness = hashlib.sha512(b'Sitoshi/full-master-proof/public-fixture/v1').digest()
    digest = hmac.digest(b'Bitcoin seed', witness, 'sha512')
    context = hashlib.sha256(b'Sitoshi/full-master-proof/fixture-spend-context/v1').digest()
    statement = digest + context
    results = {}
    with tempfile.TemporaryDirectory() as td:
        root = Path(td)
        src, binary = root / 'main.rs', root / 'master-proof'
        src.write_text(source)
        subprocess.run(['rustc', '--edition=2021', '-C', 'opt-level=3', src, '-o', binary], check=True)
        pub, secret = root / 'public', root / 'fixture-seed'
        pub.write_bytes(statement)
        secret.write_bytes(witness)
        for profile in ('full', 'fold'):
            proof = root / profile
            cmd = [binary, 'prove', profile, pub, proof, secret]
            prover_ns = int(subprocess.check_output(cmd))
            results[profile] = {'proof_bytes': proof.stat().st_size, 'prover_ns': prover_ns, 'verify_ns': []}
        secret.unlink()
        for order in [('full', 'fold'), ('fold', 'full'), ('full', 'fold')]:
            for profile in order:
                ns = int(subprocess.check_output([binary, 'verify', profile, pub, root / profile]))
                results[profile]['verify_ns'].append(ns)
        for profile in ('full', 'fold'):
            results[profile]['median_verify_ms'] = statistics.median(results[profile]['verify_ns']) / 1e6
            proof = root / profile
            verify = [binary, 'verify', profile, pub, proof]
            def reject(label, args):
                rc = subprocess.run(args, stdout=subprocess.PIPE, stderr=subprocess.PIPE).returncode
                if rc != 2:
                    raise RuntimeError(f'{profile} {label} returned {rc}, expected explicit rejection')
                return label
            controls = []
            for label, offset in [('master_scalar', 0), ('chain_code', 32), ('context', 64)]:
                changed = bytearray(statement)
                changed[offset] ^= 1
                pub.write_bytes(changed)
                controls.append(reject(label, verify))
            pub.write_bytes(statement)
            raw = proof.read_bytes()
            for label, data in [('truncated', raw[:-1]), ('trailing_byte', raw + b'\0'), ('last_opened_message', raw[:-1] + bytes([raw[-1] ^ 2]))]:
                proof.write_bytes(data)
                controls.append(reject(label, verify))
            proof.write_bytes(raw)
            other = 'full' if profile == 'fold' else 'fold'
            controls.append(reject('wrong_circuit', [binary, 'verify', other, pub, proof]))
            results[profile]['rejected_controls'] = controls
        saving = results['full']['proof_bytes'] - results['fold']['proof_bytes']
        if saving != ROUNDS * 8 * 8:
            raise RuntimeError(f'unexpected serialized difference {saving}')
    print(json.dumps({'status': 'PASS', 'profiles': results, 'serialized_bytes_saved': saving,
        'repetitions': ROUNDS, 'cpu': cpu, 'architecture': platform.machine(),
        'rustc': subprocess.check_output(['rustc', '--version'], text=True).strip(),
        'generated_rust_sha256': hashlib.sha256(source.encode()).hexdigest(),
        'public_instance_sha256': hashlib.sha256(statement).hexdigest(),
        'scope': 'Full master HMAC preimage on a public fixture. Fresh proof randomness per circuit. Native timings exclude process launch and file I/O. The verifier runs after deletion of the witness file. The experiment supplies an opaque context and measures an experimental Fiat-Shamir proof. SR-1 record parsing, Bitcoin transaction binding, wallet disclosure policy, independent cryptographic review and QROM security remain open.'}, sort_keys=True))


if __name__ == '__main__':
    main()
