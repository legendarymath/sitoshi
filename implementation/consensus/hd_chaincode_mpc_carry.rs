//! Research benchmark for the BIP-32 master chain-code relation. Compile with rustc -O.
//! Three XOR-sharing parties, two adjacent views opened per repetition. Both profiles
//! use the same circuit except for addition. Only the right half of HMAC is public.
//! This experimental Fiat-Shamir protocol has no claimed Bitcoin or QROM security rating.
use std::{array, convert::TryInto, env, fs, io::Read, path::Path, process::Command, time::Instant};
use std::os::raw::{c_int, c_uint, c_void};

#[link(name="crypto")]
extern "C" {
    fn SHA512(d: *const u8, n: usize, out: *mut u8) -> *mut u8;
    fn EVP_sha512() -> *const c_void;
    fn HMAC(md: *const c_void, key: *const c_void, key_len: c_int, data: *const u8, n: usize, out: *mut u8, len: *mut c_uint) -> *mut u8;
}
const ROUNDS: usize = 219;
const MAGIC: &[u8] = b"SIT-HD-MPC1";
const KEY: &[u8] = b"Bitcoin seed";
type Bytes = [u8;32];
type Word = [u64;3];
const IV:[u64;8] = [0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179];
const K:[u64;80] = [
0x428a2f98d728ae22,0x7137449123ef65cd,0xb5c0fbcfec4d3b2f,0xe9b5dba58189dbbc,0x3956c25bf348b538,0x59f111f1b605d019,0x923f82a4af194f9b,0xab1c5ed5da6d8118,
0xd807aa98a3030242,0x12835b0145706fbe,0x243185be4ee4b28c,0x550c7dc3d5ffb4e2,0x72be5d74f27b896f,0x80deb1fe3b1696b1,0x9bdc06a725c71235,0xc19bf174cf692694,
0xe49b69c19ef14ad2,0xefbe4786384f25e3,0x0fc19dc68b8cd5b5,0x240ca1cc77ac9c65,0x2de92c6f592b0275,0x4a7484aa6ea6e483,0x5cb0a9dcbd41fbd4,0x76f988da831153b5,
0x983e5152ee66dfab,0xa831c66d2db43210,0xb00327c898fb213f,0xbf597fc7beef0ee4,0xc6e00bf33da88fc2,0xd5a79147930aa725,0x06ca6351e003826f,0x142929670a0e6e70,
0x27b70a8546d22ffc,0x2e1b21385c26c926,0x4d2c6dfc5ac42aed,0x53380d139d95b3df,0x650a73548baf63de,0x766a0abb3c77b2a8,0x81c2c92e47edaee6,0x92722c851482353b,
0xa2bfe8a14cf10364,0xa81a664bbc423001,0xc24b8b70d0f89791,0xc76c51a30654be30,0xd192e819d6ef5218,0xd69906245565a910,0xf40e35855771202a,0x106aa07032bbd1b8,
0x19a4c116b8d2d0c8,0x1e376c085141ab53,0x2748774cdf8eeb99,0x34b0bcb5e19b48a8,0x391c0cb3c5c95a63,0x4ed8aa4ae3418acb,0x5b9cca4f7763e373,0x682e6ff3d6b2b8a3,
0x748f82ee5defb2fc,0x78a5636f43172f60,0x84c87814a1f0ab72,0x8cc702081a6439ec,0x90befffa23631e28,0xa4506cebde82bde9,0xbef9a3f7b2c67915,0xc67178f2e372532b,
0xca273eceea26619c,0xd186b8c721c0c207,0xeada7dd6cde0eb1e,0xf57d4f7fee6ed178,0x06f067aa72176fba,0x0a637dc5a2c898a6,0x113f9804bef90dae,0x1b710b35131c471b,
0x28db77f523047d84,0x32caab7b40c72493,0x3c9ebe0a15c9bebc,0x431d67c49c100d4c,0x4cc5d4becb3e42b6,0x597f299cfc657e2a,0x5fcb6fab3ad6faec,0x6c44198c4a475817];
fn hash(x:&[u8])->[u8;64] { let mut h=[0;64]; unsafe { assert!(!SHA512(x.as_ptr(),x.len(),h.as_mut_ptr()).is_null()); } h }
fn oracle(seed:&[u8;64])->Bytes { let mut h=[0;64]; let mut n=0; unsafe { assert!(!HMAC(EVP_sha512(),KEY.as_ptr().cast(),KEY.len() as c_int,seed.as_ptr(),64,h.as_mut_ptr(),&mut n).is_null()); } assert_eq!(n,64); h[32..].try_into().unwrap() }
fn be(x:&[u8])->u64 { u64::from_be_bytes(x.try_into().unwrap()) }
fn public(x:u64)->Word { [x,0,0] }
fn xor(a:Word,b:Word)->Word { array::from_fn(|j|a[j]^b[j]) }
fn mix(a:Word,r:u32,s:u32,t:u32,shift:bool)->Word { a.map(|v|v.rotate_right(r)^v.rotate_right(s)^if shift {v>>t} else {v.rotate_right(t)}) }
struct Tape { seed:Bytes, counter:u64, pool:[u8;64], offset:usize }
impl Tape {
    fn new(seed:Bytes)->Self { Self{seed,counter:0,pool:[0;64],offset:64} }
    fn word(&mut self)->u64 {
        if self.offset==64 { let mut input=[0u8;41]; input[0]=1; input[1..33].copy_from_slice(&self.seed); input[33..].copy_from_slice(&self.counter.to_be_bytes()); self.pool=hash(&input); self.counter+=1; self.offset=0; }
        self.offset+=8; be(&self.pool[self.offset-8..self.offset])
    }
}
struct Circuit<'a> { packed:bool, plain:bool, first:Option<usize>, supplied:&'a [u8], tapes:[Tape;3], logs:[Vec<u8>;3], words:usize }
impl<'a> Circuit<'a> {
    fn new(packed:bool,first:Option<usize>,supplied:&'a [u8],seeds:[Bytes;3])->Self { Self{packed,plain:false,first,supplied,tapes:seeds.map(Tape::new),logs:array::from_fn(|_|Vec::new()),words:0} }
    fn masks(&mut self)->(Word,u64) {
        let known=self.first.map_or(0, |_|be(&self.supplied[self.words*8..self.words*8+8]));
        let hidden=self.first.map(|i|(i+2)%3);
        let masks=array::from_fn(|j|if Some(j)==hidden {0} else {self.tapes[j].word()});
        self.words+=1; (masks,known)
    }
    fn product(&self,x:Word,y:Word,r:Word,known:u64)->Word {
        array::from_fn(|j|{ let k=(j+1)%3;
            if self.first.is_none() || self.first==Some(j) { (x[j]&y[j])^(x[j]&y[k])^(x[k]&y[j])^r[j]^r[k] }
            else if self.first.map(|i|(i+1)%3)==Some(j) {known} else {0}
        })
    }
    fn record(&mut self,x:Word) { for j in 0..3 { if self.first.is_none() || self.first==Some(j) {self.logs[j].extend_from_slice(&x[j].to_be_bytes());} } }
    fn and(&mut self,a:Word,b:Word)->Word {
        if self.plain {return public(a[0]&b[0]);}
        let (r,known)=self.masks(); let z=self.product(a,b,r,known); self.record(z); z
    }
    fn add(&mut self,a:Word,b:Word)->Word {
        if self.plain {return public(a[0].wrapping_add(b[0]));}
        let propagate=xor(a,b);
        if self.packed {
            let (r,known)=self.masks(); let mut carry=[0;3]; let mut log=[0;3];
            // maj(a,b,c) = c XOR ((a XOR c) AND (b XOR c)). Each bit has a fresh mask.
            for bit in 0..63 { let mask=1u64<<bit; let z=self.product(xor(a,carry),xor(b,carry),r,known);
                for j in 0..3 {log[j]|=z[j]&mask; carry[j]|=((carry[j]^z[j])&mask)<<1;} }
            self.record(log); xor(propagate,carry)
        } else {
            let mut g=self.and(a,b); let mut p=propagate;
            for distance in [1,2,4,8,16,32] { let propagated=self.and(p,g.map(|v|v<<distance)); g=xor(g,propagated);
                if distance<32 {p=self.and(p,p.map(|v|v<<distance));} }
            xor(propagate,g.map(|v|v<<1))
        }
    }
    fn compress(&mut self,iv:[Word;8],block:[Word;16])->[Word;8] {
        let mut w=[[0;3];80]; w[..16].copy_from_slice(&block);
        for i in 16..80 {let x=self.add(w[i-16],mix(w[i-15],1,8,7,true)); let y=self.add(w[i-7],mix(w[i-2],19,61,6,true)); w[i]=self.add(x,y);}
        let mut h=iv;
        for i in 0..80 {let [a,b,c,d,e,f,g,z]=h; let ch=xor(g,self.and(e,xor(f,g))); let maj=xor(a,self.and(xor(a,b),xor(a,c)));
            let mut t=self.add(z,mix(e,14,18,41,false)); for term in [ch,public(K[i]),w[i]] {t=self.add(t,term);}
            let u=self.add(mix(a,28,34,39,false),maj); h=[self.add(t,u),a,b,c,self.add(d,t),e,f,g]; }
        array::from_fn(|i|self.add(iv[i],h[i]))
    }
    fn relation(&mut self,shares:&[[u8;64];3],pads:&[[Word;8];2])->[Bytes;3] {
        let mut block=[[0;3];16]; for i in 0..8 {block[i]=array::from_fn(|j|be(&shares[j][8*i..8*i+8]));}
        block[8]=public(1<<63); block[15]=public(192*8);
        let inner=self.compress(pads[0],block); block[..8].copy_from_slice(&inner); let outer=self.compress(pads[1],block);
        array::from_fn(|j|{let mut out=[0;32]; for i in 0..4 {out[8*i..8*i+8].copy_from_slice(&outer[4+i][j].to_be_bytes());} out})
    }
}
fn midstates()->[[Word;8];2] { [0x36u8,0x5c].map(|pad|{let mut bytes=[pad;128]; for (i,k) in KEY.iter().enumerate(){bytes[i]^=*k;}
    let mut c=Circuit::new(false,None,&[],[[0;32];3]); c.plain=true; c.compress(IV.map(public),array::from_fn(|i|public(be(&bytes[8*i..8*i+8])))) }) }
fn commit(packed:bool,round:usize,j:usize,seed:&Bytes,input:&[u8;64],log:&[u8],out:&Bytes)->Bytes {
    let mut v=Vec::with_capacity(log.len()+160); v.extend_from_slice(b"SIT-HD-view-1"); v.extend_from_slice(&[packed as u8,j as u8]); v.extend_from_slice(&(round as u32).to_be_bytes());
    v.extend_from_slice(seed); v.extend_from_slice(input); v.extend_from_slice(log); v.extend_from_slice(out); hash(&v)[..32].try_into().unwrap()
}
fn challenges(header:&[u8],statement:&Bytes)->Vec<usize> {
    let mut v=b"SIT-HD-open-1".to_vec(); v.extend_from_slice(statement); v.extend_from_slice(&(ROUNDS as u32).to_be_bytes()); v.extend_from_slice(header); let root=hash(&v);
    let mut trits=Vec::with_capacity(ROUNDS); for i in 0u32.. {let mut block=[0;68]; block[..64].copy_from_slice(&root); block[64..].copy_from_slice(&i.to_be_bytes());
        for b in hash(&block) { if b!=255 {trits.push((b%3) as usize); if trits.len()==ROUNDS {return trits;}} } } unreachable!()
}
struct PrivateRound {seeds:[Bytes;3], inputs:[[u8;64];3], logs:[Vec<u8>;3]}
fn prove(packed:bool,secret:&[u8;64],statement:&Bytes)->Vec<u8> {
    let mut entropy=fs::File::open("/dev/urandom").unwrap(); let pads=midstates(); let mut proof=MAGIC.to_vec(); proof.push(packed as u8); let mut rounds=Vec::new();
    for round in 0..ROUNDS {let mut seeds=[[0;32];3]; let mut inputs=[[0;64];3]; for s in &mut seeds {entropy.read_exact(s).unwrap();}
        for x in &mut inputs[..2] {entropy.read_exact(x).unwrap();} for b in 0..64 {inputs[2][b]=secret[b]^inputs[0][b]^inputs[1][b];}
        let mut c=Circuit::new(packed,None,&[],seeds); let outs=c.relation(&inputs,&pads);
        assert!((0..32).all(|b|outs[0][b]^outs[1][b]^outs[2][b]==statement[b]));
        for j in 0..3 {proof.extend_from_slice(&commit(packed,round,j,&seeds[j],&inputs[j],&c.logs[j],&outs[j])); proof.extend_from_slice(&outs[j]);}
        rounds.push(PrivateRound{seeds,inputs,logs:c.logs}); }
    let indices=challenges(&proof,statement); for (r,i) in rounds.into_iter().zip(indices) { let k=(i+1)%3;
        for j in [i,k] {proof.extend_from_slice(&r.seeds[j]); proof.extend_from_slice(&r.inputs[j]);} proof.extend_from_slice(&r.logs[k]); } proof
}
fn shape(packed:bool)->usize {let mut c=Circuit::new(packed,None,&[],[[0;32];3]); c.relation(&[[0;64];3],&midstates()); c.words*8}
fn verify(packed:bool,statement:&Bytes,proof:&[u8])->bool {
    let log_len=shape(packed); let start=MAGIC.len()+1; let header_len=start+ROUNDS*192; let opening_len=192+log_len;
    if proof.len()!=header_len+ROUNDS*opening_len || !proof.starts_with(MAGIC) || proof[MAGIC.len()]!=packed as u8 {return false;}
    let pads=midstates(); let indices=challenges(&proof[..header_len],statement);
    for (r,i) in indices.into_iter().enumerate() {let k=(i+1)%3; let header=&proof[start+r*192..start+(r+1)*192];
        if !(0..32).all(|b|header[32+b]^header[96+b]^header[160+b]==statement[b]) {return false;}
        let opening=&proof[header_len+r*opening_len..header_len+(r+1)*opening_len]; let mut seeds=[[0;32];3]; let mut inputs=[[0;64];3];
        for (n,j) in [i,k].into_iter().enumerate(){seeds[j].copy_from_slice(&opening[n*96..n*96+32]); inputs[j].copy_from_slice(&opening[n*96+32..n*96+96]);}
        let supplied=&opening[192..]; let mut c=Circuit::new(packed,Some(i),supplied,seeds); let outs=c.relation(&inputs,&pads);
        if c.words*8!=log_len {return false;}
        for j in [i,k] {let log=if j==i {&c.logs[i][..]} else {supplied}; let digest=commit(packed,r,j,&seeds[j],&inputs[j],log,&outs[j]);
            if digest[..]!=header[64*j..64*j+32] || outs[j][..]!=header[64*j+32..64*j+64] {return false;} }
    } true
}
fn hex(x:&[u8])->String {x.iter().map(|b|format!("{b:02x}")).collect()}
fn main() {
    let args:Vec<_>=env::args().collect();
    if args.get(1).map(String::as_str)==Some("verify") {assert_eq!(args.len(),5); let packed=match args[2].as_str(){"0"=>false,"1"=>true,_=>panic!("profile")};
        let s=args[3].as_bytes(); assert_eq!(s.len(),64); let statement:Bytes=array::from_fn(|i|u8::from_str_radix(std::str::from_utf8(&s[2*i..2*i+2]).unwrap(),16).unwrap());
        let proof=fs::read(&args[4]).unwrap(); let now=Instant::now(); assert!(verify(packed,&statement,&proof)); println!("{}",now.elapsed().as_nanos()); return; }
    assert_eq!(args.len(),2); let dir=Path::new(&args[1]); let mut secret=[0;64]; fs::File::open("/dev/urandom").unwrap().read_exact(&mut secret).unwrap(); let statement=oracle(&secret);
    let mut sizes=[0;2]; for (idx,packed) in [false,true].into_iter().enumerate() {let now=Instant::now(); let mut proof=prove(packed,&secret,&statement); let prove_ns=now.elapsed().as_nanos(); sizes[idx]=proof.len();
        let file=dir.join(format!("profile-{idx}.proof")); fs::write(&file,&proof).unwrap(); let mut samples=Vec::new(); for _ in 0..3 {let result=Command::new(env::current_exe().unwrap()).arg("verify").arg(idx.to_string()).arg(hex(&statement)).arg(&file).output().unwrap(); assert!(result.status.success(),"{}",String::from_utf8_lossy(&result.stderr)); samples.push(std::str::from_utf8(&result.stdout).unwrap().trim().parse::<u128>().unwrap());}
        let mut wrong=statement; wrong[0]^=1; assert!(!verify(packed,&wrong,&proof)); assert!(!verify(packed,&statement,&proof[..proof.len()-1])); proof.push(0); assert!(!verify(packed,&statement,&proof)); proof.pop();
        let opening_start=MAGIC.len()+1+ROUNDS*192; proof[opening_start+192]^=1; assert!(!verify(packed,&statement,&proof)); fs::remove_file(file).unwrap();
        let name=if packed {"packed_carry"} else {"parallel_prefix"}; let mut sorted=samples.clone(); sorted.sort_unstable();
        println!("{{\"profile\":\"{}\",\"public_chain_code_hex\":\"{}\",\"repetitions\":{},\"opened_neighbor_log_bytes_per_round\":{},\"proof_bytes\":{},\"under_30000_bytes\":{},\"prove_elapsed_ns\":{},\"verify_elapsed_ns\":{:?},\"median_verify_elapsed_ns\":{},\"negative_controls_rejected\":4}}",name,hex(&statement),ROUNDS,shape(packed),sizes[idx],sizes[idx]<30000,prove_ns,samples,sorted[1]);
    } assert!(sizes[1]<sizes[0]);
}
