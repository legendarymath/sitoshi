use std::ffi::{c_void, CStr, CString};
use std::fs;
use std::io::{self, Read};
use std::os::raw::{c_char, c_int, c_long};
use std::path::Path;
use std::thread;

// Linux RunPod harness. Algorithm sizes are specific to FIPS 205 SHA2-128s.
const SIG: usize = 7856;
const WOTS: usize = 35 * 16;
const XMSS: usize = WOTS + 9 * 16;
const PREFIX: usize = SIG - 2 * XMSS;
const INPUTS: usize = 1024;
const OWNERS: usize = 16;
const MODES: [&str; 3] = ["raw", "input_order", "public_key_order"];

extern "C" {
    fn OQS_init();
    fn OQS_version() -> *const c_char;
    fn OQS_SIG_alg_count() -> c_int;
    fn OQS_SIG_alg_identifier(i: usize) -> *const c_char;
    fn OQS_SIG_new(name: *const c_char) -> *mut c_void;
    fn OQS_SIG_free(ctx: *mut c_void);
    fn OQS_SIG_keypair(ctx: *const c_void, pk: *mut u8, sk: *mut u8) -> c_int;
    fn OQS_SIG_sign(ctx: *const c_void, sig: *mut u8, len: *mut usize, msg: *const u8, mlen: usize, sk: *const u8) -> c_int;
    fn OQS_SIG_verify(ctx: *const c_void, msg: *const u8, mlen: usize, sig: *const u8, slen: usize, pk: *const u8) -> c_int;
    fn sched_getaffinity(pid: c_int, len: usize, mask: *mut u8) -> c_int;
    fn sched_setaffinity(pid: c_int, len: usize, mask: *const u8) -> c_int;
    fn clock_gettime(clock: c_int, t: *mut Timespec) -> c_int;
}
#[repr(C)] struct Timespec { sec: c_long, ns: c_long }
fn cpu_ns() -> u64 {
    let mut t = Timespec { sec: 0, ns: 0 };
    assert_eq!(unsafe { clock_gettime(3, &mut t) }, 0);
    t.sec as u64 * 1_000_000_000 + t.ns as u64
}
fn pin_verifier() -> usize {
    let mut allowed = [0u8; 128];
    assert_eq!(unsafe { sched_getaffinity(0, allowed.len(), allowed.as_mut_ptr()) }, 0);
    let cpu = (0..allowed.len()*8).find(|i| allowed[i/8] & (1 << (i%8)) != 0).unwrap();
    let mut one = [0u8; 128];
    one[cpu/8] = 1 << (cpu%8);
    assert_eq!(unsafe { sched_setaffinity(0, one.len(), one.as_ptr()) }, 0);
    cpu
}
fn text(p: *const c_char) -> String {
    assert!(!p.is_null());
    unsafe { CStr::from_ptr(p) }.to_str().unwrap().to_owned()
}
fn algorithm() -> String {
    for i in 0..unsafe { OQS_SIG_alg_count() } {
        let name = text(unsafe { OQS_SIG_alg_identifier(i as usize) });
        let compact: String = name.to_ascii_lowercase().chars().filter(char::is_ascii_alphanumeric).collect();
        if compact == "slhdsapuresha2128s" || compact == "slhdsasha2128s" { return name; }
    }
    panic!("FIPS 205 pure SLH-DSA-SHA2-128s is required")
}
struct Scheme(*mut c_void);
impl Scheme {
    fn new(name: &str) -> Self {
        let name = CString::new(name).unwrap();
        let ctx = unsafe { OQS_SIG_new(name.as_ptr()) };
        assert!(!ctx.is_null(), "algorithm disabled");
        Self(ctx)
    }
    fn key(&self) -> ([u8; 32], [u8; 64]) {
        let (mut pk, mut sk) = ([0; 32], [0; 64]);
        assert_eq!(unsafe { OQS_SIG_keypair(self.0, pk.as_mut_ptr(), sk.as_mut_ptr()) }, 0);
        (pk, sk)
    }
    fn sign(&self, msg: &[u8], sk: &[u8; 64]) -> Vec<u8> {
        let mut sig = vec![0; SIG];
        let mut len = 0;
        assert_eq!(unsafe { OQS_SIG_sign(self.0, sig.as_mut_ptr(), &mut len, msg.as_ptr(), msg.len(), sk.as_ptr()) }, 0);
        assert_eq!(len, SIG);
        sig
    }
    fn verify(&self, msg: &[u8], sig: &[u8], pk: &[u8; 32]) -> bool {
        unsafe { OQS_SIG_verify(self.0, msg.as_ptr(), msg.len(), sig.as_ptr(), sig.len(), pk.as_ptr()) == 0 }
    }
}
impl Drop for Scheme { fn drop(&mut self) { unsafe { OQS_SIG_free(self.0) } } }

struct Payment { pk: [u8; 32], msg: [u8; 32], sig: Vec<u8> }
fn corpus(name: &str, workers: usize) -> Vec<Payment> {
    let signer = Scheme::new(name);
    let keys: Vec<_> = (0..OWNERS).map(|_| signer.key()).collect();
    for i in 0..keys.len() { assert!(keys[..i].iter().all(|k| k.0 != keys[i].0)); }
    let mut records = thread::scope(|scope| {
        let mut jobs = Vec::new();
        for worker in 0..workers {
            let keys = &keys;
            jobs.push(scope.spawn(move || {
                let signer = Scheme::new(name);
                let mut rows = Vec::new();
                for i in (worker..INPUTS).step_by(workers) {
                    let mut msg = [0; 32];
                    msg[..14].copy_from_slice(b"SitoshiRelayV1");
                    msg[24..].copy_from_slice(&(i as u64).to_le_bytes());
                    let (pk, sk) = &keys[i % OWNERS];
                    rows.push((i, Payment { pk: *pk, msg, sig: signer.sign(&msg, sk) }));
                }
                rows
            }));
        }
        jobs.into_iter().flat_map(|job| job.join().unwrap()).collect::<Vec<_>>()
    });
    records.sort_unstable_by_key(|r| r.0);
    assert_eq!(records.len(), INPUTS);
    records.into_iter().map(|(_, p)| p).collect()
}

// The expected count and resolved input public keys form the common side information.
// Reference slots are direct-mapped by the first byte. A collision replaces the
// slot only after a literal. A reference copies a complete, equal-length value.
struct Cache { chains: Vec<Vec<u8>>, nodes: Vec<Vec<u8>> }
impl Cache {
    fn new() -> Self { Self { chains: vec![Vec::new(); 256], nodes: vec![Vec::new(); 256] } }
    fn slots(&mut self, chunk: usize) -> &mut [Vec<u8>] {
        if chunk % 10 == 0 { &mut self.chains } else { &mut self.nodes }
    }
}
fn chunk_len(j: usize) -> usize { if j % 10 == 0 { WOTS } else { 16 } }
fn order(keys: &[[u8; 32]], mode: u8) -> Vec<usize> {
    let mut indices: Vec<usize> = (0..keys.len()).collect();
    if mode == 2 { indices.sort_unstable_by_key(|&i| (keys[i], i)); }
    indices
}
struct Frame { bytes: Vec<u8>, chains: usize, nodes: usize }
fn encode(rows: &[Payment], keys: &[[u8; 32]], mode: u8) -> Frame {
    let mut frame = Frame { bytes: vec![mode], chains: 0, nodes: 0 };
    let mut cache = Cache::new();
    for i in order(keys, mode) {
        let sig = &rows[i].sig;
        if mode == 0 { frame.bytes.extend_from_slice(sig); continue; }
        frame.bytes.extend_from_slice(&sig[..PREFIX]);
        let flag_at = frame.bytes.len();
        frame.bytes.extend_from_slice(&[0; 3]);
        let mut offset = PREFIX;
        for j in 0..20 {
            let len = chunk_len(j);
            let value = &sig[offset..offset+len];
            offset += len;
            let slot = &mut cache.slots(j)[value[0] as usize];
            if slot.as_slice() == value {
                frame.bytes[flag_at + j/8] |= 1 << (j%8);
                frame.bytes.push(value[0]);
                if j % 10 == 0 { frame.chains += 1; } else { frame.nodes += 1; }
            } else {
                frame.bytes.extend_from_slice(value);
                slot.clear(); slot.extend_from_slice(value);
            }
        }
        assert_eq!(offset, SIG);
    }
    frame
}
fn take<'a>(input: &mut &'a [u8], n: usize) -> Result<&'a [u8], &'static str> {
    if input.len() < n { return Err("truncated field"); }
    let (field, rest) = input.split_at(n); *input = rest; Ok(field)
}
fn decode(mut input: &[u8], keys: &[[u8; 32]]) -> Result<Vec<Vec<u8>>, &'static str> {
    if keys.len() > INPUTS { return Err("batch too large"); }
    let mode = take(&mut input, 1)?[0];
    if mode > 2 { return Err("unknown mode"); }
    let mut decoded = vec![Vec::new(); keys.len()];
    let mut cache = Cache::new();
    for i in order(keys, mode) {
        if mode == 0 { decoded[i] = take(&mut input, SIG)?.to_vec(); continue; }
        let mut sig = Vec::with_capacity(SIG);
        sig.extend_from_slice(take(&mut input, PREFIX)?);
        let flags = take(&mut input, 3)?;
        if flags[2] & 0xf0 != 0 { return Err("reserved flag"); }
        for j in 0..20 {
            let len = chunk_len(j);
            let slots = cache.slots(j);
            if flags[j/8] & (1 << (j%8)) != 0 {
                let slot = &slots[take(&mut input, 1)?[0] as usize];
                if slot.len() != len { return Err("uninitialized slot"); }
                sig.extend_from_slice(slot);
            } else {
                let value = take(&mut input, len)?;
                let slot = &mut slots[value[0] as usize];
                slot.clear(); slot.extend_from_slice(value);
                sig.extend_from_slice(value);
            }
        }
        decoded[i] = sig;
    }
    if !input.is_empty() { return Err("trailing bytes"); } Ok(decoded)
}
fn controls(frame: &Frame, keys: &[[u8; 32]], rows: &[Payment], verifier: &Scheme) {
    let wire = &frame.bytes;
    let sigs = decode(wire, keys).unwrap();
    assert!(sigs.iter().zip(rows).all(|(s, p)| s == &p.sig));
    assert!(decode(&wire[..wire.len()-1], keys).is_err());
    let mut bad = wire.clone(); bad.push(0); assert!(decode(&bad, keys).is_err());
    bad = wire.clone(); bad[0] = 3; assert!(decode(&bad, keys).is_err());
    if wire[0] != 0 {
        bad = wire.clone(); bad[1+PREFIX+2] |= 0x80; assert!(decode(&bad, keys).is_err());
        bad = wire.clone(); bad[1+PREFIX] |= 1; assert!(decode(&bad, keys).is_err());
    }
    let first = order(keys, wire[0])[0];
    bad = wire.clone(); bad[1] ^= 1;
    let altered = decode(&bad, keys).unwrap();
    assert!(!verifier.verify(&rows[first].msg, &altered[first], &keys[first]));
    assert!(!verifier.verify(&rows[1].msg, &sigs[0], &keys[0]));
}
fn sample(frame: &Frame, keys: &[[u8; 32]], rows: &[Payment], verifier: &Scheme) -> (u64, u64) {
    let start = cpu_ns();
    let decoded = decode(&frame.bytes, keys).unwrap();
    let after_decode = cpu_ns();
    for (i, sig) in decoded.iter().enumerate() { assert!(verifier.verify(&rows[i].msg, sig, &keys[i])); }
    drop(decoded);
    (after_decode - start, cpu_ns() - start)
}
fn median(v: &[u64]) -> u64 { let mut a = v.to_vec(); a.sort_unstable(); a[a.len()/2] }
fn main() {
    unsafe { OQS_init() }; let name = algorithm(); let version = text(unsafe { OQS_version() });
    let workers = thread::available_parallelism().unwrap().get().min(32);
    let rows = corpus(&name, workers);
    let cpu = pin_verifier(); let verifier = Scheme::new(&name);
    let mut panels = Vec::new();
    for n in [16, 64, 256, INPUTS] {
        let batch = &rows[..n]; let keys: Vec<_> = batch.iter().map(|p| p.pk).collect();
        let frames: Vec<_> = (0..3).map(|m| encode(batch, &keys, m)).collect();
        let mut decoding = vec![Vec::new(); 3]; let mut totals = vec![Vec::new(); 3];
        for (m, frame) in frames.iter().enumerate() {
            let expected = 1 + n*SIG + if m == 0 { 0 } else { 3*n };
            assert_eq!(frame.bytes.len() + frame.chains*(WOTS-1) + frame.nodes*15, expected);
            controls(frame, &keys, batch, &verifier);
            sample(frame, &keys, batch, &verifier);
        }
        for pass in 0..5 {
            for j in 0..3 {
                let m = (pass+j)%3;
                let (d,t) = sample(&frames[m], &keys, batch, &verifier);
                decoding[m].push(d); totals[m].push(t);
            }
        }
        for m in 0..3 {
            let f = &frames[m];
            panels.push(format!("{{\"inputs\":{},\"keys\":{},\"mode\":\"{}\",\"wire_bytes\":{},\"raw_minus_wire_bytes\":{},\"wots_references\":{},\"node_references\":{},\"decode_thread_cpu_ns\":{:?},\"decode_and_verify_thread_cpu_ns\":{:?},\"median_total_thread_cpu_ns\":{}}}", n,OWNERS,MODES[m],f.bytes.len(),frames[0].bytes.len() as i64-f.bytes.len() as i64,f.chains,f.nodes,decoding[m],totals[m],median(&totals[m])));
        }
    }
    let mut source_hash = String::new(); io::stdin().read_to_string(&mut source_hash).unwrap();
    let hash = source_hash.trim(); assert!(hash.len()==64 && hash.bytes().all(|b| b.is_ascii_hexdigit()));
    let dataset = format!("{{\"status\":\"PASS\",\"source_sha256\":\"{}\",\"algorithm\":{:?},\"liboqs_version\":{:?},\"verifier_cpu\":{},\"signing_workers\":{},\"scope\":\"Relay payload on synthetic distinct messages. Known input count and resolved public keys supplied to all decoders. Fresh randomized keys and signatures per run. No consensus witness compression or Bitcoin TPS measurement.\",\"panels\":[{}]}}\n",hash,name,version,cpu,workers,panels.join(",\n"));
    let path = Path::new("benchmarks/slh128s_key_order_relay.json");
    let staging = path.with_extension(format!("{}.tmp",std::process::id()));
    fs::write(&staging, &dataset).unwrap(); fs::rename(staging, path).unwrap();
    println!("{}",dataset);
}
