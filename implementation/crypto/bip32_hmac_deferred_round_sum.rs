// Compare two Boolean circuits for the BIP-32 master HMAC on a 64-byte seed.
// Python supplies SHA-512 constants, public test fixtures and an independent HMAC oracle.
// The Rust executable builds and prunes each circuit, emits the three masked views,
// then checks each opening using only two adjacent input shares, tapes and views.
use std::array::from_fn;
use std::convert::TryInto;
use std::process::Command;
use std::time::Instant;

type Word = [usize; 64];
type State = [Word; 8];

#[derive(Clone, Copy)]
enum Gate { Constant(u8), Input(usize), Xor(usize, usize), And(usize, usize) }

struct Circuit { gates: Vec<Gate> }
impl Circuit {
    fn new() -> Self {
        let mut gates = vec![Gate::Constant(0), Gate::Constant(1)];
        gates.extend((0..512).map(Gate::Input));
        Self { gates }
    }
    fn xor(&mut self, a: usize, b: usize) -> usize {
        if a == b { return 0; }
        if a == 0 { return b; }
        if b == 0 { return a; }
        self.gates.push(Gate::Xor(a, b));
        self.gates.len() - 1
    }
    fn and(&mut self, a: usize, b: usize) -> usize {
        if a == 0 || b == 0 { return 0; }
        if a == b || b == 1 { return a; }
        if a == 1 { return b; }
        self.gates.push(Gate::And(a, b));
        self.gates.len() - 1
    }
}

fn constant(x: u64) -> Word { from_fn(|i| ((x >> i) & 1) as usize) }
fn rotate(x: Word, n: usize) -> Word { from_fn(|i| x[(i+n) % 64]) }
fn shift(x: Word, n: usize) -> Word { from_fn(|i| if i+n < 64 { x[i+n] } else { 0 }) }
fn xor3(c: &mut Circuit, x: Word, y: Word, z: Word) -> Word {
    from_fn(|i| { let xy = c.xor(x[i], y[i]); c.xor(xy, z[i]) })
}
fn choice(c: &mut Circuit, x: Word, y: Word, z: Word) -> Word {
    from_fn(|i| { let yz = c.xor(y[i], z[i]); let v = c.and(x[i], yz); c.xor(z[i], v) })
}
// Given xy = x XOR y, majority(x,y,z) costs one AND.
fn carry(c: &mut Circuit, x: usize, xy: usize, z: usize) -> usize {
    let xz = c.xor(x, z);
    let v = c.and(xy, xz);
    c.xor(x, v)
}
fn majority(c: &mut Circuit, x: Word, y: Word, z: Word) -> Word {
    from_fn(|i| { let xy = c.xor(x[i], y[i]); carry(c, x[i], xy, z[i]) })
}
fn add(c: &mut Circuit, x: Word, y: Word) -> Word {
    let mut incoming = 0;
    from_fn(|i| {
        let xy = c.xor(x[i], y[i]);
        let sum = c.xor(xy, incoming);
        if i < 63 { incoming = carry(c, x[i], xy, incoming); }
        sum
    })
}
// The two output words sum to x+y+z modulo 2^64.
fn compress3(c: &mut Circuit, x: Word, y: Word, z: Word) -> (Word, Word) {
    let mut shifted = [0; 64];
    let sum = from_fn(|i| {
        let xy = c.xor(x[i], y[i]);
        if i < 63 { shifted[i+1] = carry(c, x[i], xy, z[i]); }
        c.xor(xy, z[i])
    });
    (sum, shifted)
}
fn compress(c: &mut Circuit, start: State, block: [Word; 16], k: &[u64], defer: bool) -> State {
    let mut w = [[0; 64]; 80];
    w[..16].copy_from_slice(&block);
    for t in 16..80 {
        let x = w[t-15]; let y = w[t-2];
        let s0 = xor3(c, rotate(x,1), rotate(x,8), shift(x,7));
        let s1 = xor3(c, rotate(y,19), rotate(y,61), shift(y,6));
        let (a,b) = compress3(c, w[t-16], s0, w[t-7]);
        let (a,b) = compress3(c, a, b, s1);
        w[t] = add(c, a, b);
    }
    let mut state = start;
    for t in 0..80 {
        let [a,b,cc,d,e,f,g,h] = state;
        let se = xor3(c, rotate(e,14), rotate(e,18), rotate(e,41));
        let sa = xor3(c, rotate(a,28), rotate(a,34), rotate(a,39));
        let ch = choice(c, e, f, g);
        let maj = majority(c, a, b, cc);
        let (u,v) = compress3(c, h, constant(k[t]), w[t]);
        let (u,v) = compress3(c, u, v, ch);
        let (u,v) = compress3(c, u, v, se);
        // T1 = u+v. Only this fork differs between the circuits.
        let (next_a,next_e) = if defer {
            let (es,ec) = compress3(c, u, v, d);
            let (asum,ac) = compress3(c, u, v, sa);
            let (asum,ac) = compress3(c, asum, ac, maj);
            (add(c, asum, ac), add(c, es, ec))
        } else {
            let t1 = add(c, u, v);
            let (asum,ac) = compress3(c, t1, sa, maj);
            (add(c, asum, ac), add(c, t1, d))
        };
        state = [next_a,a,b,cc,next_e,e,f,g];
    }
    from_fn(|i| add(c, start[i], state[i]))
}
fn hmac_half(c: &mut Circuit, iv: State, k: &[u64], pad: u8, message: State, defer: bool) -> State {
    let mut bytes = [pad; 128];
    for (i,b) in b"Bitcoin seed".iter().enumerate() { bytes[i] ^= *b; }
    let first = from_fn(|i| constant(u64::from_be_bytes(bytes[8*i..8*i+8].try_into().unwrap())));
    let mid = compress(c, iv, first, k, defer);
    let mut last = [[0; 64]; 16];
    last[..8].copy_from_slice(&message);
    last[8] = constant(1 << 63);
    last[15] = constant((128+64)*8);
    compress(c, mid, last, k, defer)
}

struct Plan {
    gates: Vec<Gate>, output: Vec<usize>, position: Vec<usize>,
    ands: usize, rounds: usize, stream_bytes: usize,
}
fn build(constants: &[u64], defer: bool) -> Plan {
    let mut c = Circuit::new();
    let iv = from_fn(|i| constant(constants[i]));
    let seed = from_fn(|w| from_fn(|i| 2 + 64*w + 8*(7-i/8) + i%8));
    let inner = hmac_half(&mut c, iv, &constants[8..], 0x36, seed, defer);
    let outer = hmac_half(&mut c, iv, &constants[8..], 0x5c, inner, defer);
    let mut output: Vec<_> = (0..512).map(|i| outer[i/64][8*(7-(i/8)%8)+i%8]).collect();
    let mut live = vec![false; c.gates.len()];
    for &i in &output { live[i] = true; }
    for i in (0..c.gates.len()).rev() {
        if live[i] { match c.gates[i] {
            Gate::And(a,b) | Gate::Xor(a,b) => { live[a] = true; live[b] = true; },
            _ => (),
        }}
    }
    let mut map = vec![0; live.len()];
    let mut gates = Vec::new();
    for (i,g) in c.gates.into_iter().enumerate() {
        if !live[i] { continue; }
        map[i] = gates.len();
        gates.push(match g {
            Gate::Xor(a,b) => Gate::Xor(map[a],map[b]),
            Gate::And(a,b) => Gate::And(map[a],map[b]), other => other,
        });
    }
    for i in &mut output { *i = map[*i]; }
    let mut depth = vec![0usize; gates.len()];
    let mut widths = vec![0usize];
    for (i,g) in gates.iter().enumerate() {
        match *g {
            Gate::Xor(a,b) => depth[i] = depth[a].max(depth[b]),
            Gate::And(a,b) => {
                depth[i] = 1 + depth[a].max(depth[b]);
                if widths.len() <= depth[i] { widths.resize(depth[i]+1, 0); }
                widths[depth[i]] += 1;
            }, _ => (),
        }
    }
    // Each party starts each dependent round at a new byte, including a short last byte.
    let mut stream_bytes = 0;
    let mut cursor: Vec<_> = widths.iter().map(|w| {
        let pos = 8*stream_bytes; stream_bytes += (w+7)/8; pos
    }).collect();
    let mut position = vec![0; gates.len()];
    for (i,g) in gates.iter().enumerate() {
        if matches!(g, Gate::And(_, _)) {
            position[i] = cursor[depth[i]]; cursor[depth[i]] += 1;
        }
    }
    Plan { gates, output, position, ands: widths.iter().sum(), rounds: widths.len()-1, stream_bytes }
}
fn python(script: &str, args: &[String]) -> Vec<u8> {
    let out = Command::new("python3").arg("-c").arg(script).args(args).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    out.stdout
}
const CONSTANTS: &str = r#"import math, struct, sys
primes = [p for p in range(2, 410) if all(p % q for q in range(2, math.isqrt(p)+1))][:80]
def cube_root(x):
    n = 1 << ((x.bit_length()+2)//3)
    while True:
        m = (2*n+x//(n*n))//3
        if m >= n: return n
        n = m
words = [math.isqrt(p << 128) for p in primes[:8]] + [cube_root(p << 192) for p in primes]
sys.stdout.buffer.write(struct.pack('>88Q', *(w % (1 << 64) for w in words)))"#;
const FIXTURE: &str = r#"import hashlib, hmac, sys
index, mode, width = sys.argv[1:]
def fixture(label, n):
    return hashlib.shake_256(('sitoshi-public-hmac-fixture/'+index+'/'+label).encode()).digest(n)
seed = fixture('seed', 64)
a, b = fixture('a', 64), fixture('b', 64)
c = bytes(x ^ y ^ z for x,y,z in zip(seed,a,b))
tapes = [fixture(mode+'/tape/'+str(p), int(width)) for p in range(3)]
sys.stdout.buffer.write(a+b+c+b''.join(tapes)+hmac.digest(b'Bitcoin seed',seed,'sha512'))"#;

fn bit(data: &[u8], pos: usize) -> u8 { (data[pos/8] >> (pos%8)) & 1 }
fn put(data: &mut [u8], pos: usize, v: u8) { data[pos/8] |= v << (pos%8); }
fn masked_and(x: [u8;2], y: [u8;2], r: u8, s: u8) -> u8 {
    (x[0]&y[0]) ^ (x[0]&y[1]) ^ (x[1]&y[0]) ^ r ^ s
}
fn emit(plan: &Plan, inputs: [&[u8];3], tapes: [&[u8];3]) -> [Vec<u8>;3] {
    let mut views: [Vec<u8>;3] = from_fn(|_| vec![0; plan.stream_bytes]);
    let mut values = vec![[0u8;3]; plan.gates.len()];
    for (i,g) in plan.gates.iter().enumerate() {
        let value = match *g {
            Gate::Constant(v) => [v;3], Gate::Input(j) => from_fn(|p| bit(inputs[p],j)),
            Gate::Xor(a,b) => from_fn(|p| values[a][p] ^ values[b][p]),
            Gate::And(a,b) => from_fn(|p| {
                let q = (p+1)%3; let pos = plan.position[i];
                let v = masked_and([values[a][p],values[a][q]], [values[b][p],values[b][q]],
                                   bit(tapes[p],pos), bit(tapes[q],pos));
                put(&mut views[p],pos,v); v
            }),
        };
        values[i] = value;
    }
    views
}
fn replay(plan: &Plan, inputs: [&[u8];2], tapes: [&[u8];2], views: [&[u8];2]) -> Option<[u8;64]> {
    let mut values = vec![[0u8;2]; plan.gates.len()];
    for (i,g) in plan.gates.iter().enumerate() {
        values[i] = match *g {
            Gate::Constant(v) => [v;2], Gate::Input(j) => from_fn(|p| bit(inputs[p],j)),
            Gate::Xor(a,b) => from_fn(|p| values[a][p] ^ values[b][p]),
            Gate::And(a,b) => {
                let pos = plan.position[i];
                let v = masked_and(values[a],values[b],bit(tapes[0],pos),bit(tapes[1],pos));
                if v != bit(views[0],pos) { return None; }
                [v,bit(views[1],pos)]
            },
        };
    }
    let mut digest = [0;64];
    for (i,&wire) in plan.output.iter().enumerate() { put(&mut digest,i,values[wire][0]); }
    Some(digest)
}
fn measure(constants: &[u64], defer: bool) -> (i64,i64,i64) {
    let mode = if defer { "deferred" } else { "normalized" };
    let plan = build(constants, defer);
    let width = plan.stream_bytes;
    let first = plan.gates.iter().position(|g| matches!(g,Gate::And(_, _))).unwrap();
    let mut samples = Vec::new();
    for index in 0..3 {
        let fixture = python(FIXTURE, &[index.to_string(),mode.to_string(),width.to_string()]);
        assert_eq!(fixture.len(), 256+3*width);
        let inputs = from_fn(|p| &fixture[64*p..64*(p+1)]);
        let tapes = from_fn(|p| &fixture[192+width*p..192+width*(p+1)]);
        let mut views = emit(&plan,inputs,tapes);
        assert_eq!(views.iter().map(Vec::len).sum::<usize>(),3*width);
        let mut digest = [0u8;64];
        for p in 0..3 {
            let q = (p+1)%3;
            let start = Instant::now();
            let share = replay(&plan,[inputs[p],inputs[q]],[tapes[p],tapes[q]],[&views[p],&views[q]]).unwrap();
            samples.push(start.elapsed().as_nanos());
            for i in 0..64 { digest[i] ^= share[i]; }
        }
        assert_eq!(&digest[..],&fixture[192+3*width..]);
        let pos = plan.position[first];
        views[0][pos/8] ^= 1 << (pos%8);
        assert!(replay(&plan,[inputs[0],inputs[1]],[tapes[0],tapes[1]],[&views[0],&views[1]]).is_none());
    }
    samples.sort_unstable();
    println!("{{\"circuit\":\"{}\",\"live_ANDs\":{},\"dependent_rounds\":{},\"three_stream_bytes\":{},\"one_party_replay_elapsed_ns_median\":{},\"replay_samples\":{}}}",mode,plan.ands,plan.rounds,3*width,samples[samples.len()/2],samples.len());
    (plan.ands as i64,plan.rounds as i64,(3*width) as i64)
}
fn main() {
    let bytes = python(CONSTANTS,&[]);
    let constants: Vec<_> = bytes.chunks_exact(8).map(|v| u64::from_be_bytes(v.try_into().unwrap())).collect();
    assert_eq!(constants.len(),88);
    let control = measure(&constants,false);
    let candidate = measure(&constants,true);
    println!("{{\"status\":\"verified\",\"deferred_minus_normalized_ANDs\":{},\"round_delta\":{},\"three_stream_byte_delta\":{},\"scope\":\"BIP-32 master HMAC only. Timings include native replay workspace allocation. Input shares, tapes, commitments, challenges and remaining SR-1 operations are excluded from stream bytes.\"}}",candidate.0-control.0,candidate.1-control.1,candidate.2-control.2);
}
