use std::{array, process::Command, time::Instant};

type Word = [Bit; 64];
#[derive(Clone, Copy)]
struct Bit { shares: u8, depth: usize, public: bool }
fn known(v: u8) -> Bit { Bit { shares: v, depth: 0, public: true } }
fn xor(a: Bit, b: Bit) -> Bit {
    Bit { shares: a.shares ^ b.shares, depth: a.depth.max(b.depth), public: a.public && b.public }
}
fn next_party(x: u8) -> u8 { (x >> 1) | ((x & 1) << 2) }
fn parity(x: u8) -> u8 { (x.count_ones() & 1) as u8 }
fn word(x: u64) -> Word { array::from_fn(|i| known(((x >> i) & 1) as u8)) }

#[derive(Default)]
struct Round { count: usize, streams: [Vec<u8>; 3] }
impl Round {
    fn push(&mut self, bits: u8) {
        let shift = self.count % 8;
        for (i, stream) in self.streams.iter_mut().enumerate() {
            if shift == 0 { stream.push(0); }
            *stream.last_mut().unwrap() |= ((bits >> i) & 1) << shift;
        }
        self.count += 1;
    }
    fn at(&self, party: usize, pos: usize) -> u8 {
        assert!(pos < self.count);
        (self.streams[party][pos / 8] >> (pos % 8)) & 1
    }
}
struct Circuit<'a> {
    width: usize, rng: u64, rounds: Vec<Round>, replay: Option<(&'a [Round], usize)>, mismatch: bool,
}
impl<'a> Circuit<'a> {
    fn new(width: usize, case: u8, replay: Option<(&'a [Round], usize)>) -> Self {
        Self { width, rng: 0x812f59bd7264e037 ^ u64::from(case), rounds: vec![], replay, mismatch: false }
    }
    // Public, deterministic fixture tapes. They make the circuit experiment reproducible.
    fn sample(&mut self) -> u8 {
        self.rng ^= self.rng << 13;
        self.rng ^= self.rng >> 7;
        self.rng ^= self.rng << 17;
        self.rng as u8
    }
    fn private(&mut self, v: u8) -> Bit {
        let pair = self.sample() & 3;
        let full = pair | ((v ^ parity(pair)) << 2);
        let mask = self.replay.map_or(7, |(_, i)| (1 << i) | (1 << ((i + 1) % 3)));
        Bit { shares: full & mask, depth: 0, public: false }
    }
    fn and(&mut self, a: Bit, b: Bit) -> Bit {
        if a.public { return if a.shares == 0 { known(0) } else { b }; }
        if b.public { return if b.shares == 0 { known(0) } else { a }; }
        let depth = 1 + a.depth.max(b.depth);
        let tape = self.sample() & 7;
        let x = a.shares;
        let y = b.shares;
        let msg = (x & y) ^ (x & next_party(y)) ^ (next_party(x) & y) ^ tape ^ next_party(tape);
        if self.rounds.len() < depth { self.rounds.resize_with(depth, Round::default); }
        let round = &mut self.rounds[depth - 1];
        let shares = match self.replay {
            None => { round.push(msg); msg }
            Some((source, i)) => {
                let peer = (i + 1) % 3;
                let input = &source[depth - 1];
                let own = input.at(i, round.count);
                let adjacent = input.at(peer, round.count);
                self.mismatch |= own != ((msg >> i) & 1);
                round.count += 1;
                (own << i) | (adjacent << peer)
            }
        };
        Bit { shares, depth, public: false }
    }
    fn product(&mut self, bits: &[Bit]) -> Bit {
        if bits.len() == 1 { return bits[0]; }
        let (left, right) = bits.split_at(bits.len() / 2);
        let a = self.product(left);
        let b = self.product(right);
        self.and(a, b)
    }
    fn carry(&mut self, a: Bit, b: Bit, propagate: Bit, incoming: Bit) -> Bit {
        if incoming.public && incoming.shares == 0 { return self.and(a, b); }
        xor(a, self.and(propagate, xor(a, incoming)))
    }
    fn add(&mut self, a: Word, b: Word) -> Word {
        let p: Word = array::from_fn(|j| xor(a[j], b[j]));
        let mut out = word(0);
        let mut incoming = known(0);
        for start in (0..64).step_by(self.width) {
            let end = (start + self.width).min(64);
            let mut c = incoming;
            for j in start..end {
                out[j] = xor(p[j], c);
                if j + 1 < end || (start == 0 && end < 64) { c = self.carry(a[j], b[j], p[j], c); }
            }
            if end == 64 { break; }
            if start == 0 { incoming = c; continue; }
            // Compute this group's outgoing carry independently of its incoming carry.
            // Generate and propagate are disjoint, so their combination uses XOR.
            let mut generate = known(0);
            for j in start..end { generate = self.carry(a[j], b[j], p[j], generate); }
            let propagate = self.product(&p[start..end]);
            incoming = xor(generate, self.and(propagate, incoming));
        }
        out
    }
    fn sum(&mut self, words: &[Word]) -> Word {
        words[1..].iter().fold(words[0], |acc, &v| self.add(acc, v))
    }
}

const IV: [u64; 8] = [0x6a09e667f3bcc908,0xbb67ae8584caa73b,0x3c6ef372fe94f82b,0xa54ff53a5f1d36f1,0x510e527fade682d1,0x9b05688c2b3e6c1f,0x1f83d9abfb41bd6b,0x5be0cd19137e2179];
const K: [u64; 80] = [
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
fn sigma(w: Word, a: usize, b: usize, c: usize, shift: bool) -> Word {
    array::from_fn(|i| {
        let last = if shift && i + c >= 64 { known(0) } else { w[(i + c) % 64] };
        xor(xor(w[(i + a) % 64], w[(i + b) % 64]), last)
    })
}
fn compress(cx: &mut Circuit, state: [Word; 8], block: [Word; 16]) -> [Word; 8] {
    let mut schedule = Vec::from(block);
    let mut h = state;
    for t in 0..80 {
        if t >= 16 {
            let a = sigma(schedule[t - 15], 1, 8, 7, true);
            let b = sigma(schedule[t - 2], 19, 61, 6, true);
            schedule.push(cx.sum(&[schedule[t - 16], a, schedule[t - 7], b]));
        }
        let [a,b,c,d,e,f,g,hh] = h;
        let choose = array::from_fn(|j| xor(g[j], cx.and(e[j], xor(f[j],g[j]))));
        let maj = array::from_fn(|j| xor(a[j], cx.and(xor(a[j],b[j]), xor(a[j],c[j]))));
        let t1 = cx.sum(&[hh, sigma(e,14,18,41,false), choose, word(K[t]), schedule[t]]);
        let t2 = cx.add(sigma(a,28,34,39,false), maj);
        h = [cx.add(t1,t2),a,b,c,cx.add(d,t1),e,f,g];
    }
    array::from_fn(|i| cx.add(state[i], h[i]))
}
fn prefix(cx: &mut Circuit, pad: u8) -> [Word; 8] {
    let mut bytes = [pad; 128];
    for (i, v) in b"Bitcoin seed".iter().enumerate() { bytes[i] ^= *v; }
    let block = array::from_fn(|i| word(u64::from_be_bytes(bytes[8*i..8*i+8].try_into().unwrap())));
    compress(cx, IV.map(word), block)
}
fn finish(cx: &mut Circuit, state: [Word; 8], input: [Word; 8]) -> [Word; 8] {
    let mut block = [word(0); 16];
    block[..8].copy_from_slice(&input);
    block[8] = word(1u64 << 63);
    block[15] = word((128 + 64) * 8);
    compress(cx, state, block)
}
fn evaluate(cx: &mut Circuit, seed: &[u8; 64]) -> [Word; 8] {
    let input = array::from_fn(|i| {
        let n = u64::from_be_bytes(seed[8*i..8*i+8].try_into().unwrap());
        array::from_fn(|j| cx.private(((n >> j) & 1) as u8))
    });
    let inner = prefix(cx, 0x36);
    let outer = prefix(cx, 0x5c);
    let digest = finish(cx, inner, input);
    finish(cx, outer, digest)
}
fn digest_hex(words: &[Word; 8]) -> String {
    words.iter().map(|w| {
        let n = w.iter().enumerate().fold(0u64, |v,(j,b)| v | (u64::from(parity(b.shares)) << j));
        format!("{n:016x}")
    }).collect()
}
fn oracle(seed: &[u8; 64]) -> String {
    let hex: String = seed.iter().map(|b| format!("{b:02x}")).collect();
    let script = "import hmac,sys; print(hmac.digest(b'Bitcoin seed', bytes.fromhex(sys.argv[1]), 'sha512').hex())";
    let result = Command::new("python3").args(["-c", script, &hex]).output().unwrap();
    assert!(result.status.success());
    String::from_utf8(result.stdout).unwrap().trim().to_owned()
}
fn replay(width: usize, case: u8, seed: &[u8; 64], rounds: &[Round], party: usize, digest: &[Word; 8]) -> bool {
    let mut cx = Circuit::new(width, case, Some((rounds, party)));
    let observed = evaluate(&mut cx, seed);
    cx.rounds.iter().map(|r| r.count).eq(rounds.iter().map(|r| r.count)) && !cx.mismatch &&
        observed.iter().flatten().zip(digest.iter().flatten()).all(|(a,b)| ((a.shares ^ b.shares) >> party) & 1 == 0)
}
fn main() {
    let mut control_rounds = 0;
    let mut faster_depth = false;
    for width in [64, 4, 8, 16] {
        let mut shape = None;
        let mut replay_ns = Vec::new();
        for case in [0u8, 1, 37] {
            let seed = array::from_fn(|i| (i as u8).wrapping_mul(17).wrapping_add(case));
            let mut cx = Circuit::new(width, case, None);
            let digest = evaluate(&mut cx, &seed);
            assert_eq!(digest_hex(&digest), oracle(&seed));
            let gates: usize = cx.rounds.iter().map(|r| r.count).sum();
            let bytes: usize = cx.rounds.iter().flat_map(|r| &r.streams).map(Vec::len).sum();
            assert!(cx.rounds.iter().all(|r| r.count > 0 && r.streams.iter().all(|s| s.len() == (r.count + 7) / 8)));
            let measured = (gates, cx.rounds.len(), bytes);
            if let Some(prior) = shape { assert_eq!(prior, measured); }
            shape = Some(measured);
            for party in 0..3 {
                let start = Instant::now();
                assert!(replay(width, case, &seed, &cx.rounds, party, &digest));
                replay_ns.push(start.elapsed().as_nanos());
            }
            cx.rounds[0].streams[0][0] ^= 1;
            assert!(!replay(width, case, &seed, &cx.rounds, 0, &digest));
        }
        let (gates, rounds, bytes) = shape.unwrap();
        if width == 64 { control_rounds = rounds; } else { faster_depth |= rounds < control_rounds; }
        replay_ns.sort_unstable();
        println!("{{\"carry_width\":{width},\"and_gates\":{gates},\"dependent_rounds\":{rounds},\"three_packed_streams_B\":{bytes},\"median_one_party_fixture_replay_elapsed_ns\":{},\"replay_samples\":9,\"round_delta_vs_native_ripple\":{}}}", replay_ns[4], rounds as i64 - control_rounds as i64);
    }
    println!("{{\"status\":\"verified\",\"any_grouped_schedule_reduced_depth\":{faster_depth},\"scope\":\"Fixed 64-byte seed and public BIP-32 master HMAC key. Counts include executed Boolean gates and byte alignment per party per depth. Replay includes fixture-share generation and public pad evaluation. Commitments, openings, challenge repetitions and the rest of SR-1 are outside this measurement.\"}}");
}
