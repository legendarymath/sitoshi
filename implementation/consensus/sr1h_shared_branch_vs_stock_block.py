"""Measure SR-1H public branch and claim work against a same-core stock reference.

Run on the Linux research pod with liboqs-python, OpenSSL and the cached
secp256k1 0.29.1 crate. All accounts in this experiment are synthetic.
"""
import hashlib
import hmac
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import tempfile

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sr1h_shared_branch_vs_stock_block.json'
ACCOUNTS = 8
CLAIMS = 255
PAYMENTS = 1024
P = 2**256 - 2**32 - 977
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798,
     0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    out_x = (slope * slope - x - u) % P
    return out_x, (slope * (x - out_x) - y) % P


def generator_powers():
    powers = [G]
    for _ in range(255):
        powers.append(add(powers[-1], powers[-1]))
    return powers


def point(scalar, powers):
    require(0 < scalar < N, 'invalid fixture scalar')
    total = None
    while scalar:
        bit = scalar & -scalar
        total = add(total, powers[bit.bit_length() - 1])
        scalar -= bit
    return total


def compressed(p):
    x, y = p
    return bytes([2 + (y & 1)]) + x.to_bytes(32, 'big')


def child(secret, public, chain, index):
    material = hmac.digest(chain, public + index.to_bytes(4, 'big'), 'sha512')
    offset = int.from_bytes(material[:32], 'big')
    derived = (secret + offset) % N
    require(offset < N and derived != 0, 'fixture hits BIP-32 invalid child')
    return derived, material[32:]


def account_fixtures(directory):
    powers = generator_powers()
    tag = sha(b'TapTweak')
    accounts = bytearray()
    oracle = bytearray()
    for number in range(ACCOUNTS):
        label = b'Sitoshi/SR1H/shared-step/fixture/' + bytes([number])
        secret = int.from_bytes(sha(label + b'/scalar'), 'big') % (N - 1) + 1
        chain = sha(label + b'/chain')
        public = compressed(point(secret, powers))
        accounts.extend(public + chain)
        branch, branch_chain = child(secret, public, chain, 0)
        branch_public = compressed(point(branch, powers))
        oracle.extend(branch_public + branch_chain)
        for index in range(CLAIMS):
            leaf, _ = child(branch, branch_public, branch_chain, index)
            x, y = point(leaf, powers)
            tweak = int.from_bytes(sha(tag + tag + x.to_bytes(32, 'big')), 'big')
            require(tweak < N, 'fixture hits invalid TapTweak')
            even_secret = N - leaf if y & 1 else leaf
            output, _ = point((even_secret + tweak) % N, powers)
            oracle.extend(b'\x51\x20' + output.to_bytes(32, 'big'))
    (directory / 'accounts').write_bytes(accounts)
    (directory / 'expected').write_bytes(oracle)
    return sha(oracle).hex()


def stock_fixtures(directory):
    records = bytearray()
    keys = set()
    for i in range(PAYMENTS):
        msg = sha(b'Sitoshi/ML-DSA-44/reference/' + i.to_bytes(4, 'big'))
        with oqs.Signature('ML-DSA-44') as signer:
            key = signer.generate_keypair()
            sig = signer.sign(msg)
        require(len(key) == 1312 and len(sig) == 2420, 'stock ML-DSA-44 dimensions')
        keys.add(key)
        records.extend(msg + key + sig)
    require(len(keys) == PAYMENTS, 'reference block contains a repeated key')
    (directory / 'payments').write_bytes(records)
    return sha(records).hex()


RUST = r'''use secp256k1::{PublicKey, Scalar, Secp256k1, VerifyOnly};
use std::{ffi::c_void, fs, ptr};

const ACCOUNTS: usize = 8;
const MAX: usize = 255;
const BLOCK: usize = 1024;
const RECORD: usize = 32 + 1312 + 2420;

#[link(name = "crypto")]
extern "C" {
    fn EVP_sha512() -> *const c_void;
    fn HMAC(md: *const c_void, key: *const u8, klen: i32, data: *const u8,
            dlen: usize, out: *mut u8, olen: *mut u32) -> *mut u8;
    fn SHA256(data: *const u8, len: usize, out: *mut u8) -> *mut u8;
}
#[link(name = "oqs")]
extern "C" {
    fn OQS_SIG_new(name: *const i8) -> *mut c_void;
    fn OQS_SIG_free(obj: *mut c_void);
    fn OQS_SIG_verify(obj: *const c_void, msg: *const u8, mlen: usize,
                      sig: *const u8, slen: usize, pk: *const u8) -> i32;
}

fn cpu_ns() -> u64 {
    let mut t = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    assert_eq!(unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut t) }, 0);
    t.tv_sec as u64 * 1_000_000_000 + t.tv_nsec as u64
}

fn sha(data: &[u8]) -> [u8; 32] {
    let mut out = [0u8; 32];
    assert!(!unsafe { SHA256(data.as_ptr(), data.len(), out.as_mut_ptr()) }.is_null());
    out
}

fn derive(ctx: &Secp256k1<VerifyOnly>, parent: &PublicKey, encoded: &[u8],
          chain: &[u8], index: u32) -> (PublicKey, [u8; 32]) {
    let mut msg = [0u8; 37];
    msg[..33].copy_from_slice(encoded);
    msg[33..].copy_from_slice(&index.to_be_bytes());
    let mut mac = [0u8; 64];
    let mut len = 0u32;
    assert_eq!(chain.len(), 32);
    let result = unsafe { HMAC(EVP_sha512(), chain.as_ptr(), 32, msg.as_ptr(),
                               msg.len(), mac.as_mut_ptr(), &mut len) };
    assert!(!result.is_null() && len == 64);
    let tweak = Scalar::from_be_bytes(mac[..32].try_into().unwrap()).unwrap();
    (parent.add_exp_tweak(ctx, &tweak).unwrap(), mac[32..].try_into().unwrap())
}

fn public_work(ctx: &Secp256k1<VerifyOnly>, accounts: &[u8], count: usize,
               tag: &[u8; 32], output: &mut Vec<u8>) {
    let mut preimage = [0u8; 96];
    preimage[..32].copy_from_slice(tag);
    preimage[32..64].copy_from_slice(tag);
    for record in accounts.chunks_exact(65) {
        let account = PublicKey::from_slice(&record[..33]).unwrap();
        let (branch, cc) = derive(ctx, &account, &record[..33], &record[33..], 0);
        let encoded = branch.serialize();
        if count == 0 {
            output.extend_from_slice(&encoded);
            output.extend_from_slice(&cc);
            continue;
        }
        for index in 0..count {
            let (leaf, _) = derive(ctx, &branch, &encoded, &cc, index as u32);
            let (internal, _) = leaf.x_only_public_key();
            preimage[64..].copy_from_slice(&internal.serialize());
            let tweak = Scalar::from_be_bytes(sha(&preimage)).unwrap();
            let (key, _) = internal.add_tweak(ctx, &tweak).unwrap();
            output.extend_from_slice(&[0x51, 0x20]);
            output.extend_from_slice(&key.serialize());
        }
    }
}

fn check_payment(obj: *const c_void, msg: &[u8], record: &[u8]) -> i32 {
    unsafe { OQS_SIG_verify(obj, msg.as_ptr(), msg.len(), record[1344..].as_ptr(),
                            2420, record[32..1344].as_ptr()) }
}

fn main() {
    let accounts = fs::read("accounts").unwrap();
    let oracle = fs::read("expected").unwrap();
    let stock = fs::read("payments").unwrap();
    assert_eq!(accounts.len(), ACCOUNTS * 65);
    assert_eq!(oracle.len(), ACCOUNTS * (65 + 34 * MAX));
    assert_eq!(stock.len(), BLOCK * RECORD);
    let obj = unsafe { OQS_SIG_new(b"ML-DSA-44\0".as_ptr().cast()) };
    assert_ne!(obj, ptr::null_mut());
    let first = &stock[..RECORD];
    let mut changed = first[..32].to_vec();
    changed[0] ^= 1;
    assert_ne!(check_payment(obj, &changed, first), 0);
    let ctx = Secp256k1::verification_only();
    let tag = sha(b"TapTweak");
    let counts = [0usize, 1, 23, MAX];
    let expected: Vec<Vec<u8>> = counts.iter().map(|&count| {
        let mut bytes = Vec::new();
        for account in oracle.chunks_exact(65 + 34 * MAX) {
            bytes.extend_from_slice(if count == 0 { &account[..65] }
                                    else { &account[65..65 + 34 * count] });
        }
        bytes
    }).collect();
    let mut output = Vec::with_capacity(ACCOUNTS * MAX * 34);
    // One warm-up round, then two five-round cycles with opposite order.
    for round in 0usize..11 {
        for slot in 0usize..5 {
            let trial = round.saturating_sub(1);
            let pos = if trial < 5 { slot } else { 4 - slot };
            let kind = (trial + pos) % 5;
            output.clear();
            let mut valid = 0;
            let begin = cpu_ns();
            if kind == 4 {
                for payment in stock.chunks_exact(RECORD) {
                    valid += usize::from(check_payment(obj, &payment[..32], payment) == 0);
                }
            } else {
                public_work(&ctx, &accounts, counts[kind], &tag, &mut output);
            }
            let elapsed = cpu_ns() - begin;
            if kind == 4 { assert_eq!(valid, BLOCK); }
            else { assert_eq!(output.as_slice(), expected[kind].as_slice()); }
            if round > 0 { println!("{} {} {} {}", trial, slot, kind, elapsed); }
        }
    }
    unsafe { OQS_SIG_free(obj); }
}
'''


def mapped_oqs():
    libraries = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6 and Path(fields[5]).name.startswith('liboqs.so'):
            libraries.add(Path(fields[5]).resolve(strict=True))
    require(len(libraries) == 1, f'expected one mapped liboqs, got {libraries}')
    return libraries.pop()


def native_panel(directory, library):
    manifest = '''[package]
name = "sr1h_shared_branch_panel"
version = "0.1.0"
edition = "2021"
[dependencies]
libc = "0.2"
secp256k1 = "=0.29.1"
'''
    (directory / 'src').mkdir()
    (directory / 'src/main.rs').write_text(RUST)
    (directory / 'Cargo.toml').write_text(manifest)
    (directory / 'liboqs.so').symlink_to(library)
    env = os.environ.copy()
    env['CARGO_TARGET_DIR'] = str(directory / 'target')
    env['LIBRARY_PATH'] = os.pathsep.join([str(directory), env.get('LIBRARY_PATH', '')]).rstrip(':')
    env['LD_LIBRARY_PATH'] = os.pathsep.join([str(library.parent), str(directory), env.get('LD_LIBRARY_PATH', '')]).rstrip(':')
    subprocess.run(['cargo', 'build', '--offline', '--release', '--quiet'],
                   cwd=directory, env=env, check=True)
    binary = directory / 'target/release/sr1h_shared_branch_panel'
    output = subprocess.check_output([str(binary)], cwd=directory, env=env, text=True)
    return [tuple(map(int, line.split())) for line in output.splitlines()]


def summarize(samples):
    labels = ['shared_branch', 'claims_1', 'claims_23', 'claims_255', 'stock_block']
    require(len(samples) == 50, 'incomplete panel')
    positions = {(trial, slot): (kind, ns) for trial, slot, kind, ns in samples}
    rows = []
    for trial in range(10):
        times = {}
        order = []
        for slot in range(5):
            kind, ns = positions[trial, slot]
            require(0 <= kind < 5 and ns > 0, 'invalid timing row')
            order.append(labels[kind])
            times[labels[kind]] = ns
        require(len(times) == 5, 'workload repeated in trial')
        rows.append({'trial': trial, 'order': order, 'thread_cpu_ns': times})
    for label in labels:
        for slot in range(5):
            require(sum(row['order'][slot] == label for row in rows) == 2, 'unbalanced order')
    panel = {}
    for label in labels[:-1]:
        per_account = [row['thread_cpu_ns'][label] / ACCOUNTS for row in rows]
        equivalents = [cost * PAYMENTS / row['thread_cpu_ns']['stock_block']
                       for cost, row in zip(per_account, rows)]
        panel[label] = {'median_us_per_account': statistics.median(per_account) / 1000,
                        'median_paired_stock_checks_per_account': statistics.median(equivalents)}
    panel['stock_block_median_ms'] = statistics.median(
        row['thread_cpu_ns']['stock_block'] for row in rows) / 1e6
    return rows, panel


def main():
    with tempfile.TemporaryDirectory(prefix='sr1h_shared_') as temp:
        directory = Path(temp).resolve()
        oracle_hash = account_fixtures(directory)
        stock_hash = stock_fixtures(directory)
        library = mapped_oqs()
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        rows, panel = summarize(native_panel(directory, library))
        result = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
                  'reference': 'ml-dsa-44', 'accounts': ACCOUNTS, 'max_claims': CLAIMS,
                  'distinct_stock_payments': PAYMENTS, 'oracle_sha256': oracle_hash,
                  'stock_fixture_sha256': stock_hash, 'stock_fixture_generation': 'fresh keys per run',
                  'machine': platform.machine(), 'kernel': platform.release(), 'logical_cpu': cpu,
                  'cpu_model': next((s.split(':', 1)[1].strip() for s in
                                     Path('/proc/cpuinfo').read_text().splitlines()
                                     if s.startswith('model name')), 'unreported'),
                  'rustc': subprocess.check_output(['rustc', '-Vv'], text=True).strip(),
                  'liboqs_sha256': sha(library.read_bytes()).hex(),
                  'cargo_lock_sha256': sha((directory / 'Cargo.lock').read_bytes()).hex(),
                  'rows': rows, 'summary': panel,
                  'scope': 'Warm single-thread public derivation from compressed account key and chain code. Shared branch includes key parsing and serialization of the derived branch and chain code. Claim panels derive that branch once per account and emit every script. Oracle comparison runs outside the timer. Stock timing covers signature checks over prepared digests. Full recovery verification, Bitcoin block processing and consumer-host qualification remain open.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False) as out:
        temporary = Path(out.name)
    try:
        temporary.write_text(json.dumps(result, indent=2, allow_nan=False) + '\n')
        require(json.loads(temporary.read_text()) == result, 'dataset readback differs')
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'summary': panel}))


if __name__ == '__main__':
    main()
