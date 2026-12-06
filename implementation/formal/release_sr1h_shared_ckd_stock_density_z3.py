"""Qualify the candidate shared-branch debit on one host against stock ML-DSA-44.

Run from the repository with Python on the Core pod. Add --archive to record
first-run evidence in the editorial draft after a successful Typst compile.
"""
import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
P = 2**256 - 2**32 - 977
N = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798, 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)
BATCH = 1024
CANDIDATE = 1584
MARKER = '// release-sr1h-native-shared-ckd-density-v1'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay():
    result = {}
    for name, (source, output) in REPLAYS.items():
        path = FORMAL / name
        assert sha(path.read_bytes()) == source, name
        raw = subprocess.check_output([sys.executable, str(path)], cwd=ROOT, timeout=120)
        assert output in {sha(raw), sha(raw.strip()), sha(raw.rstrip() + b'\n')}, (name, sha(raw))
        result[name] = {'source_sha256': source, 'stdout_sha256': sha(raw)}
    return result


def add(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if a == b else (v-y) * pow(u-x, -1, P)) % P
    xx = (slope*slope-x-u) % P
    return xx, (slope*(x-xx)-y) % P


def pub(k):
    assert 0 < k < N
    point, term = None, G
    while k:
        if k & 1:
            point = add(point, term)
        term = add(term, term)
        k >>= 1
    x, y = point
    return bytes([2 + (y & 1)]) + x.to_bytes(32, 'big')


def child(k, chain, index):
    prefix = b'\0' + k.to_bytes(32, 'big') if index >= 2**31 else pub(k)
    digest = hmac.digest(chain, prefix + index.to_bytes(4, 'big'), 'sha512')
    tweak = int.from_bytes(digest[:32], 'big')
    scalar = (k + tweak) % N
    assert tweak < N and scalar
    return scalar, digest[32:]


def branch_vectors():
    master = hmac.digest(b'Bitcoin seed', bytes(range(32)), 'sha512')
    node = int.from_bytes(master[:32], 'big'), master[32:]
    for i in (86, 0):
        node = child(*node, 2**31 + i)
    rows = []
    for account in range(32):
        k, chain = child(*node, 2**31 + account)
        pk = pub(k)
        for branch in (0, 1):
            derived, cc = child(k, chain, branch)
            rows.append(pk + chain + branch.to_bytes(4, 'big') + pub(derived) + cc)
    return b''.join(rows)


RUST = r'''
use std::{env, fs, hint::black_box, os::raw::{c_char, c_int, c_long, c_uint, c_void}};
use secp256k1::{PublicKey, Scalar, Secp256k1, VerifyOnly};

#[repr(C)] struct Clock { sec: c_long, ns: c_long }
extern "C" { fn clock_gettime(id: c_int, value: *mut Clock) -> c_int; }
#[link(name="crypto")]
extern "C" {
    fn EVP_sha512() -> *const c_void;
    fn HMAC(md: *const c_void, key: *const c_void, klen: c_int, msg: *const u8,
            len: usize, out: *mut u8, olen: *mut c_uint) -> *mut u8;
}
#[link(name="oqs")]
extern "C" {
    fn OQS_SIG_new(name: *const c_char) -> *mut c_void;
    fn OQS_SIG_verify(s: *const c_void, m: *const u8, ml: usize, sig: *const u8,
                      sl: usize, pk: *const u8) -> c_int;
    fn OQS_SIG_free(s: *mut c_void);
}
fn now() -> i64 {
    let mut t = Clock { sec: 0, ns: 0 };
    assert_eq!(unsafe { clock_gettime(3, &mut t) }, 0);
    t.sec as i64 * 1_000_000_000 + t.ns as i64
}
fn shared(ctx: &Secp256k1<VerifyOnly>, r: &[u8]) -> ([u8;33], [u8;32]) {
    let parent = PublicKey::from_slice(&r[..33]).unwrap();
    let mut msg = [0u8;37];
    msg[..33].copy_from_slice(&r[..33]);
    msg[33..].copy_from_slice(&r[65..69]);
    let mut digest = [0u8;64];
    let mut n = 0;
    let ptr = unsafe { HMAC(EVP_sha512(), r[33..65].as_ptr().cast(), 32,
                             msg.as_ptr(), msg.len(), digest.as_mut_ptr(), &mut n) };
    assert!(!ptr.is_null() && n == 64);
    let delta = Scalar::from_be_bytes(digest[..32].try_into().unwrap()).unwrap();
    let pk = parent.add_exp_tweak(ctx, &delta).unwrap().serialize();
    (pk, digest[32..].try_into().unwrap())
}
fn main() {
    let args: Vec<_> = env::args().collect();
    let branches = fs::read(&args[1]).unwrap();
    let signatures = fs::read(&args[2]).unwrap();
    assert_eq!(branches.len(), 64*134);
    assert_eq!(signatures.len(), 1024*(32+1312+2420));
    let ctx = Secp256k1::verification_only();
    for r in branches.chunks_exact(134) {
        let (pk, cc) = shared(&ctx, &r[..69]);
        assert_eq!(pk.as_slice(), &r[69..102]);
        assert_eq!(cc.as_slice(), &r[102..]);
    }
    let verifier = unsafe { OQS_SIG_new(b"ML-DSA-44\0".as_ptr().cast()) };
    assert!(!verifier.is_null());
    let timed_shared = || {
        let start = now();
        for _ in 0..16 {
            for r in branches.chunks_exact(134) { black_box(shared(&ctx, black_box(&r[..69]))); }
        }
        now()-start
    };
    let timed_stock = || {
        let start = now();
        for r in signatures.chunks_exact(3764) {
            let rc = unsafe { OQS_SIG_verify(verifier, r.as_ptr(), 32, r[1344..].as_ptr(),
                                             2420, r[32..1344].as_ptr()) };
            assert_eq!(rc, 0);
        }
        now()-start
    };
    timed_shared(); timed_stock();
    for i in 0..8 {
        let (a,b) = if i%2==0 { (timed_shared(),timed_stock()) }
                    else { let b=timed_stock(); (timed_shared(),b) };
        println!("{} {} {}",i,a,b);
    }
    unsafe { OQS_SIG_free(verifier); }
}
'''


def run_panel(tmp):
    vectors = branch_vectors()
    (tmp / 'branches').write_bytes(vectors)
    with (tmp / 'stock').open('wb') as stream, oqs.Signature('ML-DSA-44') as signer:
        for i in range(BATCH):
            msg = hashlib.sha256(b'Sitoshi shared CKD stock reference v1' + i.to_bytes(4, 'big')).digest()
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            assert len(pk) == 1312 and len(sig) == 2420
            stream.write(msg + pk + sig)
    libraries = {Path(line.split()[-1]).resolve() for line in Path('/proc/self/maps').read_text().splitlines() if '/liboqs.so' in line}
    assert len(libraries) == 1, libraries
    lib = libraries.pop()
    (tmp / 'liboqs.so').symlink_to(lib)
    (tmp / 'Cargo.toml').write_text('[package]\nname="sharedckd"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nsecp256k1="=0.29.1"\n')
    (tmp / 'src').mkdir()
    (tmp / 'src/main.rs').write_text(RUST)
    env = os.environ.copy()
    env['CARGO_TARGET_DIR'] = str(tmp / 'target')
    env['LIBRARY_PATH'] = os.pathsep.join([str(tmp), env.get('LIBRARY_PATH', '')]).rstrip(os.pathsep)
    env['LD_LIBRARY_PATH'] = os.pathsep.join([str(lib.parent), str(tmp), env.get('LD_LIBRARY_PATH', '')]).rstrip(os.pathsep)
    subprocess.run(['cargo', 'build', '--offline', '--release', '--quiet'], cwd=tmp, env=env, check=True, timeout=180)
    raw = subprocess.check_output([str(tmp / 'target/release/sharedckd'), str(tmp / 'branches'), str(tmp / 'stock')], env=env, text=True, timeout=120)
    rows = [tuple(map(int, line.split())) for line in raw.splitlines()]
    assert [i for i, _, _ in rows] == list(range(8)) and all(a > 0 and b > 0 for _, a, b in rows)
    return rows, {'branch_fixture_sha256': sha(vectors), 'stock_fixture_sha256': sha((tmp / 'stock').read_bytes()), 'liboqs_sha256': sha(lib.read_bytes()), 'cargo_lock_sha256': sha((tmp / 'Cargo.lock').read_bytes())}


def certify(rows):
    # For shared debit q, a trial qualifies if mean shared CPU <= (6/5)*H*q/4M.
    # H is the paired stock ML-DSA block CPU, in thread nanoseconds.
    data = []
    q = z3.Int('shared_debit_wu')
    solver = z3.Solver()
    solver.add(q >= 0)
    for i, shared, stock in rows:
        num, den = 5 * 4_000_000 * shared, 6 * BATCH * stock
        wu = (num + den - 1) // den
        data.append({'trial': i+1, 'shared_batch_ns': shared, 'stock_block_ns': stock, 'required_wu': wu})
        solver.add(den*q >= num)
    minimum = max(d['required_wu'] for d in data)
    for constraint, expected in ((q == minimum, z3.sat), (q < minimum, z3.unsat), (q == CANDIDATE, z3.sat if CANDIDATE >= minimum else z3.unsat)):
        solver.push()
        solver.add(constraint)
        assert solver.check() == expected
        solver.pop()
    return data, minimum


def archive(data, minimum, cpu, provenance):
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        return 'first panel already recorded'
    covered = sum(d['required_wu'] <= CANDIDATE for d in data)
    section = f'\n\n{MARKER}\n== SR-1H shared BIP-32 branch derivation\n\nTurn 1824 proposed a fixed 1,584 WU charge once per envelope. On RunPod logical CPU {cpu}, the candidate covered {covered} of 8 paired trials against a stock block of 1,024 ML-DSA-44 verifications. The smallest debit covering all eight batch means was {minimum:,} WU. Each derivation parsed the compressed account key, computed HMAC-SHA512, added the public tweak with rust-secp256k1 0.29.1, and returned the compressed child key and chain code. An independent private-derivation oracle matched both outputs for 64 public test vectors.\n\n'
    section += '#table(columns: 4, [Trial], [1,024 branch steps (ms)], [Stock block (ms)], [Required WU],\n'
    for d in data:
        section += '[{}], [{:.3f}], [{:.3f}], [{}],\n'.format(d['trial'], d['shared_batch_ns']/1e6, d['stock_block_ns']/1e6, d['required_wu'])
    section += ')\n\nThe first operation alternated across trials. Integer comparisons used unrounded thread CPU nanoseconds. The branch fixtures repeat in a warm working set. The charge is a candidate for offline qualification. Fixing consensus constants, qualifying consumer CPUs and verifying the complete receiver remain open under the Red-Team veto.\n'
    section += '\nBranch fixture digest prefix `'+provenance['branch_fixture_sha256'][:16]+'`.\n'
    candidate = original + section.encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        path = Path(f.name)
        f.write(candidate)
    try:
        path.chmod(DRAFT.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(tmp)/'draft.pdf')], cwd=ROOT, check=True, timeout=180)
        assert DRAFT.read_bytes() == original, 'concurrent draft edit; retry against current text'
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)
    return 'recorded first panel after successful draft compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    assert sha((ROOT/'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf').read_bytes()) == PUBLIC_HASH
    proofs = replay()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        rows, provenance = run_panel(Path(tmp))
    data, minimum = certify(rows)
    recorded = archive(data, minimum, cpu, provenance) if args.archive else 'verification only'
    print(json.dumps({'harness_status': 'PASS', 'candidate_wu': CANDIDATE, 'candidate_covers_panel': minimum <= CANDIDATE, 'smallest_panel_wu': minimum, 'paired_trials': data, 'cpu': cpu, 'provenance': provenance, 'replays': proofs, 'z3_version': z3.get_version_string(), 'archive': recorded, 'public_v09_sha256': PUBLIC_HASH, 'scope': 'Warm batch means on one core against its paired stock ML-DSA reference. Full receiver, consumer-host coverage and consensus parameter selection remain open.', 'vote': 'WORKING'}, sort_keys=True))


if __name__ == '__main__':
    main()
