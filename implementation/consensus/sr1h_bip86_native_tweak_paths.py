"""Measure the public BIP-86 claim stage of SIT-BIP-0501 on one Linux CPU.

Run from the repository root with python3. Bitcoin Core supplies both the
ranged descriptor addresses and their scriptPubKeys. Cargo builds the timed
receiver against a pinned rust-secp256k1 release. The first build needs the
crate cache or access to crates.io. All fixtures are public test data.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import socket
import statistics
import subprocess
import tempfile
import time
import tomllib
import urllib.error
import urllib.request


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sr1h_bip86_native_tweak_paths.json'
VERIFY_CMD = 'python3 implementation/consensus/sr1h_bip86_native_tweak_paths.py'
GENERATOR_X = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
TRIALS = 4
MANIFEST = '''[package]
name = "sitoshi_bip86_tweak_paths"
version = "0.1.0"
edition = "2021"

[dependencies]
secp256k1 = { version = "=0.29.1", default-features = false, features = ["std"] }
sha2 = "=0.10.9"
libc = "0.2"
'''

RUST = r'''use secp256k1::{All, PublicKey, Scalar, Secp256k1, SecretKey};
use sha2::{Digest, Sha256, Sha512};
use std::{env, fs, hint::black_box};

type Secp = Secp256k1<All>;
type Script = [u8; 34];

struct Branch {
    parent: PublicKey,
    inner: Sha512,
    outer: Sha512,
    tap: Sha256,
    scripts: Vec<Script>,
}

impl Branch {
    fn read(path: &str) -> Self {
        let bytes = fs::read(path).expect("Core fixture");
        assert_eq!(bytes.len(), 65 + 255 * 34);
        let parent = PublicKey::from_slice(&bytes[..33]).expect("compressed parent");
        let mut ipad = [0x36; 128];
        let mut opad = [0x5c; 128];
        for (i, &b) in bytes[33..65].iter().enumerate() {
            ipad[i] ^= b;
            opad[i] ^= b;
        }
        let tag = Sha256::digest(b"TapTweak");
        let scripts = bytes[65..].chunks_exact(34)
            .map(|s| s.try_into().expect("P2TR script")).collect();
        Self {
            parent,
            inner: Sha512::new().chain_update(ipad).chain_update(&bytes[..33]),
            outer: Sha512::new().chain_update(opad),
            tap: Sha256::new().chain_update(&tag).chain_update(&tag),
            scripts,
        }
    }
}

// Compare P+tG using the public tweak primitive with fixed-base generation
// followed by point addition. BIP-32 and BIP-341 both admit a zero tweak.
fn add<const SPLIT: bool>(ctx: &Secp, p: PublicKey, t: [u8; 32]) -> Option<PublicKey> {
    let scalar = Scalar::from_be_bytes(t).ok()?;
    if t == [0; 32] { return Some(p); }
    if SPLIT {
        let k = SecretKey::from_slice(&t).ok()?;
        p.combine(&PublicKey::from_secret_key(ctx, &k)).ok()
    } else {
        p.add_exp_tweak(ctx, &scalar).ok()
    }
}

fn check<const SPLIT: bool>(ctx: &Secp, b: &Branch, idx: usize, script: &Script) -> bool {
    if script[..2] != [0x51, 0x20] { return false; }
    let msg = b.inner.clone().chain_update((idx as u32).to_be_bytes()).finalize();
    let hmac = b.outer.clone().chain_update(msg).finalize();
    let Some(child) = add::<SPLIT>(ctx, b.parent, hmac[..32].try_into().unwrap())
        else { return false; };
    let enc = child.serialize();
    let internal = if enc[0] == 3 { child.negate(ctx) } else { child };
    let tweak: [u8; 32] = b.tap.clone().chain_update(&enc[1..]).finalize().into();
    let Some(output) = add::<SPLIT>(ctx, internal, tweak) else { return false; };
    output.serialize()[1..] == script[2..]
}

fn cpu_ns() -> i64 {
    let mut ts = libc::timespec { tv_sec: 0, tv_nsec: 0 };
    let rc = unsafe { libc::clock_gettime(libc::CLOCK_THREAD_CPUTIME_ID, &mut ts) };
    assert_eq!(rc, 0);
    ts.tv_sec as i64 * 1_000_000_000 + ts.tv_nsec as i64
}

fn timed<const SPLIT: bool>(ctx: &Secp, branch: &Branch, indices: &[usize]) -> i64 {
    let begin = cpu_ns();
    let valid = black_box(indices).iter().all(|&i| check::<SPLIT>(ctx, branch, i, &branch.scripts[i]));
    let elapsed = cpu_ns() - begin;
    assert!(black_box(valid) && elapsed > 0);
    elapsed
}

fn main() {
    let args: Vec<_> = env::args().collect();
    assert_eq!(args.len(), 4);
    let trials: usize = args[1].parse().unwrap();
    let ctx = Secp256k1::new();
    let branches = [Branch::read(&args[2]), Branch::read(&args[3])];
    for b in &branches {
        assert_eq!(add::<false>(&ctx, b.parent, [0; 32]), Some(b.parent));
        assert_eq!(add::<true>(&ctx, b.parent, [0; 32]), Some(b.parent));
        assert!(add::<false>(&ctx, b.parent, [255; 32]).is_none());
        assert!(add::<true>(&ctx, b.parent, [255; 32]).is_none());
        for (i, script) in b.scripts.iter().enumerate() {
            assert!(check::<false>(&ctx, b, i, script) && check::<true>(&ctx, b, i, script));
            let mut changed = *script;
            changed[33] ^= 1;
            assert!(!check::<false>(&ctx, b, i, &changed) && !check::<true>(&ctx, b, i, &changed));
        }
    }
    let mut rows = Vec::new();
    for trial in 0..trials {
        // 131 is coprime to 255. Each order visits every index exactly once.
        let indices: Vec<_> = (0..255).map(|i| (131 * i + 47 * trial) % 255).collect();
        for step in 0..255 {
            let count = 1 + (131 * step + 59 * trial) % 255;
            for (fixture, b) in branches.iter().enumerate() {
                let idx = &indices[..count];
                let direct_first = (trial + fixture + count) % 2 == 0;
                let (direct, split) = if direct_first {
                    let d = timed::<false>(&ctx, b, idx);
                    (d, timed::<true>(&ctx, b, idx))
                } else {
                    let s = timed::<true>(&ctx, b, idx);
                    (timed::<false>(&ctx, b, idx), s)
                };
                rows.push((fixture, count, trial, direct_first, direct, split));
            }
        }
    }
    for (f, n, r, first, d, s) in rows {
        println!("{f},{n},{r},{},{d},{s}", u8::from(first));
    }
}
'''


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def public_tpub(pub, chain):
    payload = bytes.fromhex('043587cf') + bytes(9) + chain + pub
    require(len(payload) == 78, 'extended public key length')
    raw = payload + hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    value = int.from_bytes(raw, 'big')
    result = ''
    while value:
        value, digit = divmod(value, 58)
        result = alphabet[digit] + result
    return result


def core_fixtures(tmp):
    datadir = tmp / 'core'
    datadir.mkdir()
    with socket.socket() as port_probe:
        port_probe.bind(('127.0.0.1', 0))
        port = port_probe.getsockname()[1]
    endpoint = f'http://127.0.0.1:{port}/'
    cookie = datadir / 'regtest' / '.cookie'
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def call_batch(calls):
        batch = [{'jsonrpc': '2.0', 'id': i, 'method': method, 'params': params}
                 for i, (method, params) in enumerate(calls)]
        auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
        req = urllib.request.Request(endpoint, data=json.dumps(batch).encode(), headers={
            'Content-Type': 'application/json', 'Authorization': 'Basic ' + auth})
        with opener.open(req, timeout=20) as reply:
            rows = json.load(reply)
        require(isinstance(rows, list) and len(rows) == len(batch), 'RPC batch length')
        by_id = {row['id']: row for row in rows}
        require(set(by_id) == set(range(len(batch))), 'RPC reply IDs')
        for row in rows:
            if row.get('error'):
                raise RuntimeError(str(row['error']))
        return [by_id[i]['result'] for i in range(len(batch))]

    daemon = subprocess.Popen(['bitcoind', '-regtest', f'-datadir={datadir}', '-listen=0',
                               '-connect=0', '-dnsseed=0', '-disablewallet=1', '-server=1',
                               '-printtoconsole=0', f'-rpcport={port}'])
    try:
        deadline = time.monotonic() + 30
        while True:
            require(daemon.poll() is None, 'private regtest daemon exited during startup')
            try:
                network = call_batch([('getnetworkinfo', [])])[0]
                break
            except (FileNotFoundError, urllib.error.URLError, RuntimeError):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.1)
        require(call_batch([('getblockchaininfo', [])])[0]['chain'] == 'regtest', 'chain')
        metadata = []
        paths = []
        for f in range(2):
            pub = bytes([2 + f]) + GENERATOR_X
            chain = hashlib.sha256(f'Sitoshi native tweak paths branch {f}'.encode()).digest()
            desc = f'tr({public_tpub(pub, chain)}/*)'
            desc = call_batch([('getdescriptorinfo', [desc])])[0]['descriptor']
            addrs = call_batch([('deriveaddresses', [desc, [0, 254]])])[0]
            require(len(addrs) == len(set(addrs)) == 255, 'descriptor address count')
            info = call_batch([('validateaddress', [addr]) for addr in addrs])
            scripts = [bytes.fromhex(row['scriptPubKey']) for row in info]
            require(all(row['isvalid'] for row in info), 'Core address validation')
            require(all(len(s) == 34 and s[:2] == b'\x51\x20' for s in scripts), 'P2TR script')
            payload = pub + chain + b''.join(scripts)
            path = tmp / f'branch{f}.bin'
            path.write_bytes(payload)
            paths.append(path)
            metadata.append({'id': f, 'descriptor': desc, 'sha256': sha(payload)})
        return network['subversion'], metadata, paths
    finally:
        if daemon.poll() is None:
            daemon.terminate()
            try:
                daemon.wait(timeout=15)
            except subprocess.TimeoutExpired:
                daemon.kill()
                daemon.wait()


def write_dataset(data):
    DATASET.parent.mkdir(exist_ok=True)
    name = None
    try:
        with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False, encoding='utf-8') as dst:
            name = dst.name
            json.dump(data, dst, allow_nan=False, separators=(',', ':'))
            dst.write('\n')
        os.replace(name, DATASET)
    finally:
        if name and os.path.exists(name):
            os.unlink(name)


def main():
    require(platform.system() == 'Linux', 'Linux thread CPU clock and affinity required')
    for exe in ('cargo', 'rustc', 'bitcoind'):
        require(shutil.which(exe), f'missing executable {exe}')
    with tempfile.TemporaryDirectory(prefix='sitoshi_bip86_native_') as temp:
        tmp = Path(temp)
        (tmp / 'src').mkdir()
        (tmp / 'Cargo.toml').write_text(MANIFEST, encoding='utf-8')
        (tmp / 'src/main.rs').write_text(RUST, encoding='utf-8')
        build_env = {**os.environ, 'CARGO_TARGET_DIR': str(tmp / 'target')}
        cargo = ['cargo', 'build', '--release', '--jobs', '2']
        cached = subprocess.run(cargo + ['--offline'], cwd=tmp, env=build_env, stderr=subprocess.PIPE, text=True)
        if cached.returncode:
            if 'offline' not in cached.stderr.lower():
                raise RuntimeError(cached.stderr)
            subprocess.run(cargo, cwd=tmp, env=build_env, check=True)
        binary = tmp / 'target/release/sitoshi_bip86_tweak_paths'
        core, fixtures, paths = core_fixtures(tmp)
        affinity = os.sched_getaffinity(0)
        cpu = min(affinity)
        try:
            os.sched_setaffinity(0, {cpu})
            require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
            output = subprocess.check_output([str(binary), str(TRIALS), *map(str, paths)], text=True)
        finally:
            os.sched_setaffinity(0, affinity)
        lock = (tmp / 'Cargo.lock').read_bytes()
        packages = [{'name': p['name'], 'version': p['version'], 'checksum': p.get('checksum')}
                    for p in tomllib.loads(lock.decode())['package']]
        binary_sha = sha(binary.read_bytes())

    rows = [list(map(int, line.split(','))) for line in output.splitlines()]
    expected = {(f, n, r) for f in range(2) for n in range(1, 256) for r in range(TRIALS)}
    require(len(rows) == len(expected) and {tuple(x[:3]) for x in rows} == expected, 'panel coverage')
    groups = {n: [] for n in range(1, 256)}
    for row in rows:
        require(len(row) == 6, 'timing row width')
        f, n, r, first, direct, split = row
        require(first == int((f + n + r) % 2 == 0) and min(direct, split) > 0, 'timing or order')
        groups[n].append(row)
    summary = []
    for n, group in groups.items():
        summary.append({'claims': n, 'direct_median_ms': statistics.median(x[4] for x in group) / 1e6,
                        'split_median_ms': statistics.median(x[5] for x in group) / 1e6,
                        'median_paired_split_over_direct': statistics.median(x[5] / x[4] for x in group)})
    data = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
            'verify_cmd': VERIFY_CMD, 'core': core, 'fixtures': fixtures, 'cpu': cpu,
            'host': platform.uname()._asdict(), 'rustc': subprocess.check_output(['rustc', '-Vv'], text=True).strip(),
            'cargo_lock_sha256': sha(lock), 'packages': packages, 'binary_sha256': binary_sha,
            'source_sha256': sha(Path(__file__).read_bytes()), 'trial_pairs_per_fixture_count': TRIALS,
            'clock': 'CLOCK_THREAD_CPUTIME_ID', 'raw_columns': ['fixture', 'claims', 'trial', 'direct_first',
                                                                'direct_ns', 'split_ns'],
            'scope': 'Warm public branch with prepared hash prefixes. Each timed call derives and compares every claimed P2TR script. Proof verification, envelope parsing, UTXO access, and block validation are outside the timer.',
            'implementations': {'direct': 'PublicKey::add_exp_tweak for both additions',
                                'split': 'PublicKey::from_secret_key then PublicKey::combine for both additions; each scalar is public'},
            'per_count': summary, 'raw': rows}
    write_dataset(data)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'paired_rows': len(rows),
                      'core_scripts': 510, 'panels': [summary[i - 1] for i in (1, 23, 255)]}))


if __name__ == '__main__':
    main()
