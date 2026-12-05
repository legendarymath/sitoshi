"""Paired native verifier timings for the BIP342 and SIT-BIP-0002 R6.8 backends.

Run from the repository root with python3 -u. Cargo uses its local cache first.
Python provisions public fixtures. Only the Rust child measures verification.
"""
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import subprocess
import sys
import tempfile


PROFILES = {
    'ml44': (('ML-DSA-44',), 1312, 2420),
    'falcon_padded': (('Falcon-padded-512',), 897, 666),
    'sha2_128s': (('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s',
                   'SPHINCS+-SHA2-128s-simple'), 32, 7856),
}
ARMS = ['schnorr_fresh', 'schnorr_cached', *PROFILES]
ROUNDS = 10
BATCH = 96
RESULT = Path('benchmarks/r68_secp_oqs_native_rounds.json')

MANIFEST = '''[package]
name = "sitoshi-native-rounds"
version = "0.1.0"
edition = "2021"

[dependencies]
secp256k1 = "=0.29.1"
'''

BUILD = '''fn main() {
    let lib = std::env::var("SITOSHI_OQS_LIBRARY").unwrap();
    println!("cargo:rustc-link-arg={}", lib);
    println!("cargo:rerun-if-env-changed=SITOSHI_OQS_LIBRARY");
}
'''

NATIVE = r'''use secp256k1::{schnorr::Signature, All, Keypair, Message, Secp256k1, SecretKey, XOnlyPublicKey};
use std::ffi::{c_char, c_int, c_void, CString};
use std::{env, fs, time::Instant};

extern "C" {
    fn OQS_init();
    fn OQS_SIG_new(name: *const c_char) -> *mut c_void;
    fn OQS_SIG_free(sig: *mut c_void);
    fn OQS_SIG_verify(sig: *const c_void, msg: *const u8, msg_len: usize,
                      signature: *const u8, sig_len: usize, pk: *const u8) -> c_int;
}

struct PqProfile {
    handle: *mut c_void,
    keys: Vec<Vec<u8>>,
    signatures: Vec<Vec<u8>>,
}

impl PqProfile {
    fn load(name: &str, slot: usize) -> Self {
        let name = CString::new(name).unwrap();
        let handle = unsafe { OQS_SIG_new(name.as_ptr()) };
        assert!(!handle.is_null(), "liboqs could not construct {:?}", name);
        let load = |kind: &str| (0..3).map(|i|
            fs::read(format!("pq-{}-{}-{}", slot, i, kind)).unwrap()).collect();
        Self { handle, keys: load("pk"), signatures: load("sig") }
    }

    fn verify(&self, i: usize, msg: &[u8]) -> bool {
        let signature = &self.signatures[i];
        let result = unsafe { OQS_SIG_verify(self.handle, msg.as_ptr(), msg.len(),
            signature.as_ptr(), signature.len(), self.keys[i].as_ptr()) };
        match result { 0 => true, -1 => false, other => panic!("unexpected OQS status {}", other) }
    }
}

impl Drop for PqProfile {
    fn drop(&mut self) { unsafe { OQS_SIG_free(self.handle) }; }
}

struct Fixture {
    bytes: [[u8; 32]; 2],
    messages: [Message; 2],
    raw_key: [u8; 32],
    parsed_key: XOnlyPublicKey,
    signature: Signature,
}

impl Fixture {
    fn new(secp: &Secp256k1<All>, index: usize) -> Self {
        let digest: [u8; 32] = fs::read(format!("msg-{}", index)).unwrap().try_into().unwrap();
        let mut changed = digest;
        changed[0] ^= 1;
        let messages = [Message::from_digest(digest), Message::from_digest(changed)];
        // Public benchmark keys used only for these synthetic digests.
        let mut scalar = [0u8; 32];
        scalar[31] = index as u8 + 1;
        let secret = SecretKey::from_slice(&scalar).unwrap();
        let pair = Keypair::from_secret_key(secp, &secret);
        let (parsed_key, _) = pair.x_only_public_key();
        let signature = secp.sign_schnorr_no_aux_rand(&messages[0], &pair);
        Self { bytes: [digest, changed], messages, raw_key: parsed_key.serialize(), parsed_key, signature }
    }
}

fn check(secp: &Secp256k1<All>, fixtures: &[Fixture], pq: &[PqProfile],
         arm: usize, i: usize, changed: usize) -> bool {
    let f = &fixtures[i];
    match arm {
        0 => {
            let key = XOnlyPublicKey::from_slice(&f.raw_key).unwrap();
            secp.verify_schnorr(&f.signature, &f.messages[changed], &key).is_ok()
        }
        1 => secp.verify_schnorr(&f.signature, &f.messages[changed], &f.parsed_key).is_ok(),
        _ => pq[arm - 2].verify(i, &f.bytes[changed]),
    }
}

fn main() {
    let args: Vec<String> = env::args().skip(1).collect();
    assert_eq!(args.len(), 5);
    let rounds: usize = args[0].parse().unwrap();
    let batch: usize = args[1].parse().unwrap();
    assert!(batch > 0 && batch % 3 == 0);
    unsafe { OQS_init() };
    let pq: Vec<_> = args[2..].iter().enumerate().map(|(i, n)| PqProfile::load(n, i)).collect();
    let secp = Secp256k1::new();
    let fixtures: Vec<_> = (0..3).map(|i| Fixture::new(&secp, i)).collect();
    for arm in 0..5 {
        for changed in 0..2 {
            for i in 0..3 {
                assert_eq!(check(&secp, &fixtures, &pq, arm, i, changed), changed == 0);
            }
        }
    }
    for round in 0..rounds {
        for position in 0..10 {
            let case = (round + position) % 10;
            let (arm, changed) = (case / 2, case % 2);
            let mut accepted = 0;
            let start = Instant::now();
            for j in 0..batch {
                accepted += check(&secp, &fixtures, &pq, arm, (j + round) % 3, changed) as usize;
            }
            let ns = start.elapsed().as_nanos();
            assert_eq!(accepted, if changed == 0 { batch } else { 0 });
            println!("{} {} {} {} {} {}", round, position, arm, changed, accepted, ns);
        }
    }
}
'''


def sha(data):
    return hashlib.sha256(data).hexdigest()


def mapped_oqs_library():
    paths = set()
    for row in Path('/proc/self/maps').read_text().splitlines():
        fields = row.split(maxsplit=5)
        if len(fields) == 6:
            path = Path(fields[5]); name = path.name
            if (name == 'liboqs.so' or name.startswith('liboqs.so.')) and path.is_file():
                paths.add(path.resolve())
    if len(paths) != 1:
        raise RuntimeError(f'Expected one mapped liboqs shared object, found {paths}')
    return paths.pop()


def provision(work, oqs):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    digests = [hashlib.sha256(f'Sitoshi R6.8 native verifier fixture {i}'.encode()).digest() for i in range(3)]
    for i, digest in enumerate(digests):
        (work / f'msg-{i}').write_bytes(digest)
    profiles = {}
    for slot, (label, (aliases, pk_size, sig_size)) in enumerate(PROFILES.items()):
        name = next((candidate for candidate in aliases if candidate in enabled), None)
        if name is None:
            raise RuntimeError(f'Missing {label} backend. Enabled mechanisms: {sorted(enabled)}')
        print(f'Provisioning {name}', flush=True)
        fingerprints = []
        for i, digest in enumerate(digests):
            with oqs.Signature(name) as signer:
                key = signer.generate_keypair()
                signature = signer.sign(digest)
                if (len(key), len(signature)) != (pk_size, sig_size):
                    raise ValueError(f'{name} fixture {i} has unexpected wire widths')
                if not signer.verify(digest, signature, key):
                    raise ValueError(f'{name} fixture {i} failed before timing')
            (work / f'pq-{slot}-{i}-pk').write_bytes(key)
            (work / f'pq-{slot}-{i}-sig').write_bytes(signature)
            fingerprints.append({'pk_sha256': sha(key), 'signature_sha256': sha(signature)})
        profiles[label] = {'backend': name, 'public_key_B': pk_size, 'signature_B': sig_size,
                           'fixtures': fingerprints}
    return profiles, [d.hex() for d in digests]


def build(work, env):
    (work / 'src').mkdir()
    (work / 'src/main.rs').write_text(NATIVE)
    (work / 'Cargo.toml').write_text(MANIFEST)
    (work / 'build.rs').write_text(BUILD)
    cmd = ['cargo', 'build', '--release']
    cached = subprocess.run([*cmd, '--offline'], cwd=work, env=env, text=True, stderr=subprocess.PIPE)
    if cached.returncode:
        print(cached.stderr, file=sys.stderr, flush=True)
        if 'offline' not in cached.stderr.lower():
            cached.check_returncode()
        subprocess.run(cmd, cwd=work, env=env, check=True, timeout=180)


def unpack(output):
    rows = []
    seen = set()
    for line in output.splitlines():
        r, pos, arm, changed, accepted, ns = map(int, line.split())
        if not (0 <= r < ROUNDS and 0 <= pos < 10 and 0 <= arm < len(ARMS) and changed in (0, 1)):
            raise ValueError(f'Invalid batch coordinates: {line}')
        if ((r, pos) in seen or (r + pos) % 10 != 2 * arm + changed or ns <= 0
                or accepted != (0 if changed else BATCH)):
            raise ValueError(f'Invalid batch result: {line}')
        seen.add((r, pos))
        rows.append({'round': r, 'position': pos, 'arm': ARMS[arm],
                     'message': 'changed' if changed else 'valid', 'accepted': accepted, 'elapsed_ns': ns})
    if len(rows) != ROUNDS * 10:
        raise ValueError(f'Incomplete timing receipt: {len(rows)} batches')
    return rows


def summarize(rows):
    summary = {}
    for arm in ARMS:
        summary[arm] = {}
        for outcome in ('valid', 'changed'):
            series = {row['round']: row['elapsed_ns'] for row in rows
                      if row['arm'] == arm and row['message'] == outcome}
            baseline = {row['round']: row['elapsed_ns'] for row in rows
                        if row['arm'] == 'schnorr_fresh' and row['message'] == outcome}
            summary[arm][outcome] = {
                'median_ns_per_check': statistics.median(series.values()) / BATCH,
                'median_paired_ratio_to_fresh_schnorr': statistics.median(series[r] / baseline[r] for r in series),
            }
    return summary


def main():
    import oqs
    with tempfile.TemporaryDirectory(prefix='sitoshi-native-rounds-') as tmp:
        work = Path(tmp)
        profiles, digests = provision(work, oqs)
        lib = mapped_oqs_library()
        env = os.environ.copy()
        env.update(SITOSHI_OQS_LIBRARY=str(lib), CARGO_TARGET_DIR=str(work / 'target'), CARGO_NET_RETRY='1')
        env['LD_LIBRARY_PATH'] = os.pathsep.join(filter(None, [str(lib.parent), env.get('LD_LIBRARY_PATH')]))
        print('Building native verifier loop', flush=True)
        build(work, env)
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        print(f'Timing native verifier batches on logical CPU {cpu}', flush=True)
        binary = work / 'target/release/sitoshi-native-rounds'
        cmd = [str(binary), str(ROUNDS), str(BATCH), *(p['backend'] for p in profiles.values())]
        measured = subprocess.run(cmd, cwd=work, env=env, stdout=subprocess.PIPE, text=True,
                                  check=True, timeout=120)
        rows = unpack(measured.stdout)
        summary = summarize(rows)
        cpu_info = Path('/proc/cpuinfo').read_text().splitlines()
        receipt = {
            'schema_version': 1, 'proposal': 'sit-bip-0002-committed-key-pq-tapleaf',
            'baseline': 'BIP340 verification used by BIP342 for a 32-byte x-only public key',
            'measurement': 'Rust Instant elapsed wall time per native batch on one logical CPU',
            'host': {'architecture': platform.machine(), 'kernel': platform.release(), 'logical_cpu': cpu,
                     'cpu_model': next((s.partition(':')[2].strip() for s in cpu_info if s.startswith('model name')), None),
                     'rustc': subprocess.check_output(['rustc', '--version'], text=True).strip()},
            'rust_dependencies': (work / 'Cargo.lock').read_text(), 'binary_sha256': sha(binary.read_bytes()),
            'liboqs_file': lib.name, 'liboqs_sha256': sha(lib.read_bytes()), 'pq_profiles': profiles,
            'fixture_digest_hex': digests, 'wrong_message_change': 'toggle low bit of byte zero',
            'rounds': ROUNDS, 'checks_per_batch': BATCH, 'batches': rows, 'summary': summary,
            'scope': 'Hot public fixtures and single-signature backend calls. Schnorr fresh includes x-only parsing. PQ receives serialized keys on every call. SHA2-128s results belong to the named backend. Bitcoin sighash construction, the script interpreter, caches in Bitcoin Core, block validation and worst-case inputs are outside this measurement.'
        }
    RESULT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=RESULT.parent, delete=False) as staged:
        json.dump(receipt, staged, indent=2, allow_nan=False)
        staged.write('\n')
    os.replace(staged.name, RESULT)
    print(json.dumps(summary, indent=2), flush=True)
    print(f'PASS {RESULT} ({len(rows)} validated timing batches)', flush=True)


if __name__ == '__main__':
    main()
