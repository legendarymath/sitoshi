"""Compare ordinary ML-DSA authorizations with coordinated Merkle batch signing.

Run from the repository root. Python creates and signs fixtures. A separately
compiled Rust reader receives only the public statement and the wire packet.
Both formats disclose the public key once per participating signer group. The
statement supplies that group's expected SHA-256 key pin and ordered payment
digests. The manifest packet supplies its tree size, positions when needed,
and every missing subtree hash. Tree sizes in this experiment are powers of two.
"""
import bisect
import hashlib
import json
import os
import platform
import shutil
import struct
import subprocess
import tempfile
from pathlib import Path
from statistics import median

import oqs

ALG = 'ML-DSA-44'
SINGLE = b'Sitoshi/bench/individual/v1\x00'
BATCH = b'Sitoshi/bench/manifest/v1\x00'
REPEATS = 7
DEST = Path('benchmarks/mldsa_payment_manifest_frontier.json')

RUST = r'''
use std::{env, fs, process, time::Instant};
use std::ffi::{c_char, c_void};
use std::hint::black_box;

#[link(name="oqs")]
extern "C" {
    fn OQS_SIG_new(name: *const c_char) -> *mut c_void;
    fn OQS_SIG_free(s: *mut c_void);
    fn OQS_SIG_verify(s: *const c_void, m: *const u8, ml: usize,
                      sig: *const u8, sl: usize, pk: *const u8) -> i32;
}
#[link(name="crypto")]
extern "C" { fn SHA256(data: *const u8, len: usize, out: *mut u8) -> *mut u8; }

type Hash = [u8; 32];
type Check<T> = Result<T, ()>;
struct Reader<'a>(&'a [u8]);
impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Check<&'a [u8]> {
        if n > self.0.len() { return Err(()); }
        let (out, rest) = self.0.split_at(n);
        self.0 = rest;
        Ok(out)
    }
    fn count(&mut self) -> Check<usize> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().map_err(|_| ())?) as usize)
    }
}
fn hash(b: &[u8]) -> Hash {
    let mut out = [0; 32];
    assert!(!unsafe { SHA256(b.as_ptr(), b.len(), out.as_mut_ptr()) }.is_null());
    out
}
fn subtree(lo: usize, width: usize, entries: &[(usize, &[u8])], wire: &mut Reader) -> Check<Hash> {
    if entries.is_empty() { return wire.take(32)?.try_into().map_err(|_| ()); }
    if width == 1 {
        if entries.len() != 1 || entries[0].0 != lo { return Err(()); }
        let mut leaf = [0u8; 33];
        leaf[1..].copy_from_slice(entries[0].1);
        return Ok(hash(&leaf));
    }
    let half = width / 2;
    let split = entries.partition_point(|e| e.0 < lo + half);
    let left = subtree(lo, half, &entries[..split], wire)?;
    let right = subtree(lo + half, half, &entries[split..], wire)?;
    let mut node = [1u8; 65];
    node[1..33].copy_from_slice(&left);
    node[33..].copy_from_slice(&right);
    Ok(hash(&node))
}
fn signature(alg: *const c_void, msg: &[u8], pk: &[u8], wire: &mut Reader) -> Check<()> {
    let sig = wire.take(2420)?;
    let result = unsafe { OQS_SIG_verify(alg, msg.as_ptr(), msg.len(), sig.as_ptr(), sig.len(), pk.as_ptr()) };
    if result == 0 { Ok(()) } else { Err(()) }
}
fn verify(alg: *const c_void, statement: &[u8], packet: &[u8]) -> Check<()> {
    let mut public = Reader(statement);
    let mut wire = Reader(packet);
    let mode = wire.take(1)?[0];
    let groups = public.count()?;
    if mode > 1 || groups == 0 || groups > 1024 { return Err(()); }
    let mut total = 0;
    for _ in 0..groups {
        let pin = public.take(32)?;
        let count = public.count()?;
        total += count;
        if count == 0 || total > 1024 { return Err(()); }
        let pk = wire.take(1312)?;
        if hash(pk).as_slice() != pin { return Err(()); }
        if mode == 0 {
            for _ in 0..count {
                let msg = [b"Sitoshi/bench/individual/v1\0".as_slice(), public.take(32)?].concat();
                signature(alg, &msg, pk, &mut wire)?;
            }
        } else {
            let width = wire.count()?;
            if !width.is_power_of_two() || width < count || width > 1024 { return Err(()); }
            let mut entries = Vec::with_capacity(count);
            let mut previous = None;
            for i in 0..count {
                let pos = if width == count { i } else { wire.count()? };
                if pos >= width || previous.is_some_and(|p| p >= pos) { return Err(()); }
                entries.push((pos, public.take(32)?));
                previous = Some(pos);
            }
            let root = subtree(0, width, &entries, &mut wire)?;
            let size = (width as u16).to_le_bytes();
            let msg = [b"Sitoshi/bench/manifest/v1\0".as_slice(), &size, &root].concat();
            signature(alg, &msg, pk, &mut wire)?;
        }
    }
    if public.0.is_empty() && wire.0.is_empty() { Ok(()) } else { Err(()) }
}
fn main() {
    let args: Vec<_> = env::args().collect();
    let statement = fs::read(&args[1]).unwrap();
    let packet = fs::read(&args[2]).unwrap();
    let repeats: usize = args[3].parse().unwrap();
    let alg = unsafe { OQS_SIG_new(b"ML-DSA-44\0".as_ptr().cast()) };
    assert!(!alg.is_null());
    if verify(alg, &statement, &packet).is_err() {
        unsafe { OQS_SIG_free(alg) };
        process::exit(2);
    }
    for _ in 0..repeats {
        let start = Instant::now();
        verify(alg, black_box(&statement), black_box(&packet)).unwrap();
        println!("{}", start.elapsed().as_nanos());
    }
    unsafe { OQS_SIG_free(alg) };
}
'''


def u16(i):
    return struct.pack('<H', i)


def digest(data):
    return hashlib.sha256(data).digest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def tree(messages):
    levels = [[digest(b'\x00' + m) for m in messages]]
    while len(levels[-1]) > 1:
        children = levels[-1]
        levels.append([digest(b'\x01' + a + b) for a, b in zip(children[::2], children[1::2])])
    return levels


def frontier(levels, chosen):
    siblings = []

    def visit(level, index, begin, end):
        if begin == end:
            siblings.append(levels[level][index])
        elif level:
            middle = (2 * index + 1) << (level - 1)
            cut = bisect.bisect_left(chosen, middle, begin, end)
            visit(level - 1, 2 * index, begin, cut)
            visit(level - 1, 2 * index + 1, cut, end)

    visit(len(levels) - 1, 0, 0, len(chosen))
    return b''.join(siblings)


def sign_group(messages):
    levels = tree(messages)
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        ordinary = [signer.sign(SINGLE + m) for m in messages]
        batch = signer.sign(BATCH + u16(len(messages)) + levels[-1][0])
    require(len(pk) == 1312 and len(batch) == 2420 and all(len(s) == 2420 for s in ordinary), 'algorithm framing mismatch')
    return pk, messages, levels, ordinary, batch


def encode(groups, selected):
    records = []
    ordinary = bytearray(b'\x00')
    manifest = bytearray(b'\x01')
    sibling_bytes = 0
    position_bytes = 0
    offset = 0
    for pk, messages, levels, signatures, batch in groups:
        width = len(messages)
        positions = [i for i in range(width) if offset + i in selected]
        offset += width
        if not positions:
            continue
        records.append(digest(pk) + u16(len(positions)) + b''.join(messages[i] for i in positions))
        ordinary.extend(pk + b''.join(signatures[i] for i in positions))
        manifest.extend(pk + u16(width))
        if len(positions) != width:
            encoded = b''.join(u16(i) for i in positions)
            manifest.extend(encoded)
            position_bytes += len(encoded)
        branches = frontier(levels, positions)
        sibling_bytes += len(branches)
        manifest.extend(branches + batch)
    return u16(len(records)) + b''.join(records), [ordinary, manifest], len(records), sibling_bytes, position_bytes


def build(tmp):
    source = tmp / 'reader.rs'
    source.write_text(RUST)
    binary = tmp / 'reader'
    dirs = [Path('/usr/local/lib'), Path('/usr/local/lib64'), Path('/opt/liboqs/lib'), Path('/workspace/sitoshi/liboqs/build/lib')]
    dirs.extend(Path(p) for p in os.environ.get('LD_LIBRARY_PATH', '').split(':') if p)
    for var in ('OQS_INSTALL_PATH', 'LIBOQS_INSTALL_PATH'):
        if os.environ.get(var):
            dirs.append(Path(os.environ[var]) / 'lib')
    if shutil.which('pkg-config'):
        found = subprocess.run(['pkg-config', '--variable=libdir', 'liboqs'], capture_output=True, text=True)
        if found.returncode == 0 and found.stdout.strip():
            dirs.insert(0, Path(found.stdout.strip()))
    cmd = ['rustc', '--edition=2021', '-C', 'opt-level=3', str(source), '-o', str(binary)]
    for directory in dict.fromkeys(dirs):
        if (directory / 'liboqs.so').is_file():
            cmd += ['-L', 'native=' + str(directory), '-C', 'link-arg=-Wl,-rpath,' + str(directory)]
    subprocess.run(cmd, check=True)
    return binary


def run_reader(binary, public, wire, repeats, valid):
    result = subprocess.run([str(binary), str(public), str(wire), str(repeats)], capture_output=True, text=True)
    require(result.returncode == (0 if valid else 2), f'reader exit {result.returncode}, expected valid={valid}: {result.stderr}')
    values = [int(x) for x in result.stdout.split()]
    require(len(values) == (repeats if valid else 0) and all(x > 0 for x in values), 'unexpected timer output')
    return values


def negative_controls(binary, public, wire, statement, packets):
    checks = 0
    for packet in packets:
        # First pin starts after the group count. First digest follows the pin and count.
        for pos in (2, 36):
            edited = bytearray(statement)
            edited[pos] ^= 1
            public.write_bytes(edited)
            wire.write_bytes(packet)
            run_reader(binary, public, wire, 0, False)
            checks += 1
        public.write_bytes(statement)
        damaged = bytearray(packet)
        damaged[-1] ^= 1
        for bad in (packet[:-1], packet + b'\x00', damaged):
            wire.write_bytes(bad)
            run_reader(binary, public, wire, 0, False)
            checks += 1
    # This fixture has one 16-leaf group and four explicitly positioned leaves.
    first_pos = 1 + 1312 + 2
    first_sibling = first_pos + 4 * 2
    for offset, change in ((first_pos + 2, u16(0)), (first_pos, u16(16)), (first_sibling, None)):
        bad = bytearray(packets[1])
        if change is None:
            bad[offset] ^= 1
        else:
            bad[offset:offset + 2] = change
        wire.write_bytes(bad)
        run_reader(binary, public, wire, 0, False)
        checks += 1
    return checks


def main():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows = []
    controls = 0
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        binary = build(tmp)
        public, wire = tmp / 'statement', tmp / 'packet'
        for n in (16, 64, 256, 1024):
            messages = [digest(b'Sitoshi/payment-digest-fixture/v1' + u16(n) + u16(i)) for i in range(n)]
            for keys in (1, 4, n):
                width = n // keys
                groups = [sign_group(messages[j:j + width]) for j in range(0, n, width)]
                require(len({g[0] for g in groups}) == keys, 'duplicate signer key')
                for layout, selected in [('all', range(n)), ('contiguous_quarter', range(n // 4)), ('spaced_quarter', range(0, n, 4))]:
                    statement, packets, active, sib, pos = encode(groups, set(selected))
                    public.write_bytes(statement)
                    require(len(packets[0]) == 1 + 1312 * active + 2420 * len(selected), 'individual packet accounting')
                    require(len(packets[1]) == 1 + (1312 + 2 + 2420) * active + sib + pos, 'manifest packet accounting')
                    if layout == 'all' or width == 1:
                        require(sib == pos == 0, 'unexpected frontier for complete trees')
                    measured = {}
                    # Alternate measurement order across panels. Each reader warms up once.
                    order = (0, 1) if len(rows) % 2 == 0 else (1, 0)
                    for mode in order:
                        packet = packets[mode]
                        wire.write_bytes(packet)
                        samples = run_reader(binary, public, wire, REPEATS, True)
                        measured[('individual', 'manifest')[mode]] = {'authorization_B': len(packet), 'signatures_verified': len(selected) if mode == 0 else active, 'verify_wall_ns': samples, 'median_verify_wall_ns': median(samples), 'below_50000_authorization_B': len(packet) < 50000}
                    rows.append({'payments_in_panel': n, 'keys_in_panel': keys, 'layout': layout, 'payments_presented': len(selected), 'keys_presented': active, 'public_statement_B': len(statement), 'manifest_sibling_hashes': sib // 32, 'manifest_position_B': pos, 'authorization_B_saved': len(packets[0]) - len(packets[1]), **measured})
                    if (n, keys, layout) == (16, 1, 'spaced_quarter'):
                        controls += negative_controls(binary, public, wire, statement, packets)
    require(len(rows) == 36 and controls == 13, 'incomplete panel')
    report = {'status': 'PASS', 'algorithm': ALG, 'liboqs_python_reported_native_version': oqs.oqs_version(), 'rustc': subprocess.check_output(['rustc', '--version'], text=True).strip(), 'architecture': platform.machine(), 'cpu_affinity': [cpu], 'negative_controls_rejected': controls, 'rows': rows, 'scope': 'Synthetic distinct 32-byte payment digests, owner-approved in advance for manifest signing. Groups and expected key pins are public inputs supplied to both readers. Authorization bytes include disclosed keys and all manifest-specific positions and hashes. Timings include decoding, key-pin checks, hashing and stock liboqs verification on a pinned Linux core after warmup. File I/O, process startup, Bitcoin transaction bodies, sighash construction and signer coordination are excluded. Independent owners each supply their own signature. This experiment measures a coordinated signing baseline, with no STARK, consensus validation, block-weight or TPS result.'}
    DEST.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DEST.parent, prefix=DEST.name + '.', delete=False) as out:
        staged = Path(out.name)
        try:
            json.dump(report, out, indent=2)
            out.write('\n')
        except BaseException:
            staged.unlink(missing_ok=True)
            raise
    try:
        os.replace(staged, DEST)
    finally:
        staged.unlink(missing_ok=True)
    highlights = [{k: row[k] for k in ('keys_in_panel', 'layout', 'authorization_B_saved', 'manifest_sibling_hashes')} | {'individual_B': row['individual']['authorization_B'], 'manifest_B': row['manifest']['authorization_B'], 'manifest_median_verify_ns': row['manifest']['median_verify_wall_ns']} for row in rows if row['payments_in_panel'] == 1024]
    print(json.dumps({'status': 'PASS', 'dataset': str(DEST), 'rows': len(rows), 'negative_controls_rejected': controls, 'panel_1024': highlights}))


if __name__ == '__main__':
    main()
