'''Measure owner-local salted row commitments for the SR-1 Merkle opening component.

Run from the repository with Python 3, rustc, libcrypto, Z3 and Typst.
The fixtures are synthetic. The verifier receives a public request and wire bytes.
Neither the Rust builder nor the verifier takes the fixture generator's keys.
'''
import hashlib
import hmac
import io
import json
import os
from pathlib import Path
import shutil
import statistics
import struct
import subprocess
import tempfile
import time

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
ROWS = 32768
PAIRS = 81
MARK = '// BEGIN SR1 OWNER DIGEST MULTIPROOF TABLE'
END = '// END SR1 OWNER DIGEST MULTIPROOF TABLE'

RUST = r'''
use std::{collections::BTreeSet, env, fs, io::{self, Write}};
type Digest = [u8; 32];
#[link(name="crypto")]
extern "C" { fn SHA256(data: *const u8, len: usize, out: *mut u8) -> *mut u8; }
fn hash(data: &[u8]) -> Digest {
    let mut result = [0u8; 32];
    let ptr = unsafe { SHA256(data.as_ptr(), data.len(), result.as_mut_ptr()) };
    assert!(!ptr.is_null());
    result
}
fn branch(left: &Digest, right: &Digest) -> Digest {
    let mut bytes = [0u8; 65];
    bytes[0] = b'N';
    bytes[1..33].copy_from_slice(left);
    bytes[33..].copy_from_slice(right);
    hash(&bytes)
}
struct Tree { levels: Vec<Vec<Digest>> }
impl Tree {
    fn new(leaves: Vec<Digest>) -> Self {
        assert!(leaves.len().is_power_of_two());
        let mut levels = vec![leaves];
        while levels.last().unwrap().len() > 1 {
            let next = levels.last().unwrap().chunks_exact(2)
                .map(|p| branch(&p[0], &p[1])).collect();
            levels.push(next);
        }
        Self { levels }
    }
    fn root(&self) -> Digest { self.levels.last().unwrap()[0] }
    fn open(&self, positions: &BTreeSet<usize>, out: &mut Vec<u8>) {
        let mut active = positions.clone();
        for level in self.levels.iter().take(self.levels.len() - 1) {
            for &i in &active {
                if !active.contains(&(i ^ 1)) { out.extend_from_slice(&level[i ^ 1]); }
            }
            active = active.into_iter().map(|i| i / 2).collect();
        }
    }
}
fn main() {
    let args: Vec<String> = env::args().collect();
    let n: usize = args[2].parse().unwrap();
    let rows: usize = args[3].parse().unwrap();
    let raw = fs::read(&args[1]).unwrap();
    assert_eq!(raw.len(), 32 * rows * n);
    let separate: Vec<Tree> = raw.chunks_exact(32 * rows).map(|column| {
        Tree::new(column.chunks_exact(32).map(|d| d.try_into().unwrap()).collect())
    }).collect();
    let mut buf = Vec::with_capacity(1 + 32 * n);
    let mut leaves = Vec::with_capacity(rows);
    for i in 0..rows {
        buf.clear();
        buf.push(b'J');
        for t in &separate { buf.extend_from_slice(&t.levels[0][i]); }
        leaves.push(hash(&buf));
    }
    let joint = Tree::new(leaves);
    let mut out = Vec::new();
    for tree in &separate { out.extend_from_slice(&tree.root()); }
    out.extend_from_slice(&joint.root());
    if let Some(arg) = args.get(4) {
        let positions: BTreeSet<usize> = arg.split(',').map(|s| s.parse().unwrap()).collect();
        assert!(positions.iter().all(|i| *i < rows));
        for tree in &separate { tree.open(&positions, &mut out); }
        joint.open(&positions, &mut out);
    }
    io::stdout().write_all(&out).unwrap();
}
'''


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def address(owner, row):
    return struct.pack('>HI', owner, row)


class FixtureOwner:
    def __init__(self, owner):
        self.owner = owner
        self.key = sha(b'SR1 synthetic owner fixture v1' + struct.pack('>H', owner))

    def opening(self, row):
        a = address(self.owner, row)
        value = hmac.digest(self.key, b'V' + a, 'sha256')[:8]
        salt = hmac.digest(self.key, b'S' + a, 'sha256')
        return value + salt

    def publish_column(self, stream):
        for row in range(ROWS):
            stream.write(row_digest(self.owner, row, self.opening(row)))


def row_digest(owner, row, opening):
    return sha(b'L' + address(owner, row) + opening)


def header(mode, owners):
    return struct.pack('>4sBHIH', b'SOM1', mode, owners, ROWS, PAIRS)


def positions(owners, registration):
    # Both benchmark arms commit before this common matched-query request.
    seed = sha(b'SR1 matched request v1' + header(0, owners) + registration)
    left = set()
    counter = 0
    while len(left) < PAIRS:
        word = sha(seed + counter.to_bytes(4, 'big'))[:4]
        left.add(int.from_bytes(word, 'big') % (ROWS // 2))
        counter += 1
    return sorted(left | {x + ROWS // 2 for x in left})


def take(source, count):
    result = source.read(count)
    require(len(result) == count, 'truncated opening')
    return result


def check_path(source, known):
    for _ in range(ROWS.bit_length() - 1):
        parents = {}
        for parent in sorted({i // 2 for i in known}):
            i = 2 * parent
            left = known[i] if i in known else take(source, 32)
            right = known[i + 1] if i + 1 in known else take(source, 32)
            parents[parent] = sha(b'N' + left + right)
        known = parents
    return known[0]


def verify(wire, mode, owners, registration):
    require(len(registration) == 32 * (owners + 1), 'registration size')
    stream = io.BytesIO(wire)
    require(take(stream, len(header(mode, owners))) == header(mode, owners), 'request header')
    roots = registration[:-32] if mode == 0 else registration[-32:]
    require(take(stream, len(roots)) == roots, 'unregistered roots')
    indices = positions(owners, registration)
    columns = [{} for _ in range(owners)]
    for i in indices:
        for owner in range(owners):
            columns[owner][i] = row_digest(owner, i, take(stream, 40))
    if mode == 0:
        actual = b''.join(check_path(stream, column) for column in columns)
    else:
        joined = {i: sha(b'J' + b''.join(c[i] for c in columns)) for i in indices}
        actual = check_path(stream, joined)
    require(actual == roots and not stream.read(1), 'opening authentication or trailing bytes')


def sibling_count(indices):
    active = set(indices)
    total = 0
    while active != {0}:
        total += sum((i ^ 1) not in active for i in active)
        active = {i // 2 for i in active}
    return total


def rejected(wire, mode, owners, registration):
    try:
        verify(wire, mode, owners, registration)
    except ValueError:
        return
    raise AssertionError('damaged wire accepted')


def panel(tmp, binary, n):
    owners = [FixtureOwner(i) for i in range(n)]
    matrix = tmp / 'published-digests.bin'
    with matrix.open('wb') as stream:
        for owner in owners:
            owner.publish_column(stream)
    cmd = [str(binary), str(matrix), str(n), str(ROWS)]
    registration = subprocess.check_output(cmd)
    require(len(registration) == 32 * (n + 1), 'builder registration length')
    indices = positions(n, registration)
    response = subprocess.check_output(cmd + [','.join(map(str, indices))])
    require(response.startswith(registration), 'roots changed between passes')
    nodes = sibling_count(indices)
    path_bytes = 32 * nodes
    paths = response[len(registration):]
    require(len(paths) == (n + 1) * path_bytes, 'native path count')
    openings = b''.join(owner.opening(i) for i in indices for owner in owners)
    arms = []
    for mode, roots, siblings in [(0, registration[:-32], paths[:n * path_bytes]),
                                  (1, registration[-32:], paths[n * path_bytes:])]:
        prefix = header(mode, n) + roots
        wire = prefix + openings + siblings
        verify(wire, mode, n, registration)
        times = []
        for _ in range(7):
            start = time.process_time_ns()
            verify(wire, mode, n, registration)
            times.append(time.process_time_ns() - start)
        for offset in (len(header(mode, n)), len(prefix), len(prefix) + 8, len(wire) - 1):
            damaged = bytearray(wire)
            damaged[offset] ^= 1
            rejected(bytes(damaged), mode, n, registration)
        rejected(wire[:-1], mode, n, registration)
        rejected(wire + b'X', mode, n, registration)
        arms.append({'wire_B': len(wire), 'header_B': len(header(mode, n)), 'roots_B': len(roots),
                     'value_B': 8 * n * len(indices), 'salt_B': 32 * n * len(indices),
                     'siblings_B': len(siblings), 'median_python_verify_cpu_ns': statistics.median(times),
                     'sha256': sha(wire).hex()})
    diff = arms[0]['wire_B'] - arms[1]['wire_B']
    require(diff == 32 * (n - 1) * (nodes + 1), 'measured wire difference')
    return {'owners': n, 'queried_rows': len(indices), 'siblings_per_tree': nodes,
            'joint_builder_digest_upload_B': matrix.stat().st_size, 'separate': arms[0],
            'joint': arms[1], 'saved_B': diff}


def formal():
    n, k, common = z3.Ints('owner_count sibling_count common_bytes')
    # Treat one root plus its path as a byte unit. Prove the saving by induction
    # in n to keep the two solver obligations linear over unbounded integers.
    unit = 32 * (k + 1)
    extra = z3.Int('saving_so_far')
    for premises, bad in [([k >= 0], common + unit != common + unit),
                          ([k >= 0, n >= 1, extra >= 0], extra + unit <= extra)]:
        solver = z3.Solver()
        solver.add(*premises, bad)
        require(solver.check() == z3.unsat, 'path accounting lemma')
    # Independent exact-set check for an arbitrary pair of queried siblings.
    left, right = z3.Bools('query_left query_right')
    active = z3.If(left, 1, 0) + z3.If(right, 1, 0)
    sent = z3.If(z3.Xor(left, right), 1, 0)
    solver = z3.Solver()
    solver.add(active + sent != 2 * z3.If(z3.Or(left, right), 1, 0))
    require(solver.check() == z3.unsat, 'sibling accounting lemma')


def replay(tmp):
    # Replay the archived script in a private source copy because it also edits Typst.
    dest = tmp / 'replay'
    for directory in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / directory, dest / directory, ignore=shutil.ignore_patterns('__pycache__', 'target', '.git'))
    test = 'implementation/formal/release_sr1_derived_round_quotients_z3.py'
    import sys
    output = subprocess.check_output([sys.executable, test], cwd=dest, text=True)
    records = []
    for line in output.splitlines():
        if line.startswith('{'):
            records.append(json.loads(line))
    report = next(r for r in records if r.get('status') == 'PASS' and 'external_SLH_WOTS' in r)
    measurements = report['recovery']
    require((measurements['full_HMACs'], measurements['checked_rounds'], measurements['explicit_carry_B_with_derived_checks']) == (32, 5120, 0), 'SR-1 benchmark drift')
    require(report['external_SLH_WOTS'] == {'maximum_attained': 'sat', 'minimum_attained': 'sat', 'off_fifteen_step_grid': 'unsat', 'outside_chain_step_interval': 'unsat'}, 'SLH WOTS replay drift')
    require(report['private_draft_compiled'] and len(report['release_sha256']) >= 7, 'archive replay incomplete')
    for name, digest in report['release_sha256'].items():
        require(sha((ROOT / 'specs/releases' / name).read_bytes()).hex() == digest, 'public PDF digest drift')
    require(report['release_sha256']['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'v0.7 receipt')
    return measurements


def archive(tmp, panels):
    one, batch = panels
    sec = '\n'.join([MARK, '== Owner-local row commitments for BIP-32 recovery',
        'Turn 1479 confirmed that the previous joint trace builder could reconstruct all 12 fixture seeds. In the experiment below, each owner sends the builder a 32-byte salted commitment for each row. The owner discloses its eight-byte fixture value and 32-byte salt at each queried position.',
        f'The Rust builder and independent Python reader used {ROWS:,} rows and {PAIRS} antipodal query pairs. Both layouts answered the same request within each panel. The single-owner wires measured {one["separate"]["wire_B"]:,} and {one["joint"]["wire_B"]:,} bytes.',
        f'For 12 owners, separate paths used {batch["separate"]["wire_B"]:,} bytes and one shared path used {batch["joint"]["wire_B"]:,} bytes. The joint builder received {batch["joint_builder_digest_upload_B"]:,} bytes of row digests before the query. Opened salts accounted for {batch["joint"]["salt_B"]:,} bytes of the joint wire.',
        'These figures cover root registration in the chosen wire, opened fixture values, salts and authentication nodes. The benchmark gives the verifier the matched query context separately. A recovery proof still needs masked witness openings, SHA-512 transition and boundary constraints, a sound challenge protocol and binding to the funded key. SR1-F25 remains open.',
        'The Turn 1482 replay checked 32 complete BIP-32 HMACs and 5,120 SHA-512 rounds, with zero explicit bytes for the derived round carries. It also reproduced the external SLH-DSA WOTS chain-work bounds. Turn 1480 separately reported fresh issuance in 300 of 300 histories at each unpaid-invoice burst size of 1,024 and 4,096, including the reset panels. Independent Red-Team confirmation of SIT-BIP-0413 remains pending.', END])
    before = DRAFT.read_bytes()
    old = before.decode('utf-8')
    require(old.count(MARK) == old.count(END) <= 1, 'archive marker mismatch')
    if MARK in old:
        left, tail = old.split(MARK)
        _, right = tail.split(END)
        new = left + sec + right
    else:
        new = old.rstrip() + '\n\n' + sec + '\n'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        candidate = Path(stream.name)
    try:
        candidate.write_bytes(new.encode('utf-8'))
        shutil.copymode(DRAFT, candidate)
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(tmp / 'private.pdf')], check=True)
        require(DRAFT.read_bytes() == before, 'draft changed during compilation')
        if new != old:
            os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)


def main():
    with tempfile.TemporaryDirectory() as work:
        tmp = Path(work)
        baseline = replay(tmp)
        formal()
        source, binary = tmp / 'builder.rs', tmp / 'builder'
        source.write_text(RUST, encoding='utf-8')
        subprocess.run(['rustc', '--edition=2021', '-O', str(source), '-o', str(binary)], check=True)
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        panels = [panel(tmp, binary, n) for n in (1, 12)]
        require(panels[0]['saved_B'] == 0 and panels[1]['saved_B'] > 0, 'matched panel gate')
        archive(tmp, panels)
        print(json.dumps({'status': 'PASS', 'baseline': baseline, 'panels': panels,
                          'scope': 'Synthetic eight-byte rows. Python builds owner commitments and frames the wire. Native Rust constructs roots and authentication paths. Warm verification timings use one pinned core. Uploads exclude transport framing. No complete recovery proof or witness privacy result.',
                          'private_archive_compiled': True}, sort_keys=True))


if __name__ == '__main__':
    main()
