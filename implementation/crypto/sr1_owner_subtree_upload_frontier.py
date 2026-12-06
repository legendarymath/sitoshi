"""Measure the upload/opening trade for the SR-1 owner-held Merkle component.

Each physical leaf holds a synthetic row pair at i and i+N, plus a salt.
Owners send one digest per aligned subtree. The builder commits to the ordered
vector of owner digests at each subtree index, then builds a common upper tree.
Only public fixtures are used. Fixed common query positions permit a matched
comparison. A recovery prover would need transcript-derived queries, private
trace generation, fresh retry state, AIR, and the remaining FRI protocol.
"""
import hashlib
import json
import mmap
import os
import statistics
import struct
import subprocess
import tempfile
import time
from concurrent.futures import ThreadPoolExecutor
from contextlib import ExitStack
from pathlib import Path

LOG_PAIRS = 20
PAIRS = 1 << LOG_PAIRS
OWNERS = 12
QUERIES = 81
DEPTHS = (0, 4, 8, 12, 20)
UPLOAD_CAP = 4 << 20
HEADER = struct.Struct('<4sBBBH')
U32 = struct.Struct('<I')

# Rust implements the owner tree and its wire writer. OpenSSL supplies SHA-256.
OWNER_RS = r'''
use std::collections::BTreeSet;
use std::convert::TryInto;
use std::env;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::Path;

#[link(name="crypto")]
extern "C" {
    fn SHA256(data: *const u8, len: usize, out: *mut u8) -> *mut u8;
}
type Digest = [u8; 32];
const LOG_N: usize = 20;
const N: usize = 1 << LOG_N;
fn hash(data: &[u8]) -> Digest {
    let mut out = [0; 32];
    let result = unsafe { SHA256(data.as_ptr(), data.len(), out.as_mut_ptr()) };
    assert!(!result.is_null());
    out
}
fn payload(owner: u8, i: usize) -> Digest {
    // Public reproducible fixture: two opaque 8-byte rows and a 16-byte salt.
    let mut seed = [0u8; 6];
    seed[0] = 0xf0;
    seed[1] = owner;
    seed[2..].copy_from_slice(&(i as u32).to_le_bytes());
    hash(&seed)
}
fn leaf(owner: u8, i: usize, data: &Digest) -> Digest {
    let mut block = [0u8; 38];
    block[1] = owner;
    block[2..6].copy_from_slice(&(i as u32).to_le_bytes());
    block[6..].copy_from_slice(data);
    hash(&block)
}
fn parent(left: &Digest, right: &Digest) -> Digest {
    let mut block = [1u8; 65];
    block[1..33].copy_from_slice(left);
    block[33..].copy_from_slice(right);
    hash(&block)
}
fn main() -> std::io::Result<()> {
    let args: Vec<String> = env::args().collect();
    let owner: u8 = args[1].parse().unwrap();
    let directory = Path::new(&args[2]);
    let query_wire = fs::read(&args[3])?;
    assert_eq!(query_wire.len(), 81 * 4);
    let queries: BTreeSet<usize> = query_wire.chunks_exact(4)
        .map(|b| u32::from_le_bytes(b.try_into().unwrap()) as usize).collect();
    assert_eq!(queries.len(), 81);
    assert!(queries.iter().all(|&q| q < N));
    let mut tree = vec![[0; 32]; 2 * N];
    for i in 0..N { tree[N+i] = leaf(owner, i, &payload(owner, i)); }
    for i in (1..N).rev() { tree[i] = parent(&tree[2*i], &tree[2*i+1]); }
    for depth in [0usize, 4, 8, 12, 20] {
        let width = N >> depth;
        let mut upload = BufWriter::new(File::create(directory.join(format!("roots-{}", depth)))?);
        for digest in &tree[width..2*width] { upload.write_all(digest)?; }
        upload.flush()?;
        let mut opening = BufWriter::new(File::create(directory.join(format!("open-{}", depth)))?);
        for &i in &queries { opening.write_all(&payload(owner, i))?; }
        let mut active = queries.clone();
        for level in 0..depth {
            let base = N >> level;
            for &i in &active {
                let sibling = i ^ 1;
                if !active.contains(&sibling) { opening.write_all(&tree[base+sibling])?; }
            }
            active = active.iter().map(|i| i >> 1).collect();
        }
        opening.flush()?;
    }
    Ok(())
}
'''


def sha(data):
    return hashlib.sha256(data).digest()


def query_positions():
    chosen = set()
    counter = 0
    while len(chosen) < QUERIES:
        digest = sha(b'SR1-subtree-matched-panel-v1' + U32.pack(counter))
        chosen.add(int.from_bytes(digest[:4], 'little') % PAIRS)
        counter += 1
    return sorted(chosen)


def tile_hash(depth, index, roots):
    return sha(bytes((2, depth)) + U32.pack(index) + b''.join(roots))


def build_upper(upload_paths, depth, positions):
    width = PAIRS >> depth
    with ExitStack() as opened:
        maps = []
        for path in upload_paths:
            if path.stat().st_size != width * 32:
                raise ValueError('owner upload length')
            handle = opened.enter_context(path.open('rb'))
            maps.append(opened.enter_context(mmap.mmap(handle.fileno(), 0, access=mmap.ACCESS_READ)))
        layer = []
        for i in range(width):
            offset = i * 32
            layer.append(tile_hash(depth, i, (m[offset:offset+32] for m in maps)))
    active = {i >> depth for i in positions}
    opening = bytearray()
    while len(layer) > 1:
        for i in sorted(active):
            if i ^ 1 not in active:
                opening.extend(layer[i ^ 1])
        layer = [sha(b'\x03' + layer[i] + layer[i+1]) for i in range(0, len(layer), 2)]
        active = {i >> 1 for i in active}
    return layer[0], bytes(opening)


class Reader:
    def __init__(self, wire):
        self.wire = wire
        self.offset = 0

    def take(self, size):
        end = self.offset + size
        if end > len(self.wire):
            raise ValueError('short opening')
        value = self.wire[self.offset:end]
        self.offset = end
        return value


def ascend(nodes, depth, tag, reader):
    for _ in range(depth):
        parents = {}
        for p in sorted({i // 2 for i in nodes}):
            left = nodes.get(2*p)
            right = nodes.get(2*p+1)
            if left is None:
                left = reader.take(32)
            if right is None:
                right = reader.take(32)
            parents[p] = sha(tag + left + right)
        nodes = parents
    return nodes


def verify(wire, expected_root, expected_depth, positions):
    reader = Reader(wire)
    magic, log_pairs, depth, count, q = HEADER.unpack(reader.take(HEADER.size))
    if (magic, log_pairs, depth, count, q) != (b'SRT1', LOG_PAIRS, expected_depth, OWNERS, QUERIES):
        raise ValueError('wrong profile')
    if reader.take(32) != expected_root:
        raise ValueError('wrong commitment')
    tiles = {}
    for owner in range(count):
        leaves = {}
        for i in positions:
            payload = reader.take(32)
            leaves[i] = sha(struct.pack('<BBI', 0, owner, i) + payload)
        for i, digest in ascend(leaves, depth, b'\x01', reader).items():
            tiles.setdefault(i, bytearray()).extend(digest)
    # Decode the builder's commitment directly from its byte specification.
    upper = {i: sha(struct.pack('<BBI', 2, depth, i) + roots) for i, roots in tiles.items()}
    roots = ascend(upper, log_pairs-depth, b'\x03', reader)
    if reader.offset != len(wire) or roots != {0: expected_root}:
        raise ValueError('authentication or framing')


def rejected(wire, root, depth, positions):
    try:
        verify(wire, root, depth, positions)
    except ValueError:
        return
    raise RuntimeError('invalid control accepted')


def measure(dirs, depth, positions):
    uploads = [d / f'roots-{depth}' for d in dirs]
    root, upper = build_upper(uploads, depth, positions)
    lower = [(d / f'open-{depth}').read_bytes() for d in dirs]
    header = HEADER.pack(b'SRT1', LOG_PAIRS, depth, OWNERS, QUERIES) + root
    wire = header + b''.join(lower) + upper
    verify(wire, root, depth, positions)
    swapped = header + lower[1] + lower[0] + b''.join(lower[2:]) + upper
    rejected(swapped, root, depth, positions)
    rejected(wire[:-1], root, depth, positions)
    rejected(wire + b'\x00', root, depth, positions)
    for offset in (len(header), len(wire)-1):
        changed = bytearray(wire)
        changed[offset] ^= 1
        rejected(bytes(changed), root, depth, positions)
    rejected(wire, bytes(b ^ 1 for b in root), depth, positions)
    samples = []
    for _ in range(9):
        start = time.process_time_ns()
        verify(wire, root, depth, positions)
        samples.append(time.process_time_ns()-start)
    payload_bytes = OWNERS * QUERIES * 32
    lower_path_bytes = sum(map(len, lower)) - payload_bytes
    if len(wire) != len(header) + payload_bytes + lower_path_bytes + len(upper):
        raise RuntimeError('wire ledger')
    sizes = [p.stat().st_size for p in uploads]
    return dict(local_depth=depth, root_upload_total_B=sum(sizes), root_upload_per_owner_B=max(sizes),
                opening_B=len(wire), header_and_commitment_B=len(header), opened_rows_and_salts_B=payload_bytes,
                owner_path_B=lower_path_bytes, common_path_B=len(upper), sha256=sha(wire).hex(),
                verifier_cpu_ns=samples, median_verify_ms=statistics.median(samples)/1e6)


def main():
    positions = query_positions()
    with tempfile.TemporaryDirectory(prefix='sr1-owner-tree-') as tmp:
        folder = Path(tmp)
        source = folder / 'owner.rs'
        binary = folder / 'owner'
        query_file = folder / 'queries'
        source.write_text(OWNER_RS, encoding='utf-8')
        subprocess.run(['rustc', '--edition=2021', '-O', str(source), '-o', str(binary)], check=True)
        query_file.write_bytes(b''.join(map(U32.pack, positions)))
        dirs = [folder / str(i) for i in range(OWNERS)]
        for directory in dirs:
            directory.mkdir()

        def produce(owner):
            subprocess.run([str(binary), str(owner), str(dirs[owner]), str(query_file)], check=True)

        affinity = os.sched_getaffinity(0)
        with ThreadPoolExecutor(max_workers=min(4, len(affinity))) as workers:
            list(workers.map(produce, range(OWNERS)))
        try:
            os.sched_setaffinity(0, {min(affinity)})
            rows = [measure(dirs, depth, positions) for depth in DEPTHS]
        finally:
            os.sched_setaffinity(0, affinity)
        if rows[0]['owner_path_B'] or rows[-1]['common_path_B']:
            raise RuntimeError('endpoint path accounting')
        if any(a['root_upload_total_B'] <= b['root_upload_total_B'] for a, b in zip(rows, rows[1:])):
            raise RuntimeError('upload ordering')
        eligible = [r for r in rows if r['root_upload_per_owner_B'] <= UPLOAD_CAP]
        best = min(eligible, key=lambda r: (r['opening_B'], r['root_upload_total_B']))
        print(json.dumps(dict(status='PASS', domain_rows=2*PAIRS, query_pairs=QUERIES, owners=OWNERS,
                              verifier_core=min(affinity), upload_cap_per_owner_B=UPLOAD_CAP, panels=rows,
                              selected_local_depth=best['local_depth'], selected_opening_B=best['opening_B'],
                              selected_extra_opening_vs_depth_zero_B=best['opening_B']-rows[0]['opening_B'],
                              selected_upload_saved_vs_depth_zero_B=rows[0]['root_upload_total_B']-best['root_upload_total_B'],
                              scope='Root uploads count raw digests. Opening includes header, root, pair payloads, salts and all sibling hashes. CPU covers the warm Python byte reader. Transport overhead, AIR, privacy, retry safety and complete recovery size are unmeasured.')))


if __name__ == '__main__':
    main()
