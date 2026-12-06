"""Measure two Merkle opening layouts for SR-1 on public synthetic rows.

Run with python3 implementation/consensus/sr1_owner_digest_openings.py.
Each owner process emits its root and its leaf digests, then waits for the
challenge. The coordinator constructs its commitment from the digest streams.
Both readers receive the same external challenge and pinned commitment(s).
No funding key, private trace, FRI proof or recovery authorization is used.
"""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import platform
import statistics
import struct
import subprocess
import sys
import tempfile
import time


NATIVE = r'''
#include <array>
#include <cstdint>
#include <cstring>
#include <vector>
#include <openssl/sha.h>

using Byte = unsigned char;
static void le32(Byte* p, uint32_t v) {
    for (unsigned j = 0; j < 4; ++j) p[j] = Byte(v >> (8*j));
}
static void hash(const Byte* p, size_t len, Byte* out) {
    SHA256_CTX ctx;
    SHA256_Init(&ctx);
    SHA256_Update(&ctx, p, len);
    SHA256_Final(out, &ctx);
}
static void parents(Byte* tree, uint32_t n) {
    std::array<Byte, 65> pair{};
    pair[0] = 1;
    for (uint32_t i = n - 1; i > 0; --i) {
        std::memcpy(pair.data()+1, tree+size_t(i)*64, 64);
        hash(pair.data(), pair.size(), tree+size_t(i)*32);
    }
}
extern "C" void owner_tree(const Byte* rows, uint32_t n, uint32_t owner, Byte* tree) {
    std::array<Byte, 49> leaf{};
    le32(leaf.data()+1, owner);
    for (uint32_t i = 0; i < n; ++i) {
        le32(leaf.data()+5, i);
        std::memcpy(leaf.data()+9, rows+size_t(i)*40, 40);
        hash(leaf.data(), leaf.size(), tree+(size_t(n)+i)*32);
    }
    parents(tree, n);
}
extern "C" void joint_tree(const Byte* digests, uint32_t n, uint32_t owners, Byte* tree) {
    std::vector<Byte> leaf(5+32*owners);
    leaf[0] = 2;
    le32(leaf.data()+1, owners);
    for (uint32_t i = 0; i < n; ++i) {
        for (uint32_t o = 0; o < owners; ++o) {
            std::memcpy(leaf.data()+5+32*o, digests+(size_t(o)*n+i)*32, 32);
        }
        hash(leaf.data(), leaf.size(), tree+(size_t(n)+i)*32);
    }
    parents(tree, n);
}
'''

HEADER = struct.Struct('<4sBBBH')
U32 = struct.Struct('<I')
DIGEST = 32
ROW = 40
MAGIC = b'ODM1'
DATASET = 'benchmarks/sr1_owner_digest_openings.json'


def sha(data):
    return hashlib.sha256(data).digest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def library(path):
    lib = ctypes.CDLL(str(path))
    for fn in (lib.owner_tree, lib.joint_tree):
        fn.argtypes = [ctypes.c_void_p, ctypes.c_uint32, ctypes.c_uint32, ctypes.c_void_p]
        fn.restype = None
    return lib


def buffer_ptr(storage):
    return (ctypes.c_ubyte * len(storage)).from_buffer(storage)


def read_exact(stream, target):
    view = memoryview(target)
    count = 0
    while count < len(view):
        received = stream.readinto(view[count:])
        if not received:
            raise EOFError(f'short owner stream after {count} of {len(view)} bytes')
        count += received
    return count


def siblings(tree, positions, n):
    level = {n + p for p in positions}
    out = bytearray()
    while level != {1}:
        for node in sorted(level):
            other = node ^ 1
            if other not in level:
                out.extend(tree[32*other:32*(other+1)])
        level = {node // 2 for node in level}
    return bytes(out)


def owner_process(lib_path, depth, owner):
    n = 1 << depth
    seed = b'Sitoshi/public-row-fixture/v1' + U32.pack(owner) + U32.pack(depth)
    rows = hashlib.shake_256(seed).digest(n * ROW)
    tree = bytearray(2*n*DIGEST)
    library(lib_path).owner_tree(ctypes.c_char_p(rows), n, owner, buffer_ptr(tree))
    stream = sys.stdout.buffer
    stream.write(tree[32:64])
    stream.write(memoryview(tree)[n*32:])
    stream.flush()
    positions = json.loads(sys.stdin.buffer.readline())
    require(positions and positions == sorted(set(positions)) and 0 <= positions[0] <= positions[-1] < n, 'invalid challenge')
    for pos in positions:
        stream.write(rows[pos*ROW:(pos+1)*ROW])
    stream.write(siblings(tree, positions, n))
    stream.flush()


def challenge(depth, owners, q, roots, joint):
    # Both roots enter this benchmark challenge to keep queries identical.
    seed = sha(b'Sitoshi/paired-opening-challenge/v1' + struct.pack('<BBH', depth, owners, q) + b''.join(roots) + joint)
    positions = set()
    counter = 0
    while len(positions) < q:
        draw = sha(seed + U32.pack(counter))
        positions.add(int.from_bytes(draw[:4], 'little') & ((1 << depth)-1))
        counter += 1
    return sorted(positions)


class Reader:
    def __init__(self, wire):
        self.wire = wire
        self.offset = 0

    def take(self, length):
        end = self.offset + length
        require(end <= len(self.wire), 'truncated proof')
        chunk = self.wire[self.offset:end]
        self.offset = end
        return chunk


def recover_root(reader, opened, depth):
    # The writer enumerates missing siblings. The reader visits each parent
    # and determines independently which of its two children to read.
    current = opened
    for _ in range(depth):
        next_level = {}
        for parent in sorted({p // 2 for p in current}):
            left = current.get(2*parent)
            right = current.get(2*parent+1)
            if left is None:
                left = reader.take(DIGEST)
            if right is None:
                right = reader.take(DIGEST)
            next_level[parent] = sha(b'\x01' + left + right)
        current = next_level
    return current[0]


def verify(wire, mode, depth, owners, positions, pinned):
    r = Reader(wire)
    require(HEADER.unpack(r.take(HEADER.size)) == (MAGIC, mode, depth, owners, len(positions)), 'unexpected profile')
    decoded = [U32.unpack(r.take(4))[0] for _ in positions]
    require(decoded == positions, 'wrong query positions')
    roots = [r.take(DIGEST) for _ in range(owners if mode == 0 else 1)]
    require(roots == pinned, 'wrong commitment')
    columns = []
    for owner in range(owners):
        prefix = b'\x00' + U32.pack(owner)
        columns.append({p: sha(prefix + U32.pack(p) + r.take(ROW)) for p in decoded})
    if mode == 0:
        actual = [recover_root(r, column, depth) for column in columns]
    else:
        prefix = b'\x02' + U32.pack(owners)
        joint = {p: sha(prefix + b''.join(col[p] for col in columns)) for p in decoded}
        actual = [recover_root(r, joint, depth)]
    require(actual == pinned, 'opening failed')
    require(r.offset == len(wire), 'trailing proof data')


def expect_rejection(wire, args):
    try:
        verify(wire, *args)
    except ValueError:
        return
    raise RuntimeError('negative control accepted')


def measure(mode, depth, owners, positions, roots, rows, paths):
    prefix = HEADER.pack(MAGIC, mode, depth, owners, len(positions)) + b''.join(map(U32.pack, positions))
    wire = prefix + b''.join(roots) + rows + paths
    args = (mode, depth, owners, positions, roots)
    verify(wire, *args)
    row_start = len(prefix) + len(roots)*DIGEST
    controls = {'query': HEADER.size, 'root': len(prefix), 'row_word': row_start,
                'row_salt': row_start + 8, 'sibling': len(wire)-1}
    for offset in controls.values():
        changed = bytearray(wire)
        changed[offset] ^= 1
        expect_rejection(bytes(changed), args)
    expect_rejection(wire[:-1], args)
    expect_rejection(wire+b'\x00', args)
    owner_width = ROW * len(positions)
    swapped = wire[:row_start] + rows[owner_width:2*owner_width] + rows[:owner_width] + rows[2*owner_width:] + paths
    expect_rejection(swapped, args)
    timings = []
    for _ in range(9):
        start = time.process_time_ns()
        verify(wire, *args)
        timings.append(time.process_time_ns() - start)
    return {'wire_B': len(wire), 'header_and_queries_B': len(prefix), 'commitments_B': len(roots)*DIGEST,
            'opened_rows_and_salts_B': len(rows), 'authentication_siblings_B': len(paths),
            'wire_sha256': sha(wire).hex(), 'verify_cpu_ns': timings,
            'median_verify_cpu_ns': statistics.median(timings),
            'rejected_controls': list(controls) + ['truncated', 'trailing', 'owners_swapped']}


def panel(lib_path, depth, owners, q):
    n = 1 << depth
    require(1 <= q < n and 2 <= owners <= 255, 'invalid panel')
    digests = bytearray(owners*n*DIGEST)
    processes = []
    roots = []
    transfer = []
    try:
        for owner in range(owners):
            p = subprocess.Popen([sys.executable, str(Path(__file__).resolve()), '--owner', str(owner), '--depth', str(depth), '--lib', str(lib_path)], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            processes.append(p)
            root = bytearray(DIGEST)
            read_exact(p.stdout, root)
            roots.append(bytes(root))
            start = owner*n*DIGEST
            transfer.append(read_exact(p.stdout, memoryview(digests)[start:start+n*DIGEST]))
        tree = bytearray(2*n*DIGEST)
        library(lib_path).joint_tree(buffer_ptr(digests), n, owners, buffer_ptr(tree))
        del digests
        joint_root = bytes(tree[32:64])
        positions = challenge(depth, owners, q, roots, joint_root)
        request = json.dumps(positions).encode() + b'\n'
        rows, paths = [], []
        for p in processes:
            response, _ = p.communicate(request)
            require(p.returncode == 0 and len(response) >= q*ROW, 'owner opening failed')
            rows.append(response[:q*ROW])
            paths.append(response[q*ROW:])
        combined_rows = b''.join(rows)
        joint_path = siblings(tree, positions, n)
        separate = measure(0, depth, owners, positions, roots, combined_rows, b''.join(paths))
        joint = measure(1, depth, owners, positions, [joint_root], combined_rows, joint_path)
        require(all(len(p) == len(joint_path) for p in paths), 'unmatched path geometry')
        saved = separate['wire_B'] - joint['wire_B']
        require(saved == (owners-1)*(DIGEST+len(joint_path)), 'unaccounted wire delta')
        return {'positions_per_owner': n, 'owners': owners, 'queries': positions,
                'separate_owner_trees': separate, 'coordinator_tree_of_owner_digests': joint,
                'opening_wire_saved_B': saved, 'coordinator_digest_upload_B_per_owner': transfer,
                'coordinator_digest_upload_B_total': sum(transfer),
                'paired_harness_owner_root_B': sum(map(len, roots)),
                'joint_component_B_per_owner': joint['wire_B']/owners}
    finally:
        for p in processes:
            if p.poll() is None:
                p.kill()
            p.wait()
            for pipe in (p.stdin, p.stdout):
                if pipe and not pipe.closed:
                    pipe.close()


def run():
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    require(os.sched_getaffinity(0) == {cpu}, 'affinity failed')
    with tempfile.TemporaryDirectory() as scratch:
        src = Path(scratch)/'trees.cpp'
        lib = Path(scratch)/'trees.so'
        src.write_text(NATIVE, encoding='utf-8')
        flags = ['-std=c++11', '-O3', '-fPIC', '-shared', '-Wno-deprecated-declarations']
        subprocess.run(['g++', *flags, str(src), '-lcrypto', '-o', str(lib)], check=True)
        panels = [panel(lib, 5, 3, 1), panel(lib, 5, 3, 31), panel(lib, 21, 12, 81)]
    report = {'status': 'PASS', 'proposal': 'SIT-BIP-0501', 'panels': panels,
              'host': {'cpu_affinity': [cpu], 'arch': platform.machine(), 'python': platform.python_version(),
                       'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0], 'flags': flags},
              'wire': 'Each wire includes its header, literal query indices, roots, owner-ordered 8-byte fixture values and 32-byte salts, and every sibling. Both arms use identical positions selected after both commitments. The reader checks externally pinned roots and positions.',
              'transfer': 'The upload counts bytes read from owner processes before the joint commitment. Separate trees need only their roots at this stage. Each fixture table is streamed in full once for the joint layout. Network framing, transport latency and local memory copies are excluded.',
              'timing': 'Nine warm single-core Python reader calls over the complete in-memory opening wire. Native commitment construction and all I/O are excluded.',
              'scope': 'Public synthetic row openings only. These are alternative commitment layouts, not full R7.16 transcripts. A replacement for individually pinned commitments would also need owner agreement on the roster and root, transcript and constraint binding, and an abort-safe hiding argument. No ZK, custody, recovery-size or adoption verdict follows.'}
    dest = Path(__file__).resolve().parents[2]/DATASET
    dest.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=dest.parent, delete=False) as out:
        tmp = Path(out.name)
        json.dump(report, out, indent=2, allow_nan=False)
        out.write('\n')
    try:
        require(json.loads(tmp.read_text(encoding='utf-8')) == report, 'dataset round trip failed')
        os.replace(tmp, dest)
    finally:
        tmp.unlink(missing_ok=True)
    result = panels[-1]
    print(json.dumps({'status': 'PASS', 'dataset': DATASET, 'owners': result['owners'],
                      'separate_opening_B': result['separate_owner_trees']['wire_B'],
                      'joint_opening_B': result['coordinator_tree_of_owner_digests']['wire_B'],
                      'digest_upload_B': result['coordinator_digest_upload_B_total'],
                      'separate_verify_cpu_ns': result['separate_owner_trees']['median_verify_cpu_ns'],
                      'joint_verify_cpu_ns': result['coordinator_tree_of_owner_digests']['median_verify_cpu_ns']}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--owner', type=int)
    parser.add_argument('--depth', type=int)
    parser.add_argument('--lib', type=Path)
    args = parser.parse_args()
    if args.owner is None and args.depth is None and args.lib is None:
        run()
    elif args.owner is not None and args.depth is not None and args.lib is not None:
        owner_process(args.lib, args.depth, args.owner)
    else:
        parser.error('owner mode requires --owner, --depth and --lib together')
