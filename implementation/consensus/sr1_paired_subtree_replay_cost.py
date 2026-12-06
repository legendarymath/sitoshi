"""Measure SR-1 owner subtree retention on public, regenerable paired rows.

The coordinator receives an ordered vector of local roots from each owner.
For each bucket it hashes the owner roots together, then builds an upper tree.
The comparison uses the same independently supplied challenge for both layouts,
formed after both roots are available. This is an opening-component experiment.
"""
import ctypes as ct
import hashlib
import json
import os
import platform
import statistics
import struct
import subprocess
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/sr1_paired_subtree_replay_cost.json'
LOG_PAIRS = 20
OWNERS = 12
QUERIES = 81
UPLOAD_LIMIT = 4 << 20
HEADER = struct.Struct('<4sBBHH')
CPU = time.process_time_ns

NATIVE = r'''
#include <cstdint>
#include <cstring>
#include <openssl/sha.h>
using B = unsigned char;
static void le(B* p, uint64_t x, unsigned n) {
    for (unsigned i=0; i<n; ++i) { p[i]=static_cast<B>(x); x >>= 8; }
}
static void digest(const B* p, unsigned n, B* out) {
    SHA256_CTX c;
    SHA256_Init(&c); SHA256_Update(&c,p,n); SHA256_Final(out,&c);
}
extern "C" int buckets(const B* seed, unsigned owner, unsigned log_pairs,
                        unsigned depth, unsigned first, unsigned count,
                        B* caps, B* retained) {
    if (!seed || !caps || depth<1 || depth>4 || log_pairs<depth || log_pairs>24) return 1;
    const unsigned width=1u<<depth, total=1u<<(log_pairs-depth);
    if (first>total || count>total-first) return 2;
    B tree[32][32], salt_input[41]={0}, leaf[57]={1}, parent[65]={2};
    std::memcpy(salt_input+1,seed,32);
    le(salt_input+33,owner,4); le(leaf+1,owner,4);
    for (unsigned g=0; g<count; ++g) {
        for (unsigned j=0; j<width; ++j) {
            const unsigned index=(first+g)*width+j;
            const uint64_t row=(uint64_t(owner)<<32)+index;
            le(salt_input+37,index,4); le(leaf+5,index,4);
            le(leaf+9,row,8); le(leaf+17,row+(1u<<log_pairs),8);
            digest(salt_input,sizeof(salt_input),leaf+25);
            digest(leaf,sizeof(leaf),tree[width+j]);
        }
        for (unsigned i=width-1; i>0; --i) {
            std::memcpy(parent+1,tree[2*i],64);
            digest(parent,sizeof(parent),tree[i]);
        }
        std::memcpy(caps+size_t(g)*32,tree[1],32);
        const size_t span=size_t(2*width-2)*32;
        if (retained) std::memcpy(retained+size_t(g)*span,tree[2],span);
    }
    return 0;
}
'''


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).digest()


def u32(x):
    return struct.pack('<I', x)


def owner_seed(owner):
    return sha(b'Sitoshi SR1 public replay fixture v1' + u32(owner))


def payload(owner, index, log_pairs):
    coords = u32(owner) + u32(index)
    row = (owner << 32) + index
    salt = sha(b'\x00' + owner_seed(owner) + coords)
    return struct.pack('<QQ', row, row + (1 << log_pairs)) + salt


def build_native(tmp):
    src, lib = tmp / 'buckets.cpp', tmp / 'buckets.so'
    src.write_text(NATIVE, encoding='utf-8')
    flags = ['-std=c++11', '-O3', '-shared', '-fPIC', '-Wno-deprecated-declarations']
    subprocess.run(['g++', *flags, str(src), '-o', str(lib), '-lcrypto'], check=True)
    module = ct.CDLL(str(lib))
    fn = module.buckets
    fn.argtypes = [ct.c_char_p] + [ct.c_uint] * 5 + [ct.c_void_p] * 2
    fn.restype = ct.c_int
    return fn, flags


def address(buf):
    return ct.addressof(ct.c_ubyte.from_buffer(buf))


def generate(fn, owner, log_pairs, depth, first, count, keep):
    width = 1 << depth
    cap = bytearray(32 * count)
    nodes = bytearray((2 * width - 2) * 32 * count) if keep else None
    rc = fn(owner_seed(owner), owner, log_pairs, depth, first, count,
            address(cap), address(nodes) if keep else None)
    check(rc == 0, 'native bucket parameters rejected')
    return cap, nodes


def commitment(fn, log_pairs, owners, depth, keep):
    count = 1 << (log_pairs - depth)
    caps, forests, times = [], [], []
    for owner in range(owners):
        start = CPU()
        cap, nodes = generate(fn, owner, log_pairs, depth, 0, count, keep)
        times.append(CPU() - start)
        caps.append(cap)
        forests.append(nodes)
    start = CPU()
    upper = [b''] * (2 * count)
    for g in range(count):
        pos = 32 * g
        upper[count + g] = sha(b'\x03' + u32(g) + b''.join(c[pos:pos+32] for c in caps))
    for i in range(count - 1, 0, -1):
        upper[i] = sha(b'\x04' + upper[2*i] + upper[2*i+1])
    stats = {'owner_commit_cpu_ns': times, 'coordinator_build_cpu_ns': CPU() - start,
             'upload_per_owner_B': [len(c) for c in caps],
             'retained_local_node_B_per_owner': [len(n) if n is not None else 0 for n in forests]}
    return upper, forests, stats


def boundary(indices):
    current = set(indices)
    while current != {1}:
        yield from sorted(i ^ 1 for i in current if (i ^ 1) not in current)
        current = {i // 2 for i in current}


def buckets_for(positions, width):
    groups = {}
    for p in sorted(positions):
        groups.setdefault(p // width, []).append(p)
    return groups


def opening(fn, upper, forests, log_pairs, depth, positions):
    width = 1 << depth
    count = 1 << (log_pairs - depth)
    span = (2 * width - 2) * 32
    groups = buckets_for(positions, width)
    owners = len(forests)
    wire = bytearray(HEADER.pack(b'SRP1', log_pairs, depth, owners, len(positions)) + upper[1])
    local_bytes = 0
    response_times = []
    for owner, retained in enumerate(forests):
        start = CPU()
        for g, points in groups.items():
            if retained is None:
                _, nodes = generate(fn, owner, log_pairs, depth, g, 1, True)
            else:
                nodes = memoryview(retained)[g*span:(g+1)*span]
            for p in points:
                wire.extend(payload(owner, p, log_pairs))
            for i in boundary([width + p % width for p in points]):
                offset = (i - 2) * 32
                wire.extend(nodes[offset:offset+32])
                local_bytes += 32
        response_times.append(CPU() - start)
    upper_start = len(wire)
    for i in boundary([count + g for g in groups]):
        wire.extend(upper[i])
    parts = {'header_and_root_B': HEADER.size + 32, 'rows_and_salts_B': 48 * owners * len(positions),
             'owner_siblings_B': local_bytes, 'common_siblings_B': len(wire) - upper_start}
    check(sum(parts.values()) == len(wire), 'wire components do not sum')
    return bytes(wire), parts, response_times


def reconstruct(layer, tag, read):
    # Consume missing children in parent order, independently of the encoder.
    while set(layer) != {1}:
        parents = {}
        for p in sorted({child >> 1 for child in layer}):
            a, b = 2*p, 2*p+1
            left = layer[a] if a in layer else read(32)
            right = layer[b] if b in layer else read(32)
            parents[p] = sha(tag + left + right)
        layer = parents
    return layer[1]


def verify(wire, anchor, log_pairs, owners, depth, positions):
    cursor = 0
    def read(n):
        nonlocal cursor
        check(cursor + n <= len(wire), 'truncated opening')
        result = wire[cursor:cursor+n]
        cursor += n
        return result
    check(HEADER.unpack(read(HEADER.size)) == (b'SRP1', log_pairs, depth, owners, len(positions)), 'header')
    check(read(32) == anchor, 'anchor')
    check(0 < len(positions) == len(set(positions)) and all(0 <= p < 1 << log_pairs for p in positions), 'positions')
    width = 1 << depth
    count = 1 << (log_pairs - depth)
    groups = buckets_for(positions, width)
    roots = {g: bytearray() for g in groups}
    for owner in range(owners):
        for g, points in groups.items():
            layer = {width + p % width: sha(b'\x01' + u32(owner) + u32(p) + read(48)) for p in points}
            roots[g].extend(reconstruct(layer, b'\x02', read))
    layer = {count+g: sha(b'\x03' + u32(g) + r) for g, r in roots.items()}
    check(reconstruct(layer, b'\x04', read) == anchor, 'root mismatch')
    check(cursor == len(wire), 'trailing bytes')


def negative_controls(wire, root, log_pairs, owners, depth, positions):
    def flip(data, i):
        return data[:i] + bytes([data[i] ^ 1]) + data[i+1:]
    cases = {'changed_row': (flip(wire, HEADER.size + 32), root, positions),
             'changed_salt': (flip(wire, HEADER.size + 48), root, positions),
             'changed_last_digest': (flip(wire, len(wire)-1), root, positions),
             'foreign_root': (wire, flip(root, 0), positions),
             'truncated': (wire[:-1], root, positions), 'trailing': (wire + b'x', root, positions)}
    used = set(positions)
    other = next(i for i in range(1 << log_pairs) if i not in used)
    cases['different_query'] = (wire, root, sorted([other, *positions[1:]]))
    for name, args in cases.items():
        data, expected, queries = args
        try:
            verify(data, expected, log_pairs, owners, depth, queries)
        except ValueError:
            continue
        raise ValueError('accepted negative control ' + name)
    return list(cases)


def sample_positions(roots, log_pairs, q):
    seed = sha(b'SRP1 matched panel after commitments' + b''.join(roots))
    positions = set()
    counter = 0
    while len(positions) < q:
        word = sha(seed + u32(counter))
        positions.add(int.from_bytes(word[:4], 'little') % (1 << log_pairs))
        counter += 1
    return sorted(positions)


def panel(fn, log_pairs, owners, q, forced=None):
    cached = commitment(fn, log_pairs, owners, 3, True)
    replay = commitment(fn, log_pairs, owners, 3, False)
    deeper = commitment(fn, log_pairs, owners, 4, False)
    check(cached[0] == replay[0], 'retention changed a commitment')
    positions = forced if forced is not None else sample_positions([cached[0][1], deeper[0][1]], log_pairs, q)
    rows, reference_wire = [], None
    for name, depth, state in [('retained', 3, cached), ('regenerated', 3, replay), ('regenerated', 4, deeper)]:
        upper, forests, stats = state
        wire, parts, times = opening(fn, upper, forests, log_pairs, depth, positions)
        if depth == 3 and name == 'retained':
            reference_wire = wire
        elif depth == 3:
            check(wire == reference_wire, 'regeneration changed the wire')
        verify(wire, upper[1], log_pairs, owners, depth, positions)
        trials = []
        for _ in range(7):
            start = CPU()
            verify(wire, upper[1], log_pairs, owners, depth, positions)
            trials.append(CPU() - start)
        cases = negative_controls(wire, upper[1], log_pairs, owners, depth, positions)
        check(max(stats['upload_per_owner_B']) <= UPLOAD_LIMIT, 'cap upload exceeded budget')
        groups = len({p >> depth for p in positions})
        rows.append(dict(stats, strategy=name, local_depth=depth, root=upper[1].hex(),
                         opening_B=len(wire), opening_sha256=sha(wire).hex(), components=parts,
                         owner_response_cpu_ns=times, verify_cpu_ns=trials,
                         median_verify_cpu_ns=statistics.median(trials), rejected_controls=cases,
                         regenerated_pairs_per_owner=groups * (1 << depth) if name == 'regenerated' else 0))
    return {'log2_pairs_per_owner': log_pairs, 'owners': owners, 'positions': positions, 'rows': rows,
            'depth4_minus_depth3_opening_B': rows[2]['opening_B'] - rows[1]['opening_B']}


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with tempfile.TemporaryDirectory() as directory:
        fn, flags = build_native(Path(directory))
        # All leaves in the first bucket plus points spanning several other buckets.
        control = panel(fn, 7, 2, 12, list(range(8)) + [10, 63, 64, 127])
        result = panel(fn, LOG_PAIRS, OWNERS, QUERIES)
    report = {'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'cpu_affinity': core, 'architecture': platform.machine(), 'python': platform.python_version(),
              'compiler': subprocess.check_output(['g++', '--version'], text=True).splitlines()[0],
              'compiler_flags': flags, 'upload_limit_per_owner_B': UPLOAD_LIMIT,
              'control': control, 'production_domain': result,
              'measurement': 'Owner storage counts retained non-root Merkle digests between commitment and query. Root uploads are raw 32-byte digests. The coordinator retains the upper tree. CPU trials use a warm, single-core Python verifier.',
              'scope': 'Public reproducible 8-byte fixture rows and a 32-byte salt per pair. Regeneration excludes the cost of recovering private trace values. The two-layout challenge is an experimental control. Full private proof, retry privacy, process RSS and network framing remain unmeasured.'}
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
        tmp = out.name
        try:
            json.dump(report, out, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            out.close()
            os.unlink(tmp)
            raise
    try:
        os.replace(tmp, DATA)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)
    small = [{k: row[k] for k in ('strategy', 'local_depth', 'opening_B', 'median_verify_cpu_ns', 'regenerated_pairs_per_owner')} for row in result['rows']]
    print(json.dumps({'status': 'PASS', 'dataset': str(DATA.relative_to(ROOT)), 'panels': small,
                      'depth4_minus_depth3_opening_B': result['depth4_minus_depth3_opening_B'],
                      'retained_node_B_one_cached_wallet': result['rows'][0]['retained_local_node_B_per_owner'][0],
                      'median_owner_response_cpu_ns': [statistics.median(r['owner_response_cpu_ns']) for r in result['rows']]}))


if __name__ == '__main__':
    main()
