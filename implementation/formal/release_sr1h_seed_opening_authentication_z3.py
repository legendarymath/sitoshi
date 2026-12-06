'''Measure authentication of a punctured binary seed forest on one CPU.

Experimental wire: one layout byte, one 32-byte forest commitment, then for
 each tree one hidden leaf digest and root-to-leaf sibling seeds. The native
 verifier receives only the wire and a public statement. The expansion-only
 control is a timing baseline and must never be used to accept an opening.
'''
import argparse
import ctypes as ct
import hashlib
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

import z3

ROOT = Path(__file__).resolve().parents[2]
TREES = 15
TRIALS = 12
LAYOUTS = ((8,) * TREES, (8,) * 7 + (9,) * 8)
TITLE = 'Seed-opening authentication for private BIP-32 recovery'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def cover_theorem(depth):
    hidden, leaf = z3.BitVecs('hidden leaf', depth)
    memberships = []
    for level in range(1, depth + 1):
        leaf_prefix = z3.Extract(depth - 1, depth - level, leaf)
        hidden_prefix = z3.Extract(depth - 1, depth - level, hidden)
        memberships.append(z3.If(leaf_prefix == (hidden_prefix ^ 1), 1, 0))
    solver = z3.Solver()
    solver.add(z3.Sum(memberships) != z3.If(leaf == hidden, 0, 1))
    result = solver.check()
    check(result == z3.unsat, 'sibling partition failed at depth %d: %s' % (depth, result))
    return str(result)


def node_hash(tag, tree, node, payload):
    return sha(tag + bytes([tree]) + node.to_bytes(2, 'big') + payload)


def public_statement(amount):
    # A synthetic transaction and its spent output. Both scripts are v1/32.
    outpoint = sha(b'SR1H fixture outpoint') + bytes(4)
    script = bytes.fromhex('5120') + sha(b'fixture recipient')
    prev_script = bytes.fromhex('5120') + sha(b'fixture previous output')
    tx = (bytes.fromhex('0200000001') + outpoint + bytes.fromhex('00ffffffff01')
          + amount.to_bytes(8, 'little') + bytes([len(script)]) + script + bytes(4))
    spent = (50000).to_bytes(8, 'little') + bytes([len(prev_script)]) + prev_script
    return sha(b'SR1H opening fixture v1' + tx + spent)


def make_wire(profile, statement, fixture):
    # Breadth-first prover, independent of the verifier's recursive traversal.
    trees = []
    roots = []
    for tree, depth in enumerate(LAYOUTS[profile]):
        limit = 1 << depth
        seeds = {1: sha(b'synthetic private fixture' + bytes([fixture, profile, tree]))[:16]}
        for node in range(1, limit):
            children = node_hash(b'E', tree, node, seeds[node])
            seeds[2 * node], seeds[2 * node + 1] = children[:16], children[16:]
        digests = {i: node_hash(b'L', tree, i, seeds[i]) for i in range(limit, 2 * limit)}
        for node in range(limit - 1, 0, -1):
            digests[node] = node_hash(b'N', tree, node, digests[2 * node] + digests[2 * node + 1])
        roots.append(digests[1])
        trees.append((limit, seeds, digests))
    root = sha(b'R' + bytes([profile]) + statement + b''.join(roots))
    wire = bytearray(bytes([profile]) + root)
    fingerprint = 0
    for tree, (limit, seeds, digests) in enumerate(trees):
        challenge = sha(b'Q' + bytes([profile, tree]) + statement + root)
        hidden = limit + int.from_bytes(challenge[:2], 'big') % limit
        wire.extend(digests[hidden])
        siblings = []
        index = hidden
        while index > 1:
            siblings.append(seeds[index ^ 1])
            index //= 2
        wire.extend(b''.join(reversed(siblings)))
        for node in range(limit, 2 * limit):
            if node != hidden:
                fingerprint ^= int.from_bytes(seeds[node][:8], 'little')
    return bytes(wire), fingerprint


NATIVE = r'''
#include <stdint.h>
#include <stddef.h>
#include <string.h>
#include <openssl/sha.h>

typedef unsigned char byte;
typedef struct {
    unsigned tree, depth, hidden;
    const byte *hole, *siblings;
    int authenticate;
    uint64_t fingerprint;
} Tree;

static void hash_node(byte tag, unsigned tree, unsigned node,
                      const byte *payload, size_t size, byte out[32]) {
    byte buf[68];
    buf[0] = tag;
    buf[1] = (byte)tree;
    buf[2] = (byte)(node >> 8);
    buf[3] = (byte)node;
    memcpy(buf + 4, payload, size);
    SHA256(buf, size + 4, out);
}

static void walk(Tree *t, unsigned node, unsigned level, const byte *seed, byte out[32]) {
    if (level == t->depth) {
        if (seed) {
            uint64_t word = 0;
            for (unsigned i = 0; i < 8; ++i) word |= (uint64_t)seed[i] << (8 * i);
            t->fingerprint ^= word;
            if (t->authenticate) hash_node('L', t->tree, node, seed, 16, out);
        } else if (t->authenticate) {
            memcpy(out, t->hole, 32);
        }
        return;
    }
    byte children[32], hashes[64];
    const byte *left, *right;
    if (seed) {
        hash_node('E', t->tree, node, seed, 16, children);
        left = children;
        right = children + 16;
    } else {
        unsigned hidden_right = (t->hidden >> (t->depth - level - 1)) & 1;
        const byte *sibling = t->siblings + 16 * level;
        left = hidden_right ? sibling : NULL;
        right = hidden_right ? NULL : sibling;
    }
    walk(t, 2 * node, level + 1, left, hashes);
    walk(t, 2 * node + 1, level + 1, right, hashes + 32);
    if (t->authenticate) hash_node('N', t->tree, node, hashes, 64, out);
}

int run_opening(const byte *wire, size_t length, const byte *statement,
                unsigned expected_profile, int authenticate, uint64_t *fingerprint) {
    if (expected_profile > 1 || length < 33 || wire[0] != expected_profile) return 0;
    size_t required = 33;
    for (unsigned tree = 0; tree < 15; ++tree)
        required += 32 + 16 * (8 + (expected_profile == 1 && tree >= 7));
    if (length != required) return 0;
    byte forest[34 + 32 * 15], challenge_input[67], digest[32];
    forest[0] = 'R'; forest[1] = (byte)expected_profile;
    memcpy(forest + 2, statement, 32);
    challenge_input[0] = 'Q'; challenge_input[1] = (byte)expected_profile;
    memcpy(challenge_input + 3, statement, 32);
    memcpy(challenge_input + 35, wire + 1, 32);
    size_t offset = 33;
    *fingerprint = 0;
    for (unsigned tree = 0; tree < 15; ++tree) {
        challenge_input[2] = (byte)tree;
        SHA256(challenge_input, sizeof challenge_input, digest);
        unsigned depth = 8 + (expected_profile == 1 && tree >= 7);
        unsigned hidden = (((unsigned)digest[0] << 8) | digest[1]) & ((1u << depth) - 1);
        Tree t = {tree, depth, hidden, wire + offset, wire + offset + 32, authenticate, 0};
        walk(&t, 1, 0, NULL, forest + 34 + 32 * tree);
        *fingerprint ^= t.fingerprint;
        offset += 32 + depth * 16;
    }
    if (!authenticate) return 1;
    SHA256(forest, sizeof forest, digest);
    return memcmp(digest, wire + 1, 32) == 0;
}
'''


def native_library(directory):
    source = directory / 'opening.c'
    library = directory / 'opening.so'
    source.write_text(NATIVE, encoding='ascii')
    cc = shutil.which('cc')
    check(cc, 'C compiler missing')
    subprocess.run([cc, '-O3', '-std=c11', '-fPIC', '-shared', str(source), '-o', str(library), '-lcrypto'], check=True)
    lib = ct.CDLL(str(library))
    lib.run_opening.argtypes = [ct.c_char_p, ct.c_size_t, ct.c_char_p, ct.c_uint, ct.c_int, ct.POINTER(ct.c_uint64)]
    lib.run_opening.restype = ct.c_int
    return lib, subprocess.check_output([cc, '--version'], text=True).splitlines()[0]


def measure(lib, profile):
    layout = LAYOUTS[profile]
    statement = public_statement(49000)
    changed = public_statement(48999)
    runner = lib.run_opening
    word = ct.c_uint64()
    result_pointer = ct.pointer(word)
    fixtures = [make_wire(profile, statement, fixture) for fixture in range(2)]
    controls = 0
    for wire, expected in fixtures:
        for mode in (0, 1):
            check(runner(wire, len(wire), statement, profile, mode, result_pointer) == 1 and word.value == expected, 'valid opening disagrees with Python')
        invalid = [(wire, changed, profile), (wire, statement, profile ^ 1),
                   (wire[:-1], statement, profile), (wire + bytes(1), statement, profile)]
        for offset in (0, 1, 33, 65, len(wire) - 1):
            damaged = bytearray(wire)
            damaged[offset] ^= 1
            invalid.append((bytes(damaged), statement, profile))
        for bad_wire, context, selector in invalid:
            check(runner(bad_wire, len(bad_wire), context, selector, 1, result_pointer) == 0, 'invalid opening accepted')
            controls += 1
    pairs = []
    for trial in range(TRIALS):
        # Each fixture runs equally often in each execution order.
        wire, expected = fixtures[(trial // 2) % 2]
        row = [0, 0]
        for mode in ((0, 1) if trial % 2 == 0 else (1, 0)):
            start = time.thread_time_ns()
            ok = runner(wire, len(wire), statement, profile, mode, result_pointer)
            row[mode] = time.thread_time_ns() - start
            check(ok == 1 and word.value == expected, 'timed opening mismatch')
        pairs.append(row)
    return {'layout': list(layout), 'opened_leaves': sum((1 << d) - 1 for d in layout),
            'wire_bytes_including_root': len(fixtures[0][0]), 'negative_controls': controls,
            'wire_sha256': [hashlib.sha256(w).hexdigest() for w, _ in fixtures],
            'pairs_ns_expansion_then_authenticated': pairs,
            'expansion_median_ms': statistics.median(r[0] for r in pairs) / 1e6,
            'authenticated_median_ms': statistics.median(r[1] for r in pairs) / 1e6,
            'median_paired_authentication_increment_ms': statistics.median(b - a for a, b in pairs) / 1e6}


def replays():
    rows = []
    for name in ('release_mldsa44_hint_reference_crossover_z3.py', 'release_sr1h_scalar_range_prefix_deficits_z3.py'):
        path = ROOT / 'implementation/formal' / name
        result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, text=True, timeout=120)
        check(result.returncode == 0, name + '\n' + (result.stdout + result.stderr)[-2000:])
        rows.append({'path': str(path.relative_to(ROOT)), 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'exit': result.returncode})
    return rows


def archive(rows):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    marker = '// release-sr1h-seed-authentication-v1'
    if marker.encode() in original:
        return 'first verified measurement already archived'
    lines = ['', marker, '== ' + TITLE, '', 'Turn 1752 estimated 3.1383 ms of spare CPU per proof under its R9.8 accounting. Turn 1754 separately priced homogenized carry checks. The following experiment measures a SHA-256 seed-opening component with two explicit tree layouts on one pinned RunPod core.', '']
    for row in rows:
        lines.append(('For 15 trees with %d total index bits, the opening occupied %d bytes including the root. The verifier regenerated %d opened leaves. Across 12 paired trials, expansion alone took a median %.4f ms and authenticated expansion took %.4f ms. The median within-pair increase was %.4f ms.') % (sum(row['layout']), row['wire_bytes_including_root'], row['opened_leaves'], row['expansion_median_ms'], row['authenticated_median_ms'], row['median_paired_authentication_increment_ms']))
        lines.append('')
    lines.extend(['The timings include opening parsing, challenge derivation and seed traversal. Authenticated expansion also hashes leaves and reconstructs the forest commitment. Each layout uses a synthetic transaction and a fixture-specific commitment format. The index-bit totals describe the layouts only. Applying these timings to R9.8 requires matching its expansion and commitment algorithms on the same backend. F36 still requires an independently verified, serialized payment proof and a complete CPU measurement.', ''])
    fd, name = tempfile.mkstemp(dir=draft.parent, suffix='.typ')
    candidate = Path(name)
    try:
        with os.fdopen(fd, 'wb') as out:
            out.write(original + ('\n' + '\n'.join(lines)).encode('utf-8'))
        candidate.chmod(draft.stat().st_mode)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True)
        check(draft.read_bytes() == original, 'archival draft changed during private compile')
        os.replace(candidate, draft)
    finally:
        candidate.unlink(missing_ok=True)
    return 'first verified measurement added after private compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    theorem = {str(d): cover_theorem(d) for d in sorted(set(sum(LAYOUTS, ())))}
    replay = replays()
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    with tempfile.TemporaryDirectory() as tmp:
        lib, compiler = native_library(Path(tmp))
        rows = [measure(lib, profile) for profile in range(len(LAYOUTS))]
    print(json.dumps({'status': 'PASS', 'core': cpu, 'compiler': compiler, 'z3': z3.get_version_string(),
                      'sibling_partition_disagreement': theorem, 'layouts': rows, 'repository_replays': replay,
                      'archive': archive(rows) if args.archive else 'not requested',
                      'serialized_payment_proof_bytes': None, 'full_payment_verifier_ms': None,
                      'scope': 'Experimental opening component only. Timings cannot be added to or subtracted from R9.8 across different expansion backends. Index lengths do not establish a security level.'}), flush=True)


if __name__ == '__main__':
    main()
