"""Count live Boolean gates for the fixed-length BIP-32 master HMAC. Python 3.12, Z3, Typst."""
import argparse
from array import array
from collections import Counter
import fcntl
import hashlib
import hmac
import json
from math import isqrt
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
PRIOR = Path('implementation/formal/release_hd_hardened_round_sharing_z3.py')
MASK = (1 << 64) - 1
INPUT_END = 514  # Constants 0 and 1, then 512 input bits.


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


primes = [p for p in range(2, 410) if all(p % d for d in range(2, isqrt(p) + 1))][:80]
IV = [isqrt(p << 128) & MASK for p in primes[:8]]
K = [cube_root(p << 192) & MASK for p in primes]
assert len(K) == 80 and K[-1] == 0x6c44198c4a475817


def adder(x, y, xor, band, zero, mode):
    p = [xor(a, b) for a, b in zip(x, y, strict=True)]
    if mode == 'ripple':
        carry = zero
        out = []
        for i in range(64):
            out.append(xor(p[i], carry))
            if i < 63:
                carry = xor(x[i], band(p[i], xor(x[i], carry)))
        return out
    assert mode == 'prefix'
    g = [band(x[i], y[i]) for i in range(63)]
    prop = p[:63]

    def merge(hi, lo):
        # Generate and propagate are mutually exclusive, so XOR implements OR here.
        g[hi] = xor(g[hi], band(prop[hi], g[lo]))
        prop[hi] = band(prop[hi], prop[lo])

    for span in (1, 2, 4, 8, 16, 32):
        for hi in range(2 * span - 1, 63, 2 * span):
            merge(hi, hi - span)
    for span in (16, 8, 4, 2, 1):
        for hi in range(3 * span - 1, 63, 2 * span):
            merge(hi, hi - span)
    return [p[0]] + [xor(p[i], g[i - 1]) for i in range(1, 64)]


def prove_adders():
    x, y = z3.BitVecs('x y', 64)
    def bits(w):
        return [z3.Extract(i, i, w) for i in range(64)]
    results = {}
    for mode in ('ripple', 'prefix'):
        out = adder(bits(x), bits(y), lambda a, b: a ^ b, lambda a, b: a & b,
                    z3.BitVecVal(0, 1), mode)
        solver = z3.SolverFor('QF_BV')
        solver.set(timeout=90000)
        solver.add(z3.Concat(*reversed(out)) != x + y)
        result = solver.check()
        assert result == z3.unsat, (mode, result)
        results[mode + '_differs_from_uint64_add'] = str(result)
    solver = z3.SolverFor('QF_BV')
    solver.add(x == 1, y == 1, (x ^ y) != x + y)
    assert solver.check() == z3.sat
    results['carry_omission_control'] = 'sat'
    return results


class Circuit:
    def __init__(self, mode):
        self.mode = mode
        self.op = bytearray(INPUT_END)
        self.left = array('I', [0]) * INPUT_END
        self.right = array('I', [0]) * INPUT_END

    def gate(self, op, a, b):
        wire = len(self.op)
        self.op.append(op)
        self.left.append(a)
        self.right.append(b)
        return wire

    def xor(self, a, b):
        if a == b:
            return 0
        if a == 0 or b == 0:
            return a or b
        return self.gate(1, a, b)

    def band(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == 1 or a == b:
            return b
        if b == 1:
            return a
        return self.gate(2, a, b)

    def add(self, first, *rest):
        out = first
        for other in rest:
            out = adder(out, other, self.xor, self.band, 0, self.mode)
        return out

    def sigma(self, w, a, b, c, shift=False):
        return [self.xor(self.xor(w[(j + a) % 64], w[(j + b) % 64]),
                         0 if shift and j + c >= 64 else w[(j + c) % 64]) for j in range(64)]

    def compress(self, state, block):
        w = list(block)
        for t in range(16, 80):
            w.append(self.add(self.sigma(w[t - 2], 19, 61, 6, True), w[t - 7],
                              self.sigma(w[t - 15], 1, 8, 7, True), w[t - 16]))
        a, b, c, d, e, f, g, h = state
        for t in range(80):
            choice = [self.xor(z, self.band(x, self.xor(y, z))) for x, y, z in zip(e, f, g)]
            major = [self.xor(x, self.band(self.xor(x, y), self.xor(x, z))) for x, y, z in zip(a, b, c)]
            t1 = self.add(h, self.sigma(e, 14, 18, 41), choice, word(K[t]), w[t])
            t2 = self.add(self.sigma(a, 28, 34, 39), major)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(state, (a, b, c, d, e, f, g, h))]


def word(v):
    return [(v >> j) & 1 for j in range(64)]


def words(data):
    assert len(data) % 8 == 0
    return [word(int.from_bytes(data[j:j + 8], 'big')) for j in range(0, len(data), 8)]


def build(mode):
    circuit = Circuit(mode)
    key = b'Bitcoin seed'.ljust(128, b'\0')
    iv = [word(v) for v in IV]
    pads = [circuit.compress(iv, words(bytes(v ^ pad for v in key))) for pad in (0x36, 0x5c)]
    assert len(circuit.op) == INPUT_END  # Both public pads folded completely.
    tail = words(b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big'))
    seed = [list(range(2 + 64 * i, 2 + 64 * (i + 1))) for i in range(8)]
    inner = circuit.compress(pads[0], seed + tail)
    output = circuit.compress(pads[1], inner + tail)
    return circuit, output


def evaluate(mode, seeds):
    circuit, output = build(mode)
    n = len(circuit.op)
    live = bytearray(n)
    for w in output:
        for node in w:
            live[node] = 1
    for node in range(n - 1, INPUT_END - 1, -1):
        if live[node]:
            live[circuit.left[node]] = live[circuit.right[node]] = 1
    assert all(live[2:INPUT_END])
    values = [0] * n
    values[1] = (1 << len(seeds)) - 1
    for w in range(8):
        samples = [int.from_bytes(s[w * 8:w * 8 + 8], 'big') for s in seeds]
        for j in range(64):
            values[2 + 64 * w + j] = sum(((v >> j) & 1) << k for k, v in enumerate(samples))
    depth = array('I', [0]) * n
    counts = Counter()
    for node in range(INPUT_END, n):
        if not live[node]:
            continue
        a, b = circuit.left[node], circuit.right[node]
        op = circuit.op[node]
        counts[op] += 1
        depth[node] = max(depth[a], depth[b]) + (op == 2)
        values[node] = values[a] ^ values[b] if op == 1 else values[a] & values[b]
    digests = []
    for k, seed in enumerate(seeds):
        digest = b''.join(sum(((values[node] >> k) & 1) << j for j, node in enumerate(w)).to_bytes(8, 'big') for w in output)
        assert digest == hmac.digest(b'Bitcoin seed', seed, 'sha512'), (mode, k)
        digests.append(digest)
    return {'and_gates': counts[2], 'xor_gates': counts[1],
            'and_depth': max(depth[node] for w in output for node in w),
            'outputs_sha256': hashlib.sha256(b''.join(digests)).hexdigest()}


def repository_replay():
    # Earlier release scripts may update their draft. Run the historical entry point on a copy.
    with tempfile.TemporaryDirectory() as folder:
        scratch = Path(folder)
        for directory in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / directory, scratch / directory)
        run = subprocess.run([sys.executable, '-B', str(PRIOR)], cwd=scratch, text=True,
                             stdout=subprocess.PIPE, check=True, timeout=300)
    decoder = json.JSONDecoder()
    for i, char in enumerate(run.stdout):
        if char != '{':
            continue
        try:
            obj, _ = decoder.raw_decode(run.stdout[i:])
        except ValueError:
            continue
        if isinstance(obj, dict) and 'repository_replay' in obj:
            assert obj['status'] == 'PASS'
            replay = obj['repository_replay']
            assert replay['lms_wire_bytes'] == {'39_spread': 49558, '40_spread': 50776, '41_spread': 51994,
                                                '44_adjacent': 49568, '45_adjacent': 50722, '46_adjacent': 51812}
            scope = replay['sitoshi_key_scope']
            assert scope['admitted_key_counts_for_distinct_digests'] == [16]
            assert scope['atomic_ledger_transition'] == 'proved'
            assert obj['public_pdf_sha256']['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
            return replay
    raise RuntimeError('Turn 1002 replay produced no matching receipt')


def archive(rows, number):
    ripple, prefix = rows['ripple'], rows['prefix']
    heading = '= Boolean circuit cost of the BIP-32 master HMAC'
    body = (f'{heading}\n\nFor a 64-byte seed, the BIP-32 master calculation produces a 32-byte secret key candidate and a 32-byte chain code. The public HMAC key is `Bitcoin seed`. Precomputing both public pad states leaves two seed-dependent SHA-512 compressions. Both circuits matched Python HMAC on all 512 output bits for each of {number} synthetic seeds. Z3 proved each adder equivalent to addition modulo $2^64$ for every input pair.\n\n'
            f'The ripple-carry circuit used {ripple["and_gates"]:,} AND gates and {ripple["xor_gates"]:,} XOR gates. Its longest dependency path crossed {ripple["and_depth"]:,} AND layers. The Brent–Kung prefix circuit used {prefix["and_gates"]:,} AND gates and {prefix["xor_gates"]:,} XOR gates across {prefix["and_depth"]:,} AND layers. The counts include gates reachable from either output half after constant folding. XOR contributes zero to the reported AND depth.\n\n'
            'These counts describe the seed-to-master HMAC component. A recovery proof also needs scalar validity, the wallet derivation path and a binding to the Bitcoin output. Proof bytes, verifier time and physical circuit latency remain unmeasured here.\n')
    path = ROOT / DRAFT
    dir_fd = os.open(path.parent, os.O_RDONLY)
    try:
        fcntl.flock(dir_fd, fcntl.LOCK_EX)
        original = path.read_bytes()
        if heading.encode() in original:
            assert body.encode() in original, 'Existing archival section differs from replay'
            candidate = original
        else:
            candidate = original.rstrip() + b'\n\n' + body.encode()
        with tempfile.TemporaryDirectory(dir=path.parent) as temp:
            with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as source:
                name = Path(source.name)
            try:
                name.write_bytes(candidate)
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(name), str(Path(temp) / 'draft.pdf')],
                               cwd=ROOT, check=True, timeout=180)
                assert path.read_bytes() == original, 'Draft changed during compilation'
                if candidate != original:
                    os.chmod(name, stat.S_IMODE(path.stat().st_mode))
                    os.replace(name, path)
            finally:
                name.unlink(missing_ok=True)
    finally:
        os.close(dir_fd)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    options = parser.parse_args()
    proofs = prove_adders()
    seeds = [bytes(64), bytes([255]) * 64, bytes(range(64)), bytes(reversed(range(64)))]
    seeds.extend(hashlib.sha512(b'Sitoshi master circuit fixture' + bytes([i])).digest() for i in range(28))
    assert len(set(seeds)) == 32
    rows = {mode: evaluate(mode, seeds) for mode in ('ripple', 'prefix')}
    assert rows['ripple']['outputs_sha256'] == rows['prefix']['outputs_sha256']
    assert rows['prefix']['and_depth'] < rows['ripple']['and_depth']
    replay = repository_replay()
    if options.archive:
        archive(rows, len(seeds))
    print(json.dumps({'status': 'PASS', 'archival_draft_typeset': options.archive, 'z3': proofs,
                      'synthetic_seeds': len(seeds), 'circuits': rows, 'repository_replay': replay,
                      'and_layers_saved': rows['ripple']['and_depth'] - rows['prefix']['and_depth'],
                      'additional_and_gates': rows['prefix']['and_gates'] - rows['ripple']['and_gates'],
                      'scope': 'Fixed-length BIP-32 master HMAC. Structural AND depth with free XOR and fanout. No serialized proof or timing measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
