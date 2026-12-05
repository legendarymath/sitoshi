"""Compare balanced binary sums and carry-save sums in the fixed BIP-32 master HMAC.

Run from a repository checkout with Python 3, z3-solver and typst on PATH.
Use --archive to typeset and install the checked editorial section.
"""
import argparse
import hashlib
import hmac
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MASK = (1 << 64) - 1
LANES = 32
ONES = (1 << LANES) - 1
ZERO = (0, -1)
ONE = (ONES, -1)


def require(condition, label):
    if not condition:
        raise RuntimeError(label)


def cube_root(n):
    lo, hi = 0, 1 << ((n.bit_length() + 2) // 3)
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return hi if hi ** 3 <= n else lo


def constants():
    primes = []
    n = 2
    while len(primes) < 80:
        if all(n % p for p in primes if p * p <= n):
            primes.append(n)
        n += 1
    return ([math.isqrt(p << 128) & MASK for p in primes[:8]],
            [cube_root(p << 192) & MASK for p in primes])


def word(n):
    return tuple(ONE if (n >> i) & 1 else ZERO for i in range(64))


def public_words(data):
    require(len(data) % 8 == 0, 'unaligned public input')
    return [word(int.from_bytes(data[i:i + 8], 'big')) for i in range(0, len(data), 8)]


def secret_words(seeds):
    result = []
    for start in range(0, 64, 8):
        values = [int.from_bytes(seed[start:start + 8], 'big') for seed in seeds]
        result.append(tuple((sum(((v >> i) & 1) << lane for lane, v in enumerate(values)), 0)
                            for i in range(64)))
    return result


def xor(a, b):
    return a[0] ^ b[0], max(a[1], b[1])


def rotate(x, k):
    return x[k:] + x[:k]


def sigma(x, a, b, c, shift=False):
    last = x[c:] + (ZERO,) * c if shift else rotate(x, c)
    return tuple(xor(xor(p, q), r) for p, q, r in zip(rotate(x, a), rotate(x, b), last))


class Circuit:
    def __init__(self, mode):
        self.mode = mode
        self.gates = 0

    def and_bit(self, a, b):
        if a[1] == -1:
            return b if a[0] else ZERO
        if b[1] == -1:
            return a if b[0] else ZERO
        self.gates += 1
        return a[0] & b[0], 1 + max(a[1], b[1])

    def majority(self, a, b, c):
        return xor(a, self.and_bit(xor(a, b), xor(a, c)))

    def add(self, a, b):
        carry = ZERO
        result = []
        for i, (x, y) in enumerate(zip(a, b)):
            parity = xor(x, y)
            result.append(xor(parity, carry))
            if i < 63:
                carry = xor(x, self.and_bit(parity, xor(x, carry)))
        return tuple(result)

    def compress_three(self, a, b, c):
        triples = list(zip(a, b, c))
        parity = tuple(xor(xor(x, y), z) for x, y, z in triples)
        shifted = (ZERO,) + tuple(self.majority(x, y, z) for x, y, z in triples[:-1])
        return parity, shifted

    def total(self, *terms):
        terms = list(terms)
        while len(terms) > 2:
            if self.mode == 'carry_save':
                parity, carry = self.compress_three(*terms[:3])
                terms = terms[3:] + [parity, carry]
            else:
                pairs = [self.add(terms[i], terms[i + 1]) for i in range(0, len(terms) - 1, 2)]
                terms = pairs + (terms[-1:] if len(terms) % 2 else [])
        return self.add(*terms)

    def block(self, initial, words, keys):
        w = list(words)
        require(len(w) == 16, 'SHA-512 block length')
        for i in range(16, 80):
            w.append(self.total(sigma(w[i - 2], 19, 61, 6, True), w[i - 7],
                                sigma(w[i - 15], 1, 8, 7, True), w[i - 16]))
        a, b, c, d, e, f, g, h = initial
        for key, wi in zip(keys, w):
            choose = tuple(xor(z, self.and_bit(x, xor(y, z))) for x, y, z in zip(e, f, g))
            maj = tuple(self.majority(x, y, z) for x, y, z in zip(a, b, c))
            t1 = self.total(h, sigma(e, 14, 18, 41), choose, key, wi)
            t2 = self.add(sigma(a, 28, 34, 39), maj)
            a, b, c, d, e, f, g, h = self.add(t1, t2), a, b, c, self.add(d, t1), e, f, g
        return [self.add(x, y) for x, y in zip(initial, (a, b, c, d, e, f, g, h))]


def measure(mode, seeds, expected):
    circuit = Circuit(mode)
    iv, keys = constants()
    iv, keys = list(map(word, iv)), list(map(word, keys))
    key = b'Bitcoin seed'.ljust(128, b'\0')
    inner = circuit.block(iv, public_words(bytes(x ^ 0x36 for x in key)), keys)
    outer = circuit.block(iv, public_words(bytes(x ^ 0x5c for x in key)), keys)
    require(circuit.gates == 0, 'public HMAC pad states must constant-fold')
    suffix = public_words(b'\x80' + bytes(47) + (192 * 8).to_bytes(16, 'big'))
    hashed = circuit.block(inner, secret_words(seeds) + suffix, keys)
    digest = circuit.block(outer, hashed + suffix, keys)
    for lane, reference in enumerate(expected):
        actual = b''.join(sum(((wire[0] >> lane) & 1) << i for i, wire in enumerate(w)).to_bytes(8, 'big') for w in digest)
        require(actual == reference, f'{mode} HMAC mismatch on seed {lane}')
    return {'and_gates': circuit.gates, 'and_depth': max(bit[1] for w in digest for bit in w)}


def compressor_certificate():
    # Each column contributes x+y+z = parity+2*majority. Multiplying each
    # identity by its column weight and reducing mod 2^64 discards carry 64.
    a, b, c = z3.BitVecs('a b c', 1)
    parity = a ^ b ^ c
    carry = a ^ ((a ^ b) & (a ^ c))
    extend = lambda v: z3.ZeroExt(1, v)
    total = extend(a) + extend(b) + extend(c)
    queries = {'wrong_column_sum': (total != extend(parity) + (extend(carry) << 1), z3.unsat),
               'unshifted_carry_control': (total != extend(parity) + extend(carry), z3.sat)}
    result = {}
    for name, (query, expected) in queries.items():
        solver = z3.Solver()
        solver.add(query)
        status = solver.check()
        require(status == expected, name)
        result[name] = str(status)
    return result


def replay():
    # Older release scripts may typeset their archival section. Give the
    # unmodified Turn 1007 driver a private copy of its repository inputs.
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for name in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / name, work / name, ignore=shutil.ignore_patterns('__pycache__', 'target', '.venv'))
        driver = work / 'implementation/formal/release_bip32_master_circuit_depth_z3.py'
        run = subprocess.run([sys.executable, str(driver)], cwd=work, text=True, capture_output=True, timeout=600)
        require(run.returncode == 0, 'Turn 1007 replay failed: ' + (run.stdout + run.stderr)[-2500:])
        decoder = json.JSONDecoder()
        receipt = None
        for start in re.finditer(r'\{', run.stdout):
            try:
                item, _ = decoder.raw_decode(run.stdout[start.start():])
            except ValueError:
                continue
            if isinstance(item, dict) and 'repository_replay' in item and 'circuits' in item:
                receipt = item
                break
        require(receipt is not None and receipt.get('status') == 'PASS', 'missing Turn 1007 receipt')
        for name, gates, depth in [('ripple', 111486, 6540), ('prefix', 336039, 5800)]:
            observed = receipt['circuits'][name]
            require((observed['and_gates'], observed['and_depth']) == (gates, depth), name + ' replay drift')
        baseline = receipt['repository_replay']
        require(baseline['lms_wire_bytes'] == {'39_spread': 49558, '40_spread': 50776, '41_spread': 51994,
                '44_adjacent': 49568, '45_adjacent': 50722, '46_adjacent': 51812}, 'LMS wire replay drift')
        scope = baseline['sitoshi_key_scope']
        require(scope['admitted_key_counts_for_distinct_digests'] == [16] and scope['inputs'] == 16
                and scope['atomic_ledger_transition'] == 'proved' and scope['cached_digest_control'] == 'passed', 'SIT-BIP-0002 replay drift')
        return baseline


def public_hashes():
    folder = ROOT / 'specs/releases'
    records = {}
    for line in (folder / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        filename = re.search(r'Sitoshi-PQ-BTC-v[0-9.]+\.pdf', line)
        digest = re.search(r'\b[0-9a-fA-F]{64}\b', line)
        require(filename and digest, 'unexpected manifest row')
        name = filename.group()
        require(name not in records, 'duplicate release manifest entry')
        actual = hashlib.sha256((folder / name).read_bytes()).hexdigest()
        require(actual == digest.group().lower(), name + ' digest mismatch')
        records[name] = actual
    require(set(records) == {p.name for p in folder.glob('Sitoshi-PQ-BTC-v*.pdf')}, 'incomplete public manifest')
    require(records.get('Sitoshi-PQ-BTC-v0.7.pdf') == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'public v0.7 drift')
    return records


def archive(results):
    binary, csa = results['balanced_binary'], results['carry_save']
    begin = '// BEGIN release_bip32_sha512_carry_save_z3'
    end = '// END release_bip32_sha512_carry_save_z3'
    section = '\n'.join([begin, '= Carry propagation in the BIP-32 master HMAC', '',
        'The comparison uses a 64-byte private seed, the public Bitcoin seed HMAC key, and the full 512-bit output. Both circuits produced the reference HMAC for all 32 deterministic seeds. They use the same ripple adder and differ in how they sum the four message-schedule terms and five round terms.', '',
        f"Balanced binary sums used {binary['and_gates']:,} AND gates with {binary['and_depth']:,} sequential AND layers. Carry-save sums used {csa['and_gates']:,} AND gates with {csa['and_depth']:,} layers. The count folds public constants, treats XOR and fanout as free, and follows the explicit wiring in the reference script. Z3 checked the full-adder column identity. Summing that identity across columns gives the word identity modulo two to the power of 64.", '',
        'The separate native proof from Turn 1003 disclosed the master chain code. Its packed-carry encoding occupied 3,307,788 bytes and took a median 86.652 ms to verify across three fresh processes on one logical CPU. The parallel-prefix encoding occupied 32,601,228 bytes and took 312.622 ms. Proof size and verifier time for the carry-save circuit remain unmeasured. Binding the proved derivation to a particular Bitcoin output remains open.', end])
    original = DRAFT.read_bytes()
    raw = original.decode('utf-8')
    eol = '\r\n' if '\r\n' in raw else '\n'
    section = section.replace('\n', eol)
    require(raw.count(begin) == raw.count(end) and raw.count(begin) <= 1, 'damaged editorial markers')
    if begin in raw:
        left, body = raw.split(begin, 1)
        require(end in body, 'editorial markers out of order')
        updated = left + section + body.split(end, 1)[1]
    else:
        updated = raw + eol + eol + section + eol
    path = None
    try:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            path = Path(f.name)
            f.write(updated.encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'missing compiled archival proof')
        require(DRAFT.read_bytes() == original, 'archival draft changed during build')
        if updated != raw:
            shutil.copymode(DRAFT, path)
            os.replace(path, DRAFT)
    finally:
        if path is not None:
            path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    seeds = [hashlib.sha512(b'Sitoshi/BIP32/carry-save/' + i.to_bytes(2, 'big')).digest() for i in range(LANES)]
    expected = [hmac.digest(b'Bitcoin seed', seed, 'sha512') for seed in seeds]
    certificate = compressor_certificate()
    results = {mode: measure(mode, seeds, expected) for mode in ('balanced_binary', 'carry_save')}
    previous = replay()
    hashes = public_hashes()
    if args.archive:
        archive(results)
    print(json.dumps({'status': 'PASS', 'circuits': results, 'z3': certificate, 'reference_outputs_sha256':
          hashlib.sha256(b''.join(expected)).hexdigest(), 'synthetic_seeds': LANES,
          'turn_1007_counts_reproduced': True, 'repository_replay': previous, 'public_pdf_sha256': hashes,
          'archive_typeset': args.archive, 'scope': 'Structural circuit costs for the fixed-length master HMAC. No carry-save proof bytes or verifier timings measured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
