"""Verify a public owner-local query schedule. No wallet secrets or opening oracle.

Run from any directory. --record compiles the archival candidate before replacing
its Typst source. The command never writes a public PDF or changes a vote.
"""
import argparse
import hashlib
import itertools
import json
import math
import os
import shutil
import statistics
import subprocess
import tempfile
import time
from fractions import Fraction
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
N = 1 << 20
OWNERS = 12
PROFILES = (81, 121)
TARGET = Fraction(1, 1 << 128)
TAG = b'Sitoshi/SR1/public-query-panel/v1\x00'
RECORD = '// release-editor: sr1-frozen-query-subset-rank-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def unsat(*terms):
    s = z3.Solver()
    s.add(*terms)
    require(s.check() == z3.unsat, 'Z3 obligation failed: ' + str(s))


def checkpoint(q, owner, prior):
    # In this model the wallet freezes the profile before making its first
    # commitment. prior is the digest of its complete public pre-opening log.
    require(q in PROFILES and len(owner) == len(prior) == 32, 'checkpoint fields')
    return b'\x01' + bytes([q]) + owner + prior


def profile(raw):
    require(len(raw) == 66 and raw[0] == 1 and raw[1] in PROFILES, 'invalid checkpoint')
    return raw[1]


def tv(modulus, width):
    # Exact total variation of a uniform width-byte integer modulo modulus.
    span = 1 << (8 * width)
    r = span % modulus
    return Fraction(r * (modulus - r), modulus * span)


def widths(q):
    m = math.comb(N, q)
    w = 0
    while OWNERS * tv(m, w) >= TARGET:
        w += 1
    # Sparse Fisher-Yates. Sorting contracts distance. Summing the per-draw
    # distances bounds the bias of the whole sample, including adaptive swaps.
    shuffle = 1
    while OWNERS * sum(tv(n, shuffle) for n in range(N - q + 1, N + 1)) >= TARGET:
        shuffle += 1
    return w, shuffle


def prove_width(q, w):
    m = math.comb(N, q)
    for width in (w - 1, w):
        span = 1 << (8 * width)
        r = span % m
        # For any deterministic map from span strings to m subsets, h is
        # the number of subsets with at least floor(span/m)+1 preimages.
        # On that set the excess is >= h*(m-r)/(m*span). On its complement
        # the deficit is >= (m-h)*r/(m*span). Modulo attains equality at h=r.
        h = z3.Int('heavy_subset_count')
        optimum = r * (m - r)
        unsat(h >= 0, h <= m, h * (m - r) < optimum, (m - h) * r < optimum)
        require((OWNERS * tv(m, width) < TARGET) == (width == w), 'width boundary')
    # A shorter input can always be emulated by ignoring trailing bytes.
    # Minimality is for the specified 12-times-single-draw TV certificate.
    residual, left, right = z3.Ints('residual left_binomial adjacent_binomial')
    unsat(left >= 0, right > 0, residual >= left, residual < left + right,
          z3.Or(residual - left < 0, residual - left >= right))


def unrank(n, q, rank):
    require(0 <= rank < math.comb(n, q), 'subset rank outside domain')
    positions = [0] * q
    top = n - 1
    for k in range(q, 0, -1):
        lo, hi = k - 1, top
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if math.comb(mid, k) <= rank:
                lo = mid
            else:
                hi = mid - 1
        positions[k - 1] = lo
        rank -= math.comb(lo, k)
        top = lo - 1
    require(rank == 0, 'unranking residual')
    return tuple(positions)


def rank_of(xs):
    return sum(math.comb(x, k) for k, x in enumerate(xs, 1))


def stream(raw, codec, size):
    return hashlib.shake_256(TAG + codec + raw).digest(size)


def ranked(raw, tables):
    q = profile(raw)
    modulus, width, _ = tables[q]
    entropy = stream(raw, b'R', width)
    return unrank(N, q, int.from_bytes(entropy, 'big') % modulus)


def shuffled(raw, tables):
    # Separate fixture domain for the comparator. A wallet would pin one codec.
    q = profile(raw)
    width = tables[q][2]
    entropy = stream(raw, b'S', q * width)
    swaps = {}
    out = []
    for i in range(q):
        end = N - 1 - i
        word = entropy[i * width:(i + 1) * width]
        j = int.from_bytes(word, 'big') % (end + 1)
        out.append(swaps.get(j, j))
        swaps[j] = swaps.get(end, end)
    return tuple(sorted(out))


def small_exhaustive():
    for n in range(1, 11):
        for q in range(1, n + 1):
            subsets = set(itertools.combinations(range(n), q))
            for r in range(math.comb(n, q)):
                xs = unrank(n, q, r)
                require(xs in subsets and rank_of(xs) == r, 'small subset bijection')
                subsets.remove(xs)
            require(not subsets, 'missing subset')
    for m in range(1, 37):
        counts = [0] * m
        for x in range(256):
            counts[x % m] += 1
        actual = sum(abs(Fraction(c, 256) - Fraction(1, m)) for c in counts) / 2
        require(actual == tv(m, 1), 'residue law')


def fixture(label):
    return hashlib.sha256(label.encode('ascii')).digest()


def panel(q, tables):
    m, width, shuffle_width = tables[q]
    prove_width(q, width)
    rows = []
    for i in range(OWNERS):
        raw = checkpoint(q, fixture('owner/' + str(i)), fixture('public-log/' + str(i)))
        restored = bytes.fromhex(raw.hex())
        expected = {}
        times = {'rank': [], 'shuffle': []}
        methods = [('rank', ranked), ('shuffle', shuffled)]
        for rep in range(6):
            for name, fn in (methods if (i + rep) % 2 == 0 else methods[::-1]):
                start = time.process_time_ns()
                xs = fn(restored, tables)
                ns = time.process_time_ns() - start
                require(len(xs) == q and tuple(sorted(set(xs))) == xs and 0 <= xs[0] <= xs[-1] < N, 'positions')
                if rep == 0:
                    expected[name] = xs
                else:
                    require(xs == expected[name], 'checkpoint replay')
                    times[name].append(ns)
        encoded = int.from_bytes(stream(raw, b'R', width), 'big') % m
        require(rank_of(expected['rank']) == encoded, 'production rank roundtrip')
        rows.append(times)
    def median_ns(name):
        return int(statistics.median(statistics.median(row[name]) for row in rows))
    return {'positions': q, 'rank_xof_B': width, 'shuffle_xof_B': q * shuffle_width,
            'rank_joint_tv_upper': str(OWNERS * tv(m, width)),
            'shuffle_joint_tv_upper': str(OWNERS * sum(tv(n, shuffle_width) for n in range(N - q + 1, N + 1))),
            'rank_cpu_ns': median_ns('rank'), 'shuffle_cpu_ns': median_ns('shuffle'),
            'owners': OWNERS, 'raw_cpu_ns': rows}


def witness_replay():
    sizes = []
    msg = b'Sitoshi public witness framing replay v1'
    for name in ('Falcon-padded-512', 'ML-DSA-44'):
        with oqs.Signature(name) as signer, oqs.Signature(name) as verifier:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
            require(253 <= len(sig) <= 65535, 'three-byte CompactSize required')
            stack = bytes([1, 253]) + len(sig).to_bytes(2, 'little') + sig
            length = int.from_bytes(stack[2:4], 'little')
            require(len(stack) == 4 + length and verifier.verify(msg, stack[4:], pk), 'decoded signature')
            sizes.append(len(stack))
    f, m = sizes
    k = z3.Int('ml_dsa_signers')
    unsat(k >= 5, k <= 64, (64 - k) * f + k * m < 50000)
    pair = [60 * f + 4 * m, 59 * f + 5 * m]
    require(pair == [49896, 51650], 'Turn 1505 framing replay')
    return pair


def release_hashes():
    base = ROOT / 'specs/releases'
    expected = {'Sitoshi-PQ-BTC-v0.%d.pdf' % i for i in range(1, 8)}
    seen = {}
    for line in (base / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        checksum, entry = line.split(maxsplit=1)
        name = Path(entry.lstrip('*')).name
        require(name in expected and name not in seen, 'unexpected release manifest entry')
        digest = hashlib.sha256((base / name).read_bytes()).hexdigest()
        require(checksum.lower() == digest, 'PDF checksum ' + name)
        seen[name] = digest
    require(set(seen) == expected, 'release set changed; review archival gate')
    require(seen['Sitoshi-PQ-BTC-v0.7.pdf'] == 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334', 'v0.7 pin')
    return seen


def archive(rows):
    path = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = path.read_bytes()
    text = original.decode('utf-8')
    if RECORD in text.splitlines():
        return 'already recorded'
    lines = [RECORD, '= Restoring the same public recovery queries', '',
             'Turn 1511 kept the SR1-F27e privacy veto open after testing a wallet snapshot taken after round 3. This experiment addresses query selection for the owner-local profile. Its inputs are a frozen profile, an owner identifier and a digest of the complete public owner transcript before opening. The wallet must bind the profile and codec before committing and preserve the same public transcript on restore.', '',
             'Both fixture samplers always return the requested number of distinct positions. The rank sampler maps one SHAKE256 output to a subset rank. The sparse shuffle draws once per position. Under ideal uniform XOF output for fixed distinct transcripts, the sum of the twelve sampling distances is below two to the power of minus 128. The rank width is the smallest whole-byte width meeting that sum bound.', '']
    for row in rows:
        lines.append('With {positions} positions among 1,048,576, the rank sampler consumed {rank_xof_B} SHAKE256 bytes per owner and the sparse shuffle consumed {shuffle_xof_B}. Median process CPU times were {rank_cpu_ns} ns and {shuffle_cpu_ns} ns respectively, using the median of five warm reads per owner, then the median across twelve owners.'.format(**row))
        lines.append('')
    lines.extend(['These bytes are generated on the verifier. Turn 1501 measured a separate 443,429-byte median Merkle opening for twelve independent schedules in its smallest layout. A complete recovery proof still needs transcript binding, a soundness analysis for adaptive provers and independent privacy review. The public fixture supplies no seed-recovery or cryptographic grinding bound.', '',
                  'The release check independently verified one padded Falcon and one ML-DSA-44 witness and reproduced the Turn 1505 framing boundaries of 49,896 and 51,650 bytes for 64 signers with keys available. It also matched the seven archived PDF digests through v0.7.'])
    with tempfile.NamedTemporaryFile(dir=path.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(original + ('\n\n' + '\n'.join(lines) + '\n').encode('utf-8'))
        with tempfile.TemporaryDirectory() as d:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(d) / 'draft.pdf')], check=True)
        require(path.read_bytes() == original, 'archival source changed during compile')
        shutil.copymode(path, candidate)
        os.replace(candidate, path)
    finally:
        candidate.unlink(missing_ok=True)
    return 'compiled and recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    small_exhaustive()
    tables = {q: (math.comb(N, q), *widths(q)) for q in PROFILES}
    rows = [panel(q, tables) for q in PROFILES]
    report = {'profiles': rows, 'cpu': core, 'z3': z3.get_version_string(),
              'witness_boundary_B': witness_replay(), 'release_sha256': release_hashes()}
    if args.record:
        report['archive'] = archive(rows)
    report['status'] = 'PASS'
    print(json.dumps(report, separators=(',', ':')))


if __name__ == '__main__':
    main()
