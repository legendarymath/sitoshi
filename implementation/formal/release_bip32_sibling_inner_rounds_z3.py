"""Verify shared SHA-512 work for BIP32 siblings in the SIT-BIP-0501 relation."""
import argparse
from collections import Counter
import hashlib
import hmac
import json
from math import isqrt
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
MASK = (1 << 64) - 1
MARKER = '// release-bip32-sibling-inner-rounds-v1'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def cube_root(n):
    low, high = 0, 1 << ((n.bit_length() + 2) // 3)
    while high - low > 1:
        mid = (low + high) // 2
        if mid ** 3 <= n:
            low = mid
        else:
            high = mid
    return low


# Derive the SHA-512 constants with integer arithmetic once, outside the panels.
primes = []
for candidate in range(2, 410):
    if all(candidate % d for d in range(2, isqrt(candidate) + 1)):
        primes.append(candidate)
IV = tuple(isqrt(p << 128) & MASK for p in primes[:8])
K = tuple(cube_root(p << 192) & MASK for p in primes[:80])


def word(x):
    return x & MASK if isinstance(x, int) else x


def rotate(x, n):
    if isinstance(x, int):
        return ((x >> n) | (x << (64 - n))) & MASK
    return z3.RotateRight(x, n)


def shift(x, n):
    return x >> n if isinstance(x, int) else z3.LShR(x, n)


def extend(words, length, counts):
    while len(words) < length:
        a, b = words[-15], words[-2]
        small0 = rotate(a, 1) ^ rotate(a, 8) ^ shift(a, 7)
        small1 = rotate(b, 19) ^ rotate(b, 61) ^ shift(b, 6)
        words.append(word(words[-16] + small0 + words[-7] + small1))
        counts['expanded_words'] += 1


def rounds(state, words, start, stop, counts):
    a, b, c, d, e, f, g, h = state
    for t in range(start, stop):
        upper = rotate(e, 14) ^ rotate(e, 18) ^ rotate(e, 41)
        lower = rotate(a, 28) ^ rotate(a, 34) ^ rotate(a, 39)
        choose = (e & f) ^ (~e & g)
        majority = (a & b) ^ (a & c) ^ (b & c)
        first = word(h + upper + choose + K[t] + words[t])
        second = word(lower + majority)
        a, b, c, d, e, f, g, h = word(first + second), a, b, c, word(d + first), e, f, g
        counts['rounds'] += 1
    return (a, b, c, d, e, f, g, h)


def sibling_cache(iv, template, counts):
    words = list(template)
    extend(words, 19, counts)
    return rounds(iv, words, 0, 4, counts), tuple(words[16:19])


def compress(iv, initial_words, counts, cache=None):
    words = list(initial_words)
    if cache is None:
        state, start = iv, 0
    else:
        state, extra = cache
        words.extend(extra)
        start = 4
    extend(words, 80, counts)
    end = rounds(state, words, start, 80, counts)
    return tuple(word(x + y) for x, y in zip(iv, end))


def unpack(block):
    return struct.unpack('>16Q', block)


def payload_words(payload):
    require(len(payload) in (37, 64), 'unexpected BIP32 HMAC payload width')
    bits = (128 + len(payload)) * 8
    return unpack(payload + b'\x80' + bytes(111 - len(payload)) + bits.to_bytes(16, 'big'))


def pad_state(key, pad, counts):
    require(len(key) == 32, 'BIP32 chain code width')
    return compress(IV, unpack(bytes(b ^ pad for b in key.ljust(128, b'\0'))), counts)


def derive_panel(key, prefix, indices, shared):
    counts = Counter()
    inner = pad_state(key, 0x36, counts)
    outer = pad_state(key, 0x5c, counts)
    cache = None
    if shared:
        cache = sibling_cache(inner, payload_words(prefix + bytes(4)), counts)
    outputs = []
    for index in indices:
        message = prefix + index.to_bytes(4, 'big')
        digest = struct.pack('>8Q', *compress(inner, payload_words(message), counts, cache))
        result = struct.pack('>8Q', *compress(outer, payload_words(digest), counts))
        require(hmac.compare_digest(result, hmac.digest(key, message, 'sha512')), 'stock HMAC mismatch')
        outputs.append(result)
    return outputs, counts


def unsat(label, *conditions):
    solver = z3.Solver()
    solver.set(timeout=20000)
    solver.add(*conditions)
    actual = solver.check()
    require(actual == z3.unsat, f'{label}: {actual}')
    return label


def symbolic_checks():
    iv = tuple(z3.BitVec(f'pad_state_{i}', 64) for i in range(8))
    prefix = [z3.BitVec(f'prefix_{i}', 64) for i in range(4)]
    last = z3.BitVec('last_prefix_byte', 8)
    index, other = z3.BitVecs('index other_index', 32)

    def block(i):
        mixed = z3.Concat(last, i, z3.BitVecVal(0x800000, 24))
        return prefix + [mixed] + [0] * 10 + [165 * 8]

    counts = Counter()
    left, right = block(index), block(other)
    cache = sibling_cache(iv, right, counts)
    control = compress(iv, left, counts)
    reused = compress(iv, left, counts, cache)
    equality = unsat('same complete inner digest with any sibling as cache source', z3.Or(*[a != b for a, b in zip(control, reused)]))
    # Immediately before round 4 the two states coincide. Its updated e limb
    # adds W[4] to a common term modulo 2^64. A distinct index changes that limb.
    common = z3.BitVec('common_round4_e_term', 64)
    boundary = unsat('distinct indices diverge at round 4', index != other, common + left[4] == common + right[4])
    return [equality, boundary]


def panels():
    # The compressed public point and private scalar below are the pair for k=1.
    public = bytes.fromhex('0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
    private = b'\0' + (1).to_bytes(32, 'big')
    key = hashlib.sha256(b'Sitoshi public sibling HMAC fixture').digest()
    rows = []
    for mode, prefix, flag in [('normal', public, 0), ('hardened', private, 1 << 31)]:
        for n in (1, 16, 64):
            # Start near the upper boundary so the panels also cover a byte carry.
            low = [0x7fffffff] if n == 1 else [0x7fffffff] + list(range(255, 255 + n - 1))
            indices = [flag | i for i in low]
            full, baseline = derive_panel(key, prefix, indices, False)
            fast, shared = derive_panel(key, prefix, indices, True)
            require(full == fast and len(set(full)) == n, 'ordered sibling panel mismatch')
            delta = {name: baseline[name] - shared[name] for name in ('rounds', 'expanded_words')}
            require(delta == {'rounds': 4 * (n - 1), 'expanded_words': 3 * (n - 1)}, 'operation delta mismatch')
            rows.append(dict(mode=mode, siblings=n, control=dict(baseline), shared=dict(shared), saved=delta))
    return rows


def replay_bip84():
    script = ROOT / 'specs/drafts/sit_bip_0501_private_bip84_output_batch.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, capture_output=True, text=True, timeout=120)
    require(run.returncode == 0, 'T2719 replay failed: ' + run.stderr[-1200:])
    decoder = json.JSONDecoder()
    report = None
    for match in re.finditer(r'(?m)^\s*\{', run.stdout):
        try:
            item, _ = decoder.raw_decode(run.stdout[match.end() - 1:])
        except ValueError:
            continue
        if isinstance(item, dict) and item.get('status') == 'verified':
            report = item
            break
    require(report is not None, 'missing verified T2719 report')

    def nodes(value):
        if isinstance(value, dict):
            yield value
            for child in value.values():
                yield from nodes(child)
        elif isinstance(value, list):
            for child in value:
                yield from nodes(child)

    for row in nodes(report):
        if 'distinct_accounts' not in row.values() or 'schedules' not in row:
            continue
        schedules = row['schedules']
        totals = [schedules[k]['total_compressions'] for k in ('independent_paths', 'shared_prefixes', 'shared_prefixes_and_pads')]
        if totals == [1536, 780, 654]:
            require(report.get('reference_vector') == 'BIP84 first receiving script', 'missing reference vector')
            return totals
    raise ValueError('T2719 distinct-account benchmark did not reproduce')


def public_hashes():
    releases = ROOT / 'specs/releases'
    lines = (releases / 'SHA256SUMS.txt').read_text().splitlines()
    files = {p.name: p for p in releases.glob('Sitoshi-PQ-BTC-v*.pdf')}
    manifest = {}
    for line in lines:
        name = re.search(r'Sitoshi-PQ-BTC-v[0-9]+(?:\.[0-9]+)+\.pdf\b', line)
        if name:
            digest = re.findall(r'(?i)\b[0-9a-f]{64}\b', line)
            require(len(digest) == 1 and name[0] not in manifest, 'invalid release manifest entry')
            manifest[name[0]] = digest[0].lower()
    require(files.keys() == manifest.keys() and 'Sitoshi-PQ-BTC-v1.3.pdf' in files, 'release inventory mismatch')
    for name, path in files.items():
        require(hashlib.sha256(path.read_bytes()).hexdigest() == manifest[name], 'digest mismatch: ' + name)
    return len(files)


def archive(rows, totals):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    table = []
    for row in rows:
        if row['mode'] == 'normal':
            table.append('  [{siblings}], [{control[rounds]}], [{shared[rounds]}], [{saved[expanded_words]}],'.format(**row))
    section = '\n'.join([MARKER, '= Shared SHA-512 rounds in BIP32 recovery', '',
        f'The Turn 2719 replay matched the fixed BIP84 receiving script. For 64 distinct accounts, independent derivation evaluated {totals[0]} SHA-512 compressions. Shared paths required {totals[1]}, and retaining the parent HMAC pads reduced this to {totals[2]}.', '',
        'For siblings with the same parent, chain code and derivation mode, the 33-byte prefix is identical. The four-byte index enters message word 4. Each sibling can reuse the state after rounds 0 through 3 and expanded words 16 through 18. Z3 checked equality of the full inner digest for arbitrary pad state, prefix and indices. Distinct indices produce distinct values in the updated e register at round 4.', '',
        '#table(columns: 4, table.header([Siblings], [Control rounds], [Shared rounds], [Schedule words saved]),', *table, ')', '',
        'Counts include both HMAC pad blocks once per panel and the inner and outer payload blocks for each child. Hardened and normal panels had the same counts. Every 64-byte result matched the standard-library HMAC. These savings count executed SHA-512 operations. End-to-end zero-knowledge proof size, verifier time and chainstate binding remain open.', ''])
    if MARKER.encode() in original:
        require(section in original.decode('utf-8').replace('\r\n', '\n'), 'existing archive entry differs')
        return 'already archived'
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        pdf = Path(tmp) / 'preview.pdf'
        # Keep the source beside the canonical draft so relative includes resolve.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
            source = Path(f.name)
        try:
            source.write_bytes(original + b'\n\n' + section.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True, timeout=120)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'archival preview missing')
            require(draft.read_bytes() == original, 'draft changed during build')
            os.chmod(source, draft.stat().st_mode & 0o777)
            os.replace(source, draft)
        finally:
            source.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    totals = replay_bip84()
    proofs = symbolic_checks()
    rows = panels()
    hashes = public_hashes()
    archived = archive(rows, totals) if args.archive else 'verification only'
    print(json.dumps(dict(status='verified', T2719_compressions=totals, z3_unsat=proofs, panels=rows, public_PDF_hashes_checked=hashes, archive=archived)))


if __name__ == '__main__':
    main()
