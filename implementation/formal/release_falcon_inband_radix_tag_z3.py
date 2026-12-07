'''Check an in-band format tag for a length-delimited Falcon public-key relay field.'''
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
Q = 12289
N = 512
WIDTHS = (2, 2, 0, 2, 1, 1, 2, 2, 0)
TAG = 1
TAG_SHIFT = 14
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def schedule():
    count, base = N, Q
    rows = []
    for width in WIDTHS:
        count //= 2
        scale = 256 ** width
        parent_base = (base * base + scale - 1) // scale
        rows.append((count, base, width, scale, parent_base))
        base = parent_base
    return rows


ROWS = schedule()
PREFIX = sum(count * width for count, _, width, _, _ in ROWS)
ROOT_BASE = ROWS[-1][-1]
SIZE = PREFIX + 2


def unsat(name, constraints):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    result = solver.check()
    require(result == z3.unsat, f'{name}: {result}')


def formal():
    require((PREFIX, ROOT_BASE, SIZE) == (868, 14161, 870), 'radix layout')
    # Domain is every syntactically valid vector over Z_q, including vectors
    # that were never emitted by Falcon key generation.
    require(256 ** (SIZE - 1) < Q ** N <= 256 ** SIZE, 'whole-byte capacity')
    for i, (_, base, _, scale, parent_base) in enumerate(ROWS):
        a, b = z3.Ints(f'a_{i} b_{i}')
        value = a + base * b
        parent, low = value / scale, value % scale
        rebuilt = parent * scale + low
        unsat(f'radix level {i}', [a >= 0, a < base, b >= 0, b < base,
              z3.Or(parent < 0, parent >= parent_base, value >= 2**32,
                    rebuilt % base != a, rebuilt / base != b)])
    root, tag = z3.Ints('root tag')
    word = root + tag * (1 << TAG_SHIFT)
    unsat('root and tag', [root >= 0, root < ROOT_BASE, tag >= 0, tag < 4,
          z3.Or(word >= 65536, word % (1 << TAG_SHIFT) != root,
                word / (1 << TAG_SHIFT) != tag)])
    # Exact decimal inputs from the archived R6.6-Z Core-host calculation.
    den = 3768060
    num = 1628 * (den + 4307)
    charge = z3.Int('falcon_charge')
    require((num + den - 1) // den == 1630, 'Falcon ceiling positive control')
    unsat('R6.6-Z ceiling', [(charge - 1) * den < num, num <= charge * den, charge != 1630])


def stock_bytes(values):
    if len(values) != N or any(x < 0 or x >= Q for x in values):
        raise ValueError('stock coefficient domain')
    packed = 0
    for x in values:
        packed = (packed << 14) | x
    return bytes([9]) + packed.to_bytes(896, 'big')


def encode(pk):
    if len(pk) != 897 or pk[0] != 9:
        raise ValueError('stock key framing')
    packed = int.from_bytes(pk[1:], 'big')
    values = [(packed >> (14 * i)) & 16383 for i in reversed(range(N))]
    if any(x >= Q for x in values):
        raise ValueError('stock coefficient domain')
    wire = bytearray()
    for _, base, width, scale, _ in ROWS:
        parents = []
        for a, b in zip(values[::2], values[1::2]):
            parent, low = divmod(a + base * b, scale)
            wire.extend(low.to_bytes(width, 'little'))
            parents.append(parent)
        values = parents
    wire.extend((values[0] | (TAG << TAG_SHIFT)).to_bytes(2, 'little'))
    return bytes(wire)


def decode(wire):
    if len(wire) != SIZE:
        raise ValueError('field length')
    word = int.from_bytes(wire[-2:], 'little')
    root = word & ((1 << TAG_SHIFT) - 1)
    if word >> TAG_SHIFT != TAG or root >= ROOT_BASE:
        raise ValueError('tag or unused root')
    values, end = [root], PREFIX
    for count, base, width, scale, _ in reversed(ROWS):
        start = end - count * width
        children = []
        for i, parent in enumerate(values):
            offset = start + i * width
            low = int.from_bytes(wire[offset:offset + width], 'little')
            right, left = divmod(parent * scale + low, base)
            if right >= base:
                raise ValueError('unused inner rank')
            children.extend((left, right))
        values, end = children, start
    require(end == 0, 'unconsumed prefix')
    return stock_bytes(values)


def rejects(fn, data):
    try:
        fn(data)
    except ValueError:
        return True
    return False


def panel():
    for values in ([0] * N, [Q - 1] * N, [0, Q - 1] * (N // 2)):
        pk = stock_bytes(values)
        require(decode(encode(pk)) == pk, 'boundary vector')
    wire = encode(stock_bytes([0] * N))
    bad_words = [tag << TAG_SHIFT for tag in (0, 2, 3)]
    bad_words.extend((TAG << TAG_SHIFT) | r for r in (ROOT_BASE, 16383))
    bad_fields = [wire[:-1], wire + bytes(1)]
    bad_fields.extend(wire[:-2] + w.to_bytes(2, 'little') for w in bad_words)
    # The first radix pair has base q. Inject exactly q^2 at that pair
    # while representing its parent faithfully at all higher levels.
    unused = Q * Q
    parent, low = divmod(unused, ROWS[0][3])
    require(parent < ROWS[0][-1], 'reachable partial parent')
    levels = [parent] + [0] * (ROWS[0][0] - 1)
    bad_inner = bytearray(low.to_bytes(2, 'little') + bytes(2 * (len(levels) - 1)))
    for _, base, width, scale, _ in ROWS[1:]:
        parents = []
        for left, right in zip(levels[::2], levels[1::2]):
            hi, lo = divmod(left + base * right, scale)
            bad_inner.extend(lo.to_bytes(width, 'little'))
            parents.append(hi)
        levels = parents
    bad_inner.extend(((TAG << TAG_SHIFT) | levels[0]).to_bytes(2, 'little'))
    try:
        decode(bad_inner)
    except ValueError as exc:
        require(str(exc) == 'unused inner rank', 'wrong inner-rank rejection')
    else:
        raise RuntimeError('unused inner rank accepted')
    require(all(rejects(decode, item) for item in bad_fields), 'invalid framing accepted')
    require(rejects(encode, bytes([9]) + bytes([255]) * 896), 'invalid stock key accepted')
    seen = set()
    for i in range(64):
        digest = hashlib.sha256(b'Sitoshi/FalconRelay/tag/1' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature('Falcon-padded-512') as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(digest)
        record = encode(pk)
        restored = decode(record)
        require(len(record) == SIZE and restored == pk and encode(restored) == record, 'exact key replay')
        changed = bytes([digest[0] ^ 1]) + digest[1:]
        with oqs.Signature('Falcon-padded-512') as verifier:
            require(verifier.verify(digest, sig, restored), 'stock verification')
            require(not verifier.verify(changed, sig, restored), 'changed digest accepted')
        seen.add(pk)
    require(len(seen) == 64, 'distinct enrollments')
    return {'distinct_keys': len(seen), 'stock_signature_accepts': 64, 'changed_digest_rejections': 64,
            'invalid_field_rejections': len(bad_fields) + 1, 'boundary_vectors': 3}


SECTION = '''
// release-editor-falcon-inband-radix-v1
= Falcon relay framing and the R6.6 freeze

Turn 2567 measured 871 bytes for a framed relay copy of an 897-byte Falcon public key. The independent relay codec tested here uses 868 bytes of radix digits and a two-byte final word. The root has 14,161 possible ranks. The high two bits of that word hold a format tag, bringing the complete field to 870 bytes. The surrounding relay message must identify the field boundary. Tag value 1 identifies this codec. The decoder rejects the other three values and unused ranks. Every syntactically valid 512-coefficient vector has a representation. A fixed 869-byte field has fewer values than that domain.

On the Core pod, 64 fresh enrollments recovered the exact stock public key. Stock Falcon accepted all 64 signatures over the synthetic digests and rejected all 64 changed digests. These byte counts describe public-key relay. Bitcoin witness reconstruction uses the full stock key.

Turn 2571 passed all 14 R6.6-Z freeze checks. The Falcon rule requires a 666-byte signature with header `0x39`, successful stock padded verification and a magnitude of at most 2,047 for each decoded signature coefficient. Turn 2570 replayed 397 vectors, including 32 that isolate that cap. The frozen Core-host charges are 1,630 WU for Falcon, 1,817 WU for FE-1, 3,920 WU for ML-DSA and 28,108 WU for SLH-DSA.

Turn 2565 excluded T-005 shards 10 through 16 under its linear check-cost model. Turn 2569 separately corroborated the Falcon result under its archived timing envelope. The R6.6-Z freeze required the H2, RT-G2.1 and T1 pass tokens. RT-V2.2 supplied corroboration. The R6.5 hardware veto still requires physical arm64, Apple M and riscv64 reports in the `sit-z9-report/1` format.
'''


def archive():
    spec = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    old = spec.read_bytes()
    addition = SECTION.encode('utf-8')
    if addition in old:
        return 'already present'
    require(b'// release-editor-falcon-inband-radix-v1' not in old, 'existing archive entry differs')
    with tempfile.NamedTemporaryFile(dir=spec.parent, suffix='.typ', delete=False) as tmp:
        candidate = Path(tmp.name)
    try:
        candidate.write_bytes(old + addition)
        with tempfile.TemporaryDirectory() as work:
            pdf = Path(work) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=180)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compile')
        shutil.copymode(spec, candidate)
        require(spec.read_bytes() == old, 'archive changed during verification')
        os.replace(candidate, spec)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    formal()
    result = panel()
    releases = ROOT / 'specs/releases'
    public = releases / 'Sitoshi-PQ-BTC-v1.3.pdf'
    digest = hashlib.sha256(public.read_bytes()).hexdigest()
    require(digest == PUBLIC_SHA, 'public v1.3 SHA-256')
    manifest = (releases / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    require(any(digest in line.lower() and public.name in line for line in manifest.splitlines()), 'v1.3 manifest entry')
    result.update(stock_key_B=897, prior_layout_with_separate_tag_B=PREFIX + 2 + 1,
                  complete_field_B=SIZE, root_ranks=ROOT_BASE, radix_levels=len(ROWS), public_v13_sha256=digest)
    if args.archive:
        result['archival_draft'] = archive()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
