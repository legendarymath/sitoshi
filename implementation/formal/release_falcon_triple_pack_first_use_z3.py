"""Check a fixed-width Falcon public-key codec on the Turn 1519 first-use panel.

Run from anywhere in the repository with the RunPod Python environment.
The two encodings are separate fixture profiles. Each reader accepts one
encoding for Falcon. The input's algorithm and profile are supplied externally,
as in a typed spend. All byte totals cover authorization stacks only.
"""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import statistics
import subprocess
import tempfile
import time

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
Q = 12289
TAG = 0xD1
FALCON = 'Falcon-padded-512'
SQI = 'SQIsign-p324-3'
LIMIT = 50000
WIDTHS = (41,) * 170 + (28,)
MARK = '// release-editor: falcon-triple-pack-first-use-v1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unsat(label, *conditions):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*conditions)
    result = solver.check()
    require(result == z3.unsat, f'{label}: {result}')


def proofs(falcon_stock, falcon_packed, sqi):
    a, b, c = z3.Ints('a b c')
    legal = [v >= 0 for v in (a, b, c)] + [v < Q for v in (a, b, c)]
    rank = (a * Q + b) * Q + c
    unsat('triple width or inverse', *legal, z3.Or(rank >= 2**41, rank < 0,
          rank / (Q * Q) != a, (rank / Q) % Q != b, rank % Q != c))
    tail = a * Q + b
    unsat('tail width or inverse', *legal, z3.Or(tail >= 2**28,
          tail / Q != a, tail % Q != b))
    require(2**40 < Q**3 <= 2**41 and 2**27 < Q**2 <= 2**28,
            'fixed bit widths must be minimal for independent triples and pairs')
    require(sum(WIDTHS) == 6998 and (sum(WIDTHS) + 7) // 8 == 875, 'bit layout')
    n, packed = z3.Ints('sqi_signers packed_falcon_signers')
    valid = [n >= 0, n <= 64, packed >= 0, packed <= 64 - n]
    wire = n * sqi + packed * falcon_packed + (64 - n - packed) * falcon_stock
    unsat('stock lower bound', *valid, packed == 0, n < 40, wire < LIMIT)
    unsat('packed lower bound', *valid, n < 39, wire < LIMIT)


# The encoder uses arbitrary-precision integers as an independent wire oracle.
# The reader below uses fixed-size unsigned integers throughout.
def encode_key(pk):
    require(len(pk) == 897 and pk[0] == 9, 'stock Falcon-512 public-key header')
    raw = int.from_bytes(pk[1:], 'big')
    coeff = [(raw >> (14 * i)) & 16383 for i in reversed(range(512))]
    require(max(coeff) < Q, 'noncanonical stock coefficient')
    word = 0
    for i, width in enumerate(WIDTHS):
        value = 0
        for digit in coeff[3*i:3*i+3]:
            value = Q * value + digit
        word = (word << width) | value
    return bytes([TAG]) + (word << 2).to_bytes(875, 'big')


C_READER = r'''
#include <stdint.h>
#include <stddef.h>

int unpack(const uint8_t *src, size_t len, uint8_t *dst, size_t cap) {
    const uint32_t q = 12289;
    if (len != 876 || cap != 897 || src[0] != 0xd1) return 0;
    size_t pos = 1, out = 1;
    unsigned have = 0, pending = 0;
    uint64_t input = 0;
    uint32_t output = 0;
    dst[0] = 9;
    for (unsigned group = 0; group < 171; ++group) {
        const unsigned count = group == 170 ? 2 : 3;
        const unsigned width = count == 2 ? 28 : 41;
        while (have < width) {
            if (pos == len) return 0;
            input = (input << 8) | src[pos++];
            have += 8;
        }
        have -= width;
        uint64_t rank = input >> have;
        input &= (UINT64_C(1) << have) - 1;
        uint32_t digits[3];
        for (unsigned i = count; i > 0; --i) {
            digits[i-1] = (uint32_t)(rank % q);
            rank /= q;
        }
        if (rank != 0) return 0;
        for (unsigned i = 0; i < count; ++i) {
            output = (output << 14) | digits[i];
            pending += 14;
            while (pending >= 8) {
                pending -= 8;
                if (out == cap) return 0;
                dst[out++] = (uint8_t)(output >> pending);
            }
            output &= (UINT32_C(1) << pending) - 1;
        }
    }
    return pos == len && have == 2 && input == 0 && out == cap && pending == 0;
}
'''


def build_reader(tmp):
    source = tmp / 'unpack.c'
    lib = tmp / 'unpack.so'
    source.write_text(C_READER, encoding='ascii')
    subprocess.run(['cc', '-O2', '-std=c99', '-Wall', '-Wextra', '-Werror',
                    '-shared', '-fPIC', str(source), '-o', str(lib)], check=True)
    native = ctypes.CDLL(str(lib)).unpack
    native.argtypes = [ctypes.c_char_p, ctypes.c_size_t, ctypes.c_void_p, ctypes.c_size_t]
    native.restype = ctypes.c_int

    def decode(data):
        dst = ctypes.create_string_buffer(897)
        if native(data, len(data), dst, len(dst)) != 1:
            raise ValueError('invalid packed Falcon key')
        return dst.raw
    return decode


def codec_controls(decode):
    for value in (0, 1, Q-1):
        word = 0
        for _ in range(512):
            word = (word << 14) | value
        standard = b'\x09' + word.to_bytes(896, 'big')
        require(decode(encode_key(standard)) == standard, 'constant-vector round trip')
    good = encode_key(b'\x09' + bytes(896))
    # First unrepresentable radix rank for every triple and for the final pair.
    shift = 7000
    malformed = [good[:-1], good + b'\0', b'\x09' + good[1:], good[:-1] + b'\x01']
    for width in WIDTHS:
        shift -= width
        value = Q**(3 if width == 41 else 2)
        malformed.append(bytes([TAG]) + (value << shift).to_bytes(875, 'big'))
    for data in malformed:
        try:
            decode(data)
        except ValueError:
            continue
        raise ValueError('noncanonical input accepted')
    return len(malformed)


def cs(n):
    require(0 <= n < 65536, 'fixture item length')
    return bytes([n]) if n < 253 else b'\xfd' + n.to_bytes(2, 'little')


def frame(sig, key):
    return b'\x02' + cs(len(sig)) + sig + cs(len(key)) + key


def read_stack(data):
    require(data[:1] == b'\x02', 'item count')
    pos, items = 1, []
    for _ in range(2):
        require(pos < len(data), 'truncated item length')
        size = data[pos]
        pos += 1
        if size == 253:
            require(pos + 2 <= len(data), 'truncated CompactSize')
            size = int.from_bytes(data[pos:pos+2], 'little')
            pos += 2
            require(size >= 253, 'nonminimal CompactSize')
        else:
            require(size < 253, 'unsupported fixture size')
        require(pos + size <= len(data), 'truncated item')
        items.append(data[pos:pos+size])
        pos += size
    require(pos == len(data), 'trailing stack bytes')
    return items


def signed_fixture(algorithm, slot, decode):
    msg = hashlib.sha256(b'Sitoshi/first-use/triples/v1' + slot.to_bytes(2, 'big')).digest()
    with oqs.Signature(algorithm) as signer:
        pk = signer.generate_keypair()
        sig = signer.sign(msg)
        require(signer.verify(msg, sig, pk), 'stock signature verification')
    packed = None
    if algorithm == FALCON:
        require(len(sig) == 666, 'expected padded signature')
        compact = encode_key(pk)
        require(decode(compact) == pk, 'identity of reconstructed public key')
        packed = frame(sig, compact)
    return msg, hashlib.sha256(pk).digest(), frame(sig, pk), packed


def compare(decode):
    # Reuse the same payment at each slot across the comparison. Only slots
    # 38 and 39 need keys of both algorithms to straddle both boundaries.
    rows = {(SQI, i): signed_fixture(SQI, i, decode) for i in range(40)}
    rows.update({(FALCON, i): signed_fixture(FALCON, i, decode) for i in range(38, 64)})
    require(len({r[1] for r in rows.values()}) == len(rows), 'independent fixture keys')
    profiles = [(38, True), (39, False), (39, True), (40, False)]
    panels, totals = [], []
    for count, packed in profiles:
        panel = []
        for i in range(64):
            alg = SQI if i < count else FALCON
            msg, digest, standard, compact = rows[alg, i]
            expand = packed and alg == FALCON
            panel.append((alg, msg, digest, compact if expand else standard, expand))
        panels.append(panel)
        totals.append(sum(len(row[3]) for row in panel))
    require(totals == [51142, 50404, 49879, 49120], f'first-use panel bytes {totals}')
    stock = len(rows[FALCON, 63][2]); packed = len(rows[FALCON, 63][3])
    sqi = len(rows[SQI, 0][2])
    require((stock, packed, sqi) == (1570, 1549, 286), 'per-signer stack bytes')
    proofs(stock, packed, sqi)
    with oqs.Signature(FALCON) as fv, oqs.Signature(SQI) as sv:
        verifiers = {FALCON: fv, SQI: sv}
        def read(panel):
            for alg, msg, digest, blob, expand in panel:
                sig, wire_pk = read_stack(blob)
                pk = decode(wire_pk) if expand else wire_pk
                require(hashlib.sha256(pk).digest() == digest, 'fixture key commitment')
                require(verifiers[alg].verify(msg, sig, pk), 'payment signature')
        for panel in panels:
            read(panel)
        # Interleave the new qualifying mix and the old qualifying mix.
        times = {2: [], 3: []}
        for rep in range(7):
            for k in ((2, 3) if rep % 2 == 0 else (3, 2)):
                start = time.thread_time_ns()
                read(panels[k])
                times[k].append(time.thread_time_ns() - start)
    delta = [a-b for a, b in zip(times[2], times[3])]
    return {'panel_B': totals, 'packed39_cpu_ns': times[2], 'stock40_cpu_ns': times[3],
            'paired_packed39_minus_stock40_median_ns': statistics.median(delta)}


def verify_releases():
    folder = ROOT / 'specs/releases'
    manifest = (folder / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    verified = {}
    for line in manifest.splitlines():
        if not line.strip():
            continue
        names = re.findall(r'Sitoshi-PQ-BTC-v0\.[1-7]\.pdf', line)
        sums = re.findall(r'(?<![0-9a-fA-F])[0-9a-fA-F]{64}(?![0-9a-fA-F])', line)
        require(len(names) == len(sums) == 1 and names[0] not in verified, 'manifest entry')
        digest = hashlib.sha256((folder / names[0]).read_bytes()).hexdigest()
        require(digest == sums[0].lower(), f'release checksum {names[0]}')
        verified[names[0]] = digest
    require(len(verified) == 7, 'expected v0.1 through v0.7')
    return verified


def archive(result, tmp):
    original = DRAFT.read_bytes()
    delta = result['paired_packed39_minus_stock40_median_ns'] / 1e6
    section = f'''\n{MARK}
== First-use authorization stacks with packed Falcon keys

Turn 1519 measured 50,404 bytes for 39 SQIsign-p324-3 and 25 Falcon-padded-512 first-use stacks. The release replay reproduced that total and the 49,120-byte stock total at 40 SQIsign signers. Each stack carries the signature, the public key and its Bitcoin item framing. The experiment supplies the algorithm and key format to the reader. Transaction bodies, spending scripts and any deployment signaling fall outside these totals.

The experimental Falcon reader returns the original 897-byte public key before checking its commitment and signature. A tagged key occupies 876 bytes. It packs 170 triples of coefficients into 41 bits each and the final pair into 28 bits, followed by two zero padding bits. With 25 packed keys the 39-SQIsign panel occupied 49,879 bytes. With 26 packed keys the 38-SQIsign panel occupied 51,142 bytes. Z3 excluded every mix with at most 38 SQIsign signers under the strict 50,000-byte cap for these two algorithms and encodings.

Across seven paired one-core reads, the median time for the 39-SQIsign packed panel minus the 40-SQIsign stock panel was {delta:+.3f} ms. These reads include Python stack parsing, a native unpacker called through ctypes, a SHA-256 key check and stock liboqs signature verification. The result applies to this host and fixture. Falcon deployment and work pricing remain under review.

Turn 1520 separately matched 256 signature pairs across two portable Falcon builds. Its register audit covered nine Falcon objects. The common SHAKE provider, bridge, libc and physical device leakage remain outside that evidence. Turn 1522 closed F27d-c and the solo F27e-a case. SR1-F29 remains open for batch recovery after restoration of a pre-attempt wallet image. Public v0.7 remains the signed-off release.
'''
    require(original.count(MARK.encode()) <= 1, 'duplicate archive entry')
    candidate = original if MARK.encode() in original else original + section.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
        temp_draft = Path(f.name)
        f.write(candidate)
    try:
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(temp_draft),
                        str(tmp / 'draft-check.pdf')], cwd=ROOT, check=True)
        require(DRAFT.read_bytes() == original, 'draft changed during compile')
        if candidate != original:
            os.chmod(temp_draft, DRAFT.stat().st_mode & 0o777)
            os.replace(temp_draft, DRAFT)
    finally:
        temp_draft.unlink(missing_ok=True)
    return 'compiled and recorded' if candidate != original else 'existing entry compiled'


def main():
    core = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {core})
    with tempfile.TemporaryDirectory() as folder:
        tmp = Path(folder)
        decode = build_reader(tmp)
        controls = codec_controls(decode)
        result = compare(decode)
        result.update(cpu=core, z3=z3.get_version_string(), rejected_controls=controls,
                      release_sha256=verify_releases())
        result['archive'] = archive(result, tmp)
        print(json.dumps(dict(result, status='PASS'), sort_keys=True))


if __name__ == '__main__':
    main()
