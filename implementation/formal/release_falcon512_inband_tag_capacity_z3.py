"""Verify the capacity of an experimental, negotiated Falcon public-key relay body."""
import hashlib
import json
import os
import stat
import subprocess
import sys
import tempfile
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASE = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_SHA = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
PINS = {
    'release_mldsa44_hint_reference_crossover_z3.py': ('2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c', 'fe9613e0be6378339492351f60699c669470b8780715c4f657bf969c43624a35'),
    'release_sr1h_scalar_range_prefix_deficits_z3.py': ('058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb', '11d53a580c02fa994eadc3050952998f14cc41c85ea2496bbd80f5ead4589c33'),
}
Q = 12289
GROUPS = (17,) * 30 + (2,)
TAG = 2
BODY_BYTES = 870
SCHEME = 'Falcon-padded-512'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def width(count):
    return (Q ** count - 1).bit_length()


def pack(fields):
    out = bytearray()
    pending = bits = 0
    for value, size in fields:
        require(0 <= value < 1 << size, 'field out of range')
        pending = (pending << size) | value
        bits += size
        while bits >= 8:
            bits -= 8
            out.append(pending >> bits)
            pending &= (1 << bits) - 1
    require(bits == 0, 'unaligned frame')
    return bytes(out)


def unpack(data, sizes):
    fields = []
    pos = bits = pending = 0
    for size in sizes:
        while bits < size:
            require(pos < len(data), 'short frame')
            pending = (pending << 8) | data[pos]
            bits += 8
            pos += 1
        bits -= size
        fields.append(pending >> bits)
        pending &= (1 << bits) - 1
    require(pos == len(data) and bits == 0, 'extra frame data')
    return fields


def stock_digits(key):
    require(len(key) == 897 and key[0] == 9, 'stock Falcon key header or length')
    digits = unpack(key[1:], [14] * 512)
    require(all(x < Q for x in digits), 'stock coefficient outside field')
    return digits


def encode(key):
    digits = stock_digits(key)
    fields = [(TAG, 2)]
    offset = 0
    for count in GROUPS:
        rank = 0
        for digit in digits[offset:offset + count]:
            rank = Q * rank + digit
        fields.append((rank, width(count)))
        offset += count
    return pack(fields)


def restore(body):
    require(len(body) == BODY_BYTES, 'relay length')
    tag, *ranks = unpack(body, [2] + [width(k) for k in GROUPS])
    require(tag == TAG, 'relay tag')
    digits = []
    for rank, count in zip(ranks, GROUPS):
        require(rank < Q ** count, 'noncanonical group rank')
        group = [0] * count
        for i in reversed(range(count)):
            rank, group[i] = divmod(rank, Q)
        digits.extend(group)
    return bytes([9]) + pack((x, 14) for x in digits)


def oracle(digits):
    # Independent whole-frame arithmetic and positional sums for the wire order.
    value = TAG
    start = 0
    for count in GROUPS:
        rank = sum(digits[start + j] * Q ** (count - j - 1) for j in range(count))
        value = value * 2 ** width(count) + rank
        start += count
    return value.to_bytes(BODY_BYTES, 'big')


def framed(body):
    require(253 <= len(body) <= 65535, 'CompactSize test domain')
    return b'\xfd' + len(body).to_bytes(2, 'little') + body


def unsat(*conditions):
    solver = z3.Solver()
    solver.set(timeout=20000)
    solver.add(*conditions)
    require(solver.check() == z3.unsat, 'Z3 did not discharge capacity obligation')


def prove():
    # Full syntactic domain of the stock coefficient fields, irrespective of keygen distribution.
    domain = z3.IntVal(Q ** 512)
    unsat(domain <= z3.IntVal(256 ** 869))
    sizes = [width(k) for k in GROUPS]
    require(sum(GROUPS) == 512 and sum(sizes) == 6958, 'partition certificate')
    # Every allowed group pays at least 231 bits per 17 coefficients, by exact integer powers.
    # This inequality also holds after summing arbitrary nonnegative group multiplicities.
    require(all(17 * width(k) >= 231 * k for k in range(1, 18)), 'group slope certificate')
    total_bits = z3.Int('total_group_bits')
    unsat(17 * total_bits >= 231 * 512, total_bits + 3 <= 8 * BODY_BYTES)
    # Cross-check the certificate against the exact minimum over all partitions.
    best = [0]
    for n in range(1, 513):
        best.append(min(best[n-k] + width(k) for k in range(1, min(n, 17) + 1)))
    require(best[512] == sum(sizes), 'independent partition minimum')
    rank, digit, tail = z3.Ints('rank digit tail')
    unsat(rank >= 0, digit >= 0, digit < Q, tail == rank * Q + digit,
          z3.Or(tail / Q != rank, tail % Q != digit))
    return {'coefficient_bits': sum(sizes), 'tag_bits': 2, 'minimum_bytes_full_domain': 870,
            'maximum_fixed_tag_bits_at_870_with_independent_groups_up_to_17': 2,
            'largest_group_rank_bits': max(sizes), 'radix_step_disagreement': 'unsat'}


def test_codec():
    for digits in ([0] * 512, [Q-1] * 512, [0, Q-1] * 256, list(range(512))):
        key = bytes([9]) + pack((x, 14) for x in digits)
        require(encode(key) == oracle(digits) and restore(oracle(digits)) == key, 'boundary vector')
    zero_body = oracle([0] * 512)
    invalid = [zero_body[:-1], zero_body + b'\x00', bytes([zero_body[0] ^ 0x40]) + zero_body[1:]]
    for i, count in enumerate(GROUPS):
        fields = [(0, width(k)) for k in GROUPS]
        fields[i] = (Q ** count, width(count))
        invalid.append(pack([(TAG, 2)] + fields))
    for body in invalid:
        try:
            restore(body)
        except ValueError:
            continue
        raise AssertionError('invalid body accepted')
    corpus = hashlib.sha256()
    for i in range(64):
        message = b'Sitoshi Falcon relay capacity v1/' + i.to_bytes(2, 'big')
        with oqs.Signature(SCHEME) as signer:
            original = signer.generate_keypair()
            signature = signer.sign(message)
            body = encode(original)
            recovered = restore(body)
            require(body == oracle(stock_digits(original)), 'independent wire oracle')
            require(recovered == original and len(signature) == 666, 'stock wire mismatch')
            require(signer.verify(message, signature, recovered), 'stock verification')
            require(not signer.verify(message + b'!', signature, recovered), 'message control')
            require(len(framed(body)) == 873 and len(framed(original)) == 900, 'framing')
            corpus.update(body)
    return {'signed_keys': 64, 'framed_bytes': 873, 'earlier_framed_bytes': len(framed(bytes(871))),
            'stock_framed_bytes': 900, 'invalid_rejected': len(invalid), 'fresh_corpus_sha256': corpus.hexdigest()}


def replay():
    results = {}
    for name, (expected_source, expected_output) in PINS.items():
        path = Path(__file__).with_name(name)
        require(sha(path.read_bytes()) == expected_source, 'source pin changed: ' + name)
        run = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, timeout=180)
        require(run.returncode == 0, name + ' failed: ' + run.stderr[-1000:].decode(errors='replace'))
        variants = {'raw': run.stdout, 'terminal_newline_removed': run.stdout.rstrip(b'\r\n')}
        match = next((key for key, value in variants.items() if sha(value) == expected_output), None)
        require(match is not None, 'recorded stdout digest mismatch: ' + name + ', raw=' + sha(run.stdout))
        results[name] = {'source_sha256': expected_source, 'stdout_sha256': expected_output, 'comparison': match}
    return results


SECTION = '''== Falcon public-key relay with a two-bit format tag

An experimental negotiated relay body carries all 512 Falcon coefficients in 870 bytes. Its first two bits are the binary tag `10`. Thirty groups of 17 coefficients follow, then one group of two. Each group ranks its coefficients in base 12,289, most significant coefficient first. The groups occupy 6,958 bits. The receiver rejects an out-of-range rank and restores the stock 897-byte public key before signature verification. The tag value is local to this experiment.

With a Bitcoin CompactSize length on each body, the receiver reads 873 bytes for this encoding, 874 for the 871-byte Turn 1884 body, or 900 for the stock key. The comparison assumes the peers have already agreed on the relay format. The RunPod replay checked 64 fresh 666-byte Falcon-padded-512 signatures, matched the encoded bytes against an independent positional oracle, and rejected the first invalid rank in each of the 31 group positions.

The 870-byte lower bound covers a fixed-length lossless encoding of every syntactically valid 512-coefficient vector. A second bound applies to independently rounded, fixed-width groups of at most 17 coefficients. Within that family, 870 bytes leave room for at most two fixed tag bits. The bounds concern serialization. Decoder latency, device RAM and the distribution of generated public keys require separate measurements.

The release decision also depends on the block-verification work gate. Turn 1880 reported a one-sided upper bound of 1.001955 against the W31-F1 qualification threshold of 1. Turn 1882 reported an SLH-DSA interval of 0.99826 to 1.00502 and classified the host as marginal under W3.2. These decisions use different statistical rules. The council's recorded Red-Team veto remains open at this entry.
'''


def archive():
    require(sha(RELEASE.read_bytes()) == PUBLIC_SHA, 'public v0.9 digest mismatch')
    manifest = (RELEASE.parent / 'SHA256SUMS.txt').read_text().splitlines()
    require(any(PUBLIC_SHA in line and RELEASE.name in line for line in manifest), 'v0.9 manifest mismatch')
    previous = DRAFT.read_bytes()
    section = SECTION.encode('utf-8')
    marker = section.splitlines()[0]
    exists = marker in previous
    if exists:
        require(previous.count(marker) == 1 and section in previous, 'existing section differs')
    candidate = previous if exists else previous.rstrip(b'\r\n') + b'\n\n' + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
        source = Path(tmp.name)
    try:
        source.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as directory:
            pdf = Path(directory) / 'archive-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], cwd=ROOT, check=True, timeout=180)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft PDF missing')
        require(DRAFT.read_bytes() == previous, 'archival draft changed during compilation')
        if not exists:
            os.chmod(source, stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(source, DRAFT)
    finally:
        source.unlink(missing_ok=True)
    return {'draft_sha256': sha(candidate), 'public_v09_sha256': PUBLIC_SHA, 'section': 'verified' if exists else 'added'}


def main():
    proofs = prove()
    codec = test_codec()
    replays = replay()
    archival = archive()
    print(json.dumps({'status': 'PASS', 'proofs': proofs, 'codec': codec, 'replays': replays,
                      'archive': archival, 'z3_version': z3.get_version_string(), 'vote': 'WORKING'}, sort_keys=True))


if __name__ == '__main__':
    main()
