"""Measure lossless batch framing for synthetic Falcon-padded-512 payments.

Run with --archive to render and install the verified working-draft section.
The test RNG is public, deterministic, and confined to this benchmark process.
"""
import argparse
import ctypes
import ctypes.util
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
FORM = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
C2 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_c2_falcon_seal_k1_anchor.py'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
BEGIN = '// BEGIN release-falcon-trimmed-batch-framing'
END = '// END release-falcon-trimmed-batch-framing'
MAX_COUNT = 64
TAG = 1  # Experiment-local format byte. No network identifier is assigned.
HEADER = b'\x39'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def bit_string(data):
    if not data:
        return ''
    return format(int.from_bytes(data, 'big'), f'0{8 * len(data)}b')


def pack_bits(bits):
    size = (len(bits) + 7) // 8
    return int(bits.ljust(8 * size, '0'), 2).to_bytes(size, 'big') if size else b''


def read_coefficients(bits, pos, compact):
    values = []
    width = 7 if compact else 8
    for _ in range(512):
        if pos + width >= len(bits):
            raise ValueError('truncated coefficient')
        first = int(bits[pos:pos + width], 2)
        pos += width
        stop = bits.find('1', pos, pos + 16)
        if stop < 0:
            raise ValueError('invalid unary quotient')
        magnitude = (stop - pos) * 128 + (first & 127)
        pos = stop + 1
        if compact and magnitude:
            if pos == len(bits):
                raise ValueError('missing sign')
            negative = bits[pos] == '1'
            pos += 1
        else:
            negative = bool(first & 128)
        if negative and magnitude == 0:
            raise ValueError('negative zero')
        values.append(-magnitude if negative else magnitude)
    return values, pos


def write_coefficients(values, compact):
    parts = []
    for value in values:
        magnitude = abs(value)
        quotient, low = divmod(magnitude, 128)
        sign = '1' if value < 0 else '0'
        body = format(low, '07b') + '0' * quotient + '1'
        parts.append(body + (sign if magnitude else '') if compact else sign + body)
    return ''.join(parts)


def stock_record(signature):
    require(len(signature) == 666 and signature[:1] == HEADER, 'unexpected Falcon format')
    bits = bit_string(signature[41:])
    values, used = read_coefficients(bits, 0, False)
    native = write_coefficients(values, False)
    require(native == bits[:used] and '1' not in bits[used:], 'noncanonical stock body')
    trimmed = signature[:41] + pack_bits(native)
    require(trimmed == signature.rstrip(b'\0'), 'trim disagrees with parsed terminator')
    reduced = write_coefficients(values, True)
    zeros = values.count(0)
    require(len(native) - len(reduced) == zeros, 'sign-bit ledger')
    return signature[1:41], native, reduced, zeros, len(trimmed)


def decode(packet):
    if len(packet) < 2 or packet[0] != TAG or not 1 <= packet[1] <= MAX_COUNT:
        raise ValueError('invalid batch header')
    count = packet[1]
    nonces_end = 2 + 40 * count
    if not nonces_end + 512 * count <= len(packet) <= nonces_end + 625 * count:
        raise ValueError('invalid packet length')
    bits = bit_string(packet[nonces_end:])
    restored = []
    pos = 0
    for i in range(count):
        values, pos = read_coefficients(bits, pos, True)
        native = pack_bits(write_coefficients(values, False))
        if len(native) > 625:
            raise ValueError('stock signature capacity exceeded')
        offset = 2 + 40 * i
        restored.append(HEADER + packet[offset:offset + 40] + native.ljust(625, b'\0'))
    if len(bits) - pos >= 8 or '1' in bits[pos:]:
        raise ValueError('invalid final padding')
    return restored


def must_reject(packet):
    try:
        decode(packet)
    except ValueError:
        return
    raise RuntimeError('accepted malformed batch')


def prove_accounting():
    prefix, body, zeros, count, total_bytes, packed_bytes = z3.Ints('prefix body zeros count total_bytes packed_bytes')
    def ceil8(x):
        return (x + 7) / 8
    def exclude(label, assumptions, violation):
        solver = z3.Solver()
        solver.add(*assumptions, violation)
        require(solver.check() == z3.unsat, label)
    # Inductive append step. The empty prefix uses zero bytes.
    exclude('bit packing increases rounded size', [prefix >= 0, body >= 0, zeros >= 0, zeros <= body], ceil8(prefix + body - zeros) > ceil8(prefix) + ceil8(body))
    # Given that induction, count full stock headers and both packet-envelope bytes.
    trim = 41 * count + total_bytes
    packet = 2 + 40 * count + packed_bytes
    exclude('header and envelope lower bound', [count >= 1, count <= MAX_COUNT, packed_bytes >= 0, packed_bytes <= total_bytes], trim - packet < count - 2)


def fixtures():
    lib = ctypes.CDLL(ctypes.util.find_library('oqs') or 'liboqs.so')
    callback_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)
    lib.OQS_randombytes_custom_algorithm.argtypes = [callback_type]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ctypes.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ctypes.c_int
    label = b'Sitoshi public test only / Falcon batch framing / 1'
    result = []
    slot = 0
    calls = 0
    @callback_type
    def test_random(out, length):
        nonlocal calls
        domain = label + slot.to_bytes(2, 'big') + calls.to_bytes(4, 'big')
        calls += 1
        ctypes.memmove(out, hashlib.shake_256(domain).digest(length), length)
    lib.OQS_randombytes_custom_algorithm(test_random)
    try:
        for slot in range(MAX_COUNT):
            calls = 0
            msg = hashlib.sha256(label + b'/payment/' + bytes([slot])).digest()
            with oqs.Signature('Falcon-padded-512') as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(msg)
            require(calls > 0 and len(pk) == 897, 'fixture RNG or public-key format mismatch')
            result.append((msg, pk, sig))
    finally:
        require(lib.OQS_randombytes_switch_algorithm(b'system') == 0, 'system RNG restore failed')
    return result


def measure(public):
    records = [stock_record(sig) for msg, pk, sig in public]
    rows = []
    for count in (1, 2, 4, 8, 16, 32, 64):
        sample = records[:count]
        nonces = b''.join(record[0] for record in sample)
        native = ''.join(record[1] for record in sample)
        compact = ''.join(record[2] for record in sample)
        packet = bytes([TAG, count]) + nonces + pack_bits(compact)
        restored = decode(packet)
        require(restored == [sig for msg, pk, sig in public[:count]], 'stock reconstruction mismatch')
        trim = sum(record[4] for record in sample)
        shared = 2 + len(nonces) + sum(len(pack_bits(record[1])) for record in sample)
        joined = 2 + len(nonces) + len(pack_bits(native))
        require(shared == trim - count + 2 and len(packet) <= joined <= shared, 'packet accounting mismatch')
        must_reject(packet[:-1])
        must_reject(packet + b'\0')
        must_reject(bytes([TAG, 0]) + packet[2:])
        must_reject(bytes([TAG, 65]) + packet[2:])
        if len(compact) % 8:
            must_reject(packet[:-1] + bytes([packet[-1] | 1]))
        if count == MAX_COUNT:
            with oqs.Signature('Falcon-padded-512') as verifier:
                for i, ((msg, pk, _), sig) in enumerate(zip(public, restored)):
                    require(verifier.verify(msg, sig, pk), 'restored payment failed')
                    require(not verifier.verify(public[(i + 1) % count][0], sig, pk), 'changed payment accepted')
        rows.append(dict(count=count, stock_trim_bytes=trim, shared_header_bytes=shared, joined_native_bytes=joined, compact_bytes=len(packet), zero_coefficients=sum(record[3] for record in sample), packet_sha256=hashlib.sha256(packet).hexdigest()))
    return rows


def update_draft(rows, digest):
    r = rows[-1]
    table = '\n'.join(f"  [{x['count']}], [{x['stock_trim_bytes']}], [{x['shared_header_bytes']}], [{x['joined_native_bytes']}], [{x['compact_bytes']}]," for x in rows)
    section = f'''{BEGIN}
= Falcon signature relay after padding removal

This experiment groups up to 64 Falcon-padded-512 signatures. The sender and receiver already agree on the ordered payments and keys. Every packet variant includes one format byte and one count byte. The trim baseline sums the actual trimmed signature lengths with no outer framing charge. The other columns successively share the fixed signature header, carry native coefficient bits across signature boundaries, and omit the sign bit for zero. Each signature keeps its 40-byte nonce.

#table(columns: 5, [Payments], [Trim (B)], [Shared header (B)], [Joined bits (B)], [Zero signs omitted (B)],
{table}
)

Across 64 payments, header sharing saved {r['stock_trim_bytes'] - r['shared_header_bytes']} bytes after framing. Joining the native streams saved another {r['shared_header_bytes'] - r['joined_native_bytes']} bytes. Removing {r['zero_coefficients']} zero-sign bits saved a further {r['joined_native_bytes'] - r['compact_bytes']} whole bytes. All 64 decoded signatures reproduced the stock 666 bytes, verified against their intended digest, and failed against the next digest. Z3 checked the byte-rounding induction and the lower bound of one saved header byte per signature less two envelope bytes. The experiment measures transport size. Block weight and verification prices continue to use the stock consensus representation.

Public fixture SHA-256 #raw("{digest}"). The fixture generator uses public test entropy. The receipt includes a packet digest for each row.

The SIT-BIP-0002 C2 replay passed its 23 checks at 1,613 WU for Falcon and a provisional 1,800 WU for FE-1. Direct FE-1 timing and physical cross-architecture panels remain open under the R6.5 veto.
{END}'''
    original = FORM.read_bytes()
    old = original.decode('utf-8')
    require(old.count(BEGIN) == old.count(END) and old.count(BEGIN) <= 1, 'ambiguous archive markers')
    if BEGIN in old:
        start = old.index(BEGIN)
        stop = old.index(END, start) + len(END)
        new = old[:start] + section + old[stop:]
    else:
        new = old + '\n\n' + section + '\n'
    if new == old:
        return 'current'
    with tempfile.NamedTemporaryFile(dir=FORM.parent, suffix='.typ', delete=False) as file:
        candidate = Path(file.name)
    try:
        candidate.write_bytes(new.encode('utf-8'))
        candidate.chmod(FORM.stat().st_mode & 0o777)
        with tempfile.TemporaryDirectory() as temporary:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(temporary) / 'draft.pdf')], check=True)
        require(FORM.read_bytes() == original, 'working draft changed during render')
        os.replace(candidate, FORM)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PDF.read_bytes()).hexdigest() == V13, 'public v1.3 digest mismatch')
    prove_accounting()
    public = fixtures()
    require(public == fixtures(), 'keys, signatures or digests changed on fixture replay')
    for field in range(3):
        require(len({row[field] for row in public}) == MAX_COUNT, 'fixture entries repeat')
    digest = hashlib.sha256(b''.join(msg + pk + sig for msg, pk, sig in public)).hexdigest()
    rows = measure(public)
    replay = subprocess.run([sys.executable, str(C2)], cwd=ROOT, text=True, stdout=subprocess.PIPE, check=True, timeout=120)
    lines = [line for line in replay.stdout.splitlines() if line.startswith('PASS:')]
    require(len(lines) >= 1 and all(token in lines[-1] for token in ('C2_FALCON_ROWS_SEALED_K1_ANCHOR_NORMALIZED', 'FA=1613', 'FE=1800', '23/23')), 'C2 receipt changed')
    draft = update_draft(rows, digest) if args.archive else 'read only'
    print(json.dumps(dict(status='PASS', public_fixture_sha256=digest, public_v13_sha256=V13, rows=rows, exact_stock_verifications=64, changed_digest_rejections=64, c2=lines[-1], draft=draft, scope='Homogeneous ordered signature payloads on one liboqs build. Transaction association, relay negotiation and timing are outside this byte count.')))


if __name__ == '__main__':
    main()
