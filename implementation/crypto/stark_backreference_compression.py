"""Measure lossless compression after the verified Turn 454 backward-reference transform."""

import argparse
import contextlib
import hashlib
import io
import json
import lzma
from pathlib import Path
import runpy
import statistics
import sys
import time
import zlib


HERE = Path(__file__).resolve().parent
TRIAL = HERE / 'stark_proof_backreference_trial.py'
INNER_SIZE = 431631
INNER_SHA = 'abf5122b071efce3670e787cf2165f2703ab61fd44c034b0f92c603748f29467'
RELAY_CEILING = 399279
TREE_CEILING = 3769
XZ_MEMORY_LIMIT = 32 * 1024 * 1024
MAGIC = b'SBC1'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def checked_fixture(data):
    if len(data) != INNER_SIZE or sha(data) != INNER_SHA:
        raise ValueError('fixture differs from the verified Turn 454 wire')
    return data


def regenerate_fixture():
    # The archived CLI prints a digest. Capture its matching wire in memory so
    # the benchmark can also run on a clean checkout without an exported proof.
    filename = str(TRIAL)
    captured = []

    def observe(frame, event, result):
        if captured or event != 'return' or frame.f_code.co_filename != filename:
            return
        for value in (result, *frame.f_locals.values()):
            if isinstance(value, (bytes, bytearray, memoryview)) and len(value) == INNER_SIZE:
                candidate = bytes(value)
                if sha(candidate) == INNER_SHA:
                    captured.append(candidate)
                    break

    previous = sys.getprofile()
    with contextlib.redirect_stdout(io.StringIO()):
        try:
            sys.setprofile(observe)
            try:
                runpy.run_path(filename, run_name='__main__')
            except SystemExit as exc:
                if exc.code not in (None, 0):
                    raise
        finally:
            sys.setprofile(previous)
    if not captured:
        raise RuntimeError('Turn 454 did not expose the pinned encoding. Supply its exported wire with --input.')
    return checked_fixture(captured[0])


def pack(kind, data):
    if kind == b'Z':
        payload = zlib.compress(data, level=9)
    elif kind == b'X':
        payload = lzma.compress(data, format=lzma.FORMAT_XZ, preset=6, check=lzma.CHECK_CRC64)
    else:
        raise ValueError('unknown codec')
    return MAGIC + kind + payload


def unpack(wire, expected):
    if wire[:4] != MAGIC or len(wire) < 6:
        raise ValueError('bad header')
    kind = wire[4:5]
    if kind == b'Z':
        decoder = zlib.decompressobj()
    elif kind == b'X':
        decoder = lzma.LZMADecompressor(format=lzma.FORMAT_XZ, memlimit=XZ_MEMORY_LIMIT)
    else:
        raise ValueError('unknown codec')
    try:
        out = decoder.decompress(wire[5:], max_length=expected + 1)
    except (zlib.error, lzma.LZMAError) as exc:
        raise ValueError('invalid compressed stream') from exc
    if len(out) != expected or not decoder.eof or decoder.unused_data:
        raise ValueError('wrong length, incomplete stream or trailing data')
    return out


def check_decoder(kind):
    sample = b'0123456789' * 10
    valid = pack(kind, sample)
    if unpack(valid, len(sample)) != sample:
        raise AssertionError('positive control')
    cases = {
        'unknown codec': (MAGIC + b'?' + valid[5:], len(sample)),
        'truncated stream': (valid[:-1], len(sample)),
        'trailing byte': (valid + b'\x00', len(sample)),
        'second compressed member': (valid + valid[5:], len(sample)),
        'one excess output byte': (valid, len(sample) - 1),
        'one missing output byte': (valid, len(sample) + 1),
    }
    for label, (wire, expected) in cases.items():
        try:
            unpack(wire, expected)
        except ValueError:
            continue
        raise AssertionError(label)
    return list(cases)


def measure(kind, fixture):
    controls = check_decoder(kind)
    start = time.thread_time_ns()
    wire = pack(kind, fixture)
    encode_ns = time.thread_time_ns() - start
    samples = []
    for _ in range(9):
        start = time.thread_time_ns()
        decoded = unpack(wire, INNER_SIZE)
        samples.append(time.thread_time_ns() - start)
        if decoded != fixture:
            raise AssertionError('decoding changed the Turn 454 wire')
    return {
        'wire_bytes_including_header': len(wire),
        'wire_sha256': sha(wire),
        'decoded_sha256': sha(decoded),
        'relay_ceiling_minus_wire_bytes': RELAY_CEILING - len(wire),
        'tree_parity_ceiling_minus_wire_bytes': TREE_CEILING - len(wire),
        'encode_thread_ns': encode_ns,
        'outer_decode_median_thread_ns': statistics.median(samples),
        'outer_decode_samples_ns': samples,
        'refused_controls': controls,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--input', type=Path, help='exported binary Turn 454 encoding')
    args = parser.parse_args()
    if args.input is None:
        fixture = regenerate_fixture()
    else:
        with args.input.open('rb') as stream:
            fixture = checked_fixture(stream.read(INNER_SIZE + 1))
    results = {name: measure(kind, fixture) for name, kind in [('zlib_deflate_9', b'Z'), ('xz_6', b'X')]}
    print(json.dumps({
        'schema': 'sitoshi/stark-backreference-compression/1',
        'source_sha256': sha(Path(__file__).read_bytes()),
        'fixture_driver_sha256': sha(TRIAL.read_bytes()),
        'input_bytes': len(fixture),
        'input_sha256': sha(fixture),
        'relay_proof_ceiling_bytes': RELAY_CEILING,
        'tree_parity_proof_ceiling_bytes': TREE_CEILING,
        'results': results,
        'scope': 'One two-input proof. Headroom compares complete codec bytes with archived framing ceilings. Timings cover the outer codec only. Relay admission and proof-system soundness require separate tests.'
    }, sort_keys=True))


if __name__ == '__main__':
    main()
