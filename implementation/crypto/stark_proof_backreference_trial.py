"""Measure a reversible encoding on the existing two-input STARK verifier's wire input."""
import ast
import functools
import hashlib
import inspect
import json
import statistics
import sys
import time
import types
from pathlib import Path

PROTOTYPE = Path(__file__).resolve().with_name('stark_pq_agg_proto.py')
RAW_BYTES = 578_212
RELAY_CEILING = 399_279
TREE_PARITY = 3_769
MAGIC = b'SBR1'
WIDTH = 32
REF = 128


def flush_literals(out, pending):
    if pending:
        out.append(len(pending) - 1)
        out.extend(pending)
        pending.clear()


def encode(raw):
    if len(raw) > RAW_BYTES:
        raise ValueError('input exceeds trial bound')
    out = bytearray(MAGIC + len(raw).to_bytes(4, 'little'))
    pending = bytearray()
    latest = {}
    cursor = indexed = refs = 0
    while cursor < len(raw):
        # Index every completed source window, including windows crossing a token boundary.
        while indexed + WIDTH <= cursor:
            latest[raw[indexed:indexed + WIDTH]] = indexed
            indexed += 1
        source = latest.get(raw[cursor:cursor + WIDTH])
        if source is None:
            pending.append(raw[cursor])
            cursor += 1
            if len(pending) == 128:
                flush_literals(out, pending)
            continue
        flush_literals(out, pending)
        out.append(REF)
        out.extend(source.to_bytes(3, 'little'))
        cursor += WIDTH
        refs += 1
    flush_literals(out, pending)
    return bytes(out), refs


def decode(blob):
    if len(blob) < 8 or blob[:4] != MAGIC:
        raise ValueError('header')
    limit = int.from_bytes(blob[4:8], 'little')
    if limit > RAW_BYTES:
        raise ValueError('declared size')
    out = bytearray()
    pos = 8
    while len(out) < limit:
        if pos == len(blob):
            raise ValueError('missing token')
        tag = blob[pos]
        pos += 1
        if tag < REF:
            n = tag + 1
            if pos + n > len(blob) or len(out) + n > limit:
                raise ValueError('literal length')
            out.extend(blob[pos:pos + n])
            pos += n
        elif tag == REF:
            if pos + 3 > len(blob) or len(out) + WIDTH > limit:
                raise ValueError('reference length')
            start = int.from_bytes(blob[pos:pos + 3], 'little')
            pos += 3
            if start + WIDTH > len(out):
                raise ValueError('reference outside completed output')
            out.extend(out[start:start + WIDTH])
        else:
            raise ValueError('reserved token')
    if pos != len(blob):
        raise ValueError('trailing bytes')
    return bytes(out)


def codec_controls():
    unit = bytes(range(WIDTH))
    for raw in (b'', b'x', bytes(range(128)), bytes(range(256)), b'x' + unit * 5, unit + b'x' + unit):
        blob, refs = encode(raw)
        if decode(blob) != raw or (raw == unit + b'x' + unit and refs != 1):
            raise AssertionError('codec positive control')
    header = MAGIC + WIDTH.to_bytes(4, 'little')
    bad = {
        'short header': MAGIC,
        'oversize declaration': MAGIC + (RAW_BYTES + 1).to_bytes(4, 'little'),
        'future reference': header + bytes([REF, 0, 0, 0]),
        'partial reference': header + bytes([REF, 0]),
        'reserved token': header + bytes([255]),
        'short literal': header + bytes([31, 0]),
        'literal past declaration': header + bytes([32]) + bytes(33),
        'trailing byte': encode(unit)[0] + b'x',
    }
    for label, blob in bad.items():
        try:
            decode(blob)
        except ValueError:
            continue
        raise AssertionError(label)
    return list(bad)


def verdict(value):
    if value is None or isinstance(value, bool):
        return value is not False
    if isinstance(value, tuple) and value and isinstance(value[0], bool):
        return value[0]
    if isinstance(value, dict):
        for key in ('verified', 'valid', 'ok', 'accepted'):
            if isinstance(value.get(key), bool):
                return value[key]
    raise TypeError('unrecognized verifier return type')


class FoundWire(BaseException):
    """Stop the upstream driver after capturing a successful verifier call."""


def capture_fixture():
    # Run the upstream driver so its own fixture supplies keys, messages and proof.
    # Wrap verifier entry points only. The timed replay calls the original function.
    captured = {}

    def observe(fn):
        signature = inspect.signature(fn)

        @functools.wraps(fn)
        def wrapper(*args, **kwargs):
            bound = signature.bind(*args, **kwargs)
            wires = [k for k, v in bound.arguments.items() if isinstance(v, (bytes, bytearray, memoryview)) and len(v) == RAW_BYTES]
            result = fn(*args, **kwargs)
            if len(wires) == 1 and verdict(result):
                key = wires[0]
                raw = bytes(bound.arguments[key])

                def replay(candidate):
                    call = signature.bind(*args, **kwargs)
                    call.arguments[key] = candidate
                    return verdict(fn(*call.args, **call.kwargs))

                captured.update(raw=raw, replay=replay, entry=fn.__qualname__)
                raise FoundWire()
            return result
        return wrapper

    source = PROTOTYPE.read_bytes()
    tree = ast.parse(source, filename=str(PROTOTYPE))
    for node in tree.body:
        if isinstance(node, ast.FunctionDef) and any(word in node.name.lower() for word in ('verif', 'check_proof', 'validate_proof')):
            node.decorator_list.insert(0, ast.Name(id='_observe_wire', ctx=ast.Load()))
    ast.fix_missing_locations(tree)
    module = types.ModuleType('__main__')
    module.__file__ = str(PROTOTYPE)
    module._observe_wire = observe
    previous_main, previous_args = sys.modules['__main__'], sys.argv
    try:
        sys.modules['__main__'] = module
        sys.argv = [str(PROTOTYPE)]
        try:
            exec(compile(tree, str(PROTOTYPE), 'exec'), module.__dict__)
        except FoundWire:
            pass
        except SystemExit as exc:
            if exc.code not in (None, 0):
                raise
    finally:
        sys.modules['__main__'], sys.argv = previous_main, previous_args
    if not captured:
        raise RuntimeError('upstream driver exposed no successful verifier call with the archived wire size')
    return captured, hashlib.sha256(source).hexdigest()


def measure(fn, count):
    samples = []
    for _ in range(count):
        start = time.thread_time_ns()
        result = fn()
        samples.append(time.thread_time_ns() - start)
    return result, int(statistics.median(samples))


def main():
    negatives = codec_controls()
    fixture, source_hash = capture_fixture()
    raw, replay = fixture['raw'], fixture['replay']
    if not replay(raw):
        raise AssertionError('upstream positive replay failed')
    try:
        accepted_short = replay(raw[:-1])
    except (ValueError, IndexError, AssertionError, EOFError, OverflowError):
        accepted_short = False
    if accepted_short:
        raise AssertionError('upstream verifier accepted truncated proof')
    (blob, refs), encode_ns = measure(lambda: encode(raw), 1)
    restored, decode_ns = measure(lambda: decode(blob), 7)
    if restored != raw:
        raise AssertionError('wire mismatch')

    def full_verification():
        if not replay(decode(blob)):
            raise AssertionError('upstream verifier rejected reconstructed proof')

    _, end_to_end_ns = measure(full_verification, 3)
    print(json.dumps({
        'schema': 'sitoshi/stark-proof-backreference-trial/1',
        'prototype_sha256': source_hash, 'verifier_entry': fixture['entry'],
        'raw_sha256': hashlib.sha256(raw).hexdigest(), 'raw_bytes': len(raw),
        'encoded_sha256': hashlib.sha256(blob).hexdigest(), 'encoded_bytes_including_header': len(blob),
        'bytes_saved': len(raw) - len(blob), 'references': refs,
        'bytes_above_relay_proof_ceiling': len(blob) - RELAY_CEILING,
        'bytes_above_tree_parity_ceiling': len(blob) - TREE_PARITY,
        'encode_thread_ns': encode_ns, 'decode_median_thread_ns': decode_ns,
        'decode_and_verify_median_thread_ns': end_to_end_ns,
        'codec_refusals': negatives, 'upstream_truncation_refused': True,
        'scope': 'One measured proof. Comparisons use the archived carrier ceilings. The reference count includes repeated strings anywhere in the wire. Relay admission, consensus charging and proof-system soundness require separate evidence.'
    }, sort_keys=True))


if __name__ == '__main__':
    main()
