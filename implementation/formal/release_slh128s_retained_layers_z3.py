"""Measure retained SLH-DSA layers on a repeatable public test fixture.

Run normally for a read-only replay. --update-archive also compile-checks and
installs the measured table in the working Typst draft. No public PDF is built.
"""
import argparse
import ctypes as ct
import ctypes.util
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
ALG = b'SLH_DSA_PURE_SHA2_128S'
N, LAYERS, RANDOMIZER, FORS, WOTS, NODE, HEIGHT = 16, 7, 16, 2912, 560, 16, 9
LAYER = WOTS + HEIGHT * NODE
SIG = RANDOMIZER + FORS + LAYERS * LAYER
LIMIT = 49999
MAGIC = b'SLC1'
BEGIN = '// BEGIN measured-slh128s-retained-layers-v1'
END = '// END measured-slh128s-retained-layers-v1'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def solver_check(expected, *terms):
    solver = z3.Solver()
    solver.add(*terms)
    result = solver.check()
    check(result == expected, f'expected {expected}, received {result}')
    return str(result)


class StockFixture:
    """A standalone process using liboqs's public C API and test-only randomness."""
    def __init__(self):
        library = ctypes.util.find_library('oqs') or '/usr/local/lib/liboqs.so'
        self.lib = ct.CDLL(library)
        self.counter = 0
        self.random_type = ct.CFUNCTYPE(None, ct.c_void_p, ct.c_size_t)
        self.callback = self.random_type(self.fill_public_test_bytes)
        p, n = ct.c_void_p, ct.c_size_t
        signatures = {
            'OQS_init': (None, []),
            'OQS_version': (ct.c_char_p, []),
            'OQS_SIG_new': (p, [ct.c_char_p]),
            'OQS_SIG_free': (None, [p]),
            'OQS_randombytes_custom_algorithm': (None, [self.random_type]),
            'OQS_SIG_keypair': (ct.c_int, [p, p, p]),
            'OQS_SIG_sign': (ct.c_int, [p, p, ct.POINTER(n), p, n, p]),
            'OQS_SIG_verify': (ct.c_int, [p, p, n, p, n, p]),
        }
        for name, (result, args) in signatures.items():
            function = getattr(self.lib, name)
            function.argtypes, function.restype = args, result
        self.lib.OQS_init()
        self.handle = self.lib.OQS_SIG_new(ALG)
        check(self.handle, f'liboqs did not enable {ALG!r}')
        self.lib.OQS_randombytes_custom_algorithm(self.callback)

    def fill_public_test_bytes(self, output, size):
        tag = b'Sitoshi public SLH retained-layer test v1/'
        block = hashlib.shake_256(tag + self.counter.to_bytes(8, 'big')).digest(size)
        self.counter += 1
        ct.memmove(output, block, size)

    def generate(self):
        self.counter = 0
        pk, sk = ct.create_string_buffer(32), ct.create_string_buffer(64)
        check(self.lib.OQS_SIG_keypair(self.handle, pk, sk) == 0, 'key generation failed')
        messages = [hashlib.sha256(b'Sitoshi payment fixture v1/' + bytes([i])).digest() for i in range(N)]
        signed = []
        for message in messages:
            out, size = ct.create_string_buffer(SIG), ct.c_size_t()
            rc = self.lib.OQS_SIG_sign(self.handle, out, ct.byref(size), message, len(message), sk)
            check(rc == 0 and size.value == SIG, 'unexpected signature size or signing error')
            signed.append(out.raw)
        check(self.counter > 0, 'public fixture RNG was unused')
        return pk.raw, messages, signed

    def verify(self, pk, message, signature):
        return self.lib.OQS_SIG_verify(self.handle, message, len(message), signature, len(signature), pk) == 0


def encode_column(values):
    literal = b'\x00' + b''.join(values)
    first, body, mask = {}, bytearray(), 0
    for slot, value in enumerate(values):
        if value in first:
            mask |= 1 << slot
            body.append(first[value])
        else:
            first[value] = slot
            body.extend(value)
    shared = b'\x01' + mask.to_bytes(2, 'little') + body
    return shared if len(shared) < len(literal) else literal


def encode(signed, cut):
    frame = bytearray(MAGIC + bytes([cut]))
    frame.extend(b''.join(s[:RANDOMIZER] for s in signed))
    literal_floor = len(frame)
    for layer in range(cut, LAYERS):
        offset = RANDOMIZER + FORS + layer * LAYER
        for width in [WOTS] + [NODE] * HEIGHT:
            values = [s[offset:offset + width] for s in signed]
            literal_floor += len(set(values)) * width
            frame.extend(encode_column(values))
            offset += width
    return bytes(frame), literal_floor


def decode(frame):
    pos = 0
    def take(size):
        nonlocal pos
        end = pos + size
        check(end <= len(frame), 'truncated frame')
        value, pos = frame[pos:end], end
        return value
    check(take(4) == MAGIC, 'frame magic')
    cut = take(1)[0]
    check(cut <= LAYERS, 'tree boundary')
    randomizers = [take(RANDOMIZER) for _ in range(N)]
    suffix = [bytearray() for _ in range(N)]
    for _ in range(cut, LAYERS):
        for width in [WOTS] + [NODE] * HEIGHT:
            mode = take(1)[0]
            check(mode in (0, 1), 'column mode')
            mask = int.from_bytes(take(2), 'little') if mode else 0
            column = []
            for slot in range(N):
                if mask & (1 << slot):
                    prior = take(1)[0]
                    check(prior < slot, 'reference must point to a previous payment')
                    value = column[prior]
                else:
                    value = take(width)
                column.append(value)
                suffix[slot].extend(value)
    check(pos == len(frame), 'trailing frame data')
    return cut, randomizers, suffix


def measure():
    stock = StockFixture()
    try:
        pk, messages, signed = stock.generate()
        check((pk, messages, signed) == stock.generate(), 'fixture failed exact regeneration')
        check(all(not stock.verify(pk, messages[(i + 1) % N], s) for i, s in enumerate(signed)), 'changed-message control')
        rows = []
        for cut in range(LAYERS + 1):
            frame, floor = encode(signed, cut)
            parsed, randomizers, tails = decode(frame)
            check(parsed == cut, 'cut mismatch')
            offset = RANDOMIZER + FORS + cut * LAYER
            for i, original in enumerate(signed):
                rebuilt = randomizers[i] + original[RANDOMIZER:offset] + bytes(tails[i])
                check(rebuilt == original and stock.verify(pk, messages[i], rebuilt), 'signature replay failed')
            size = len(frame)
            check(floor <= size, 'literal floor exceeded measured size')
            proof = z3.Int('proof_and_framing')
            left = LIMIT - size
            fits = [proof >= 0, size + proof <= LIMIT]
            if left >= 0:
                solver_check(z3.sat, *fits, proof == left)
                solver_check(z3.unsat, *fits, proof >= left + 1)
            else:
                solver_check(z3.unsat, *fits)
            rows.append(dict(covered_lower_layers=cut, retained_upper_layers=LAYERS-cut,
                             per_column_literal_floor_bytes=floor, frame_bytes=size,
                             max_proof_and_framing_bytes=left if left >= 0 else None,
                             over_budget_bytes=max(0, -left), frame_sha256=digest(frame)))
        check(rows[-1]['frame_bytes'] == 5 + N * RANDOMIZER, 'empty suffix control')
        check(all(a['frame_bytes'] > b['frame_bytes'] for a, b in zip(rows, rows[1:])), 'layers must add bytes')
        return dict(liboqs=stock.lib.OQS_version().decode(), algorithm=ALG.decode(),
                    corpus_sha256=digest(pk + b''.join(m + s for m, s in zip(messages, signed))), rows=rows)
    finally:
        stock.lib.OQS_SIG_free(stock.handle)


def last_pass(output):
    decoder = json.JSONDecoder()
    for line_start in reversed([0] + [i + 1 for i, c in enumerate(output) if c == '\n']):
        if output[line_start:line_start + 1] != '{':
            continue
        try:
            obj, _ = decoder.raw_decode(output, line_start)
        except ValueError:
            continue
        if isinstance(obj, dict) and obj.get('status') == 'PASS' and 'relaxed_floor_bytes' in obj:
            return obj
    raise RuntimeError('completed replay had no Turn 1102 PASS receipt: ' + output[-1800:])


def historical_replay():
    # The historical verifier also exercises the Sitoshi OTS reference rule.
    # Give its historical archive-writing code a disposable repository copy.
    with tempfile.TemporaryDirectory(prefix='sitoshi-layer-replay-') as tmp:
        mirror = Path(tmp) / 'repo'
        for name in ('implementation', 'specs', 'benchmarks', 'site/data'):
            src = ROOT / name
            if src.is_dir():
                shutil.copytree(src, mirror / name, ignore=shutil.ignore_patterns('__pycache__', '.git'))
        script = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
        proc = subprocess.run([sys.executable, script], cwd=mirror, capture_output=True, text=True, timeout=90)
        check(proc.returncode == 0, 'Turn 1102 replay failed: ' + proc.stderr[-2000:] + proc.stdout[-1200:])
        obj = last_pass(proc.stdout)
        counts = (16, 64, 256, 1024)
        expected = {str(n): n * (RANDOMIZER + FORS) + LAYERS * WOTS for n in counts}
        check(obj['relaxed_floor_bytes'] == expected, 'complete-FORS floor drift')
        lookup = {row['script']: row['matched'] for row in obj['historical_replays']}
        check(lookup['release_ots_key_reference_scope_z3.py']['admitted_key_counts_for_distinct_digests'] == [16], 'OTS distinct-digest scope drift')
        check(lookup['release_pq_frame_overhead_z3.py']['verified_frame_bytes'] == 286, 'PQ frame drift')
        return dict(complete_fors_floor_bytes=expected, prior_formal_checks=lookup)


def update_archive(result):
    rows = result['rows']
    fields = ['[Lower layers covered]', '[Upper layers retained]', '[Frame (B)]', '[Available for proof and framing (B)]']
    for row in rows:
        left = row['max_proof_and_framing_bytes']
        budget = str(left) if left is not None else 'Over by ' + str(row['over_budget_bytes'])
        fields.extend(f'[{value}]' for value in (row['covered_lower_layers'], row['retained_upper_layers'], row['frame_bytes'], budget))
    section = '\n'.join([BEGIN, '=== SLH-DSA proof budget for sixteen same-key payments',
        'Turn 1102 measured a 50,768-byte floor when every payment keeps its complete FORS signature. The table assigns FORS and the indicated lower hypertree layers to a future proof. It measures the remaining frame for sixteen fixed, ordered messages under one public key.',
        'The frame includes a five-byte header, sixteen randomizers, and literal or backward-reference columns for the retained WOTS+ signatures and authentication nodes. The public key and ordered messages are supplied separately. Each available budget equals 49,999 bytes minus the measured frame.',
        '#table(columns: 4, ' + ', '.join(fields) + ')',
        'The replay restored the omitted bytes from the fixture and verified every reconstructed signature with liboqs. A prover must still bind the omitted computation to the messages, key, tree positions and retained layers. Transaction framing, proof size and verifier time require separate measurements.',
        'Fixture SHA-256: #raw("' + result['corpus_sha256'] + '").', END])
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in source else '\n'
    section = section.replace('\n', newline)
    check(source.count(BEGIN) == source.count(END) and source.count(BEGIN) <= 1, 'ambiguous archive markers')
    if BEGIN in source:
        start = source.index(BEGIN)
        end = source.index(END, start) + len(END)
        updated = source[:start] + section + source[end:]
    else:
        updated = source + newline * 2 + section + newline
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
        path = Path(staged.name)
    try:
        path.write_bytes(updated.encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=45)
        check(DRAFT.read_bytes() == original, 'working draft changed during compile')
        if updated != source:
            os.chmod(path, stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(path, DRAFT)
        return digest(updated.encode('utf-8'))
    finally:
        path.unlink(missing_ok=True)


def main():
    args = argparse.ArgumentParser()
    args.add_argument('--update-archive', action='store_true')
    options = args.parse_args()
    check(SIG == 7856, 'SLH-DSA parameter mismatch')
    history = historical_replay()
    result = measure()
    result.update(historical_replay=history, z3_version=z3.get_version_string(), payments=N,
                  fixture_regenerations=2, retained_layer_stock_checks=N * (LAYERS + 1),
                  changed_message_rejections=N, limit_bytes=LIMIT)
    if options.update_archive:
        result['archival_typst_sha256'] = update_archive(result)
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
