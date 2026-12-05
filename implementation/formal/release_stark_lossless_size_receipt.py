"""Measure lossless encodings of the two-input prototype proof on RunPod."""
import argparse
import contextlib
import dis
import hashlib
import io
import json
import lzma
import os
from pathlib import Path
import runpy
import stat
import subprocess
import sys
import tempfile
import zlib

ROOT = Path(__file__).resolve().parents[2]
PROTOTYPE = ROOT / 'implementation/crypto/stark_pq_agg_proto.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RAW_BYTES = 578212
RELAY_CEILING = 399279
TREE_CEILING = 3769
LABEL = '<release-stark-lossless-size>'
FORMAL = ('release_stark_proof_size_frontier_z3.py', 'release_0103_replacement_fee_z3.py')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replay_models():
    rows = []
    for name in FORMAL:
        path = Path(__file__).with_name(name)
        result = subprocess.run([sys.executable, str(path)], cwd=ROOT, capture_output=True, timeout=90)
        if result.returncode:
            raise RuntimeError(f'{name} failed: {(result.stdout + result.stderr)[-2000:]!r}')
        rows.append({'file': name, 'source_sha256': digest(path.read_bytes()), 'stdout_sha256': digest(result.stdout)})
    return rows


def successful_result(value):
    if value is True:
        return True
    if isinstance(value, tuple) and value and value[0] is True:
        return True
    if isinstance(value, dict):
        flags = [value[k] for k in ('valid', 'ok', 'verified', 'accepted') if k in value]
        return bool(flags) and all(flag is True for flag in flags)
    return False


def capture_proof():
    # Collect wire bytes at the existing verifier interface. Trace callbacks never
    # change the proof, statement, verifier result, or prototype source file.
    target = str(PROTOTYPE)
    pending = {}
    explicit = {}
    normal_void = {}
    produced = set()
    observed = set()

    def remember_producer(value):
        values = value.values() if isinstance(value, dict) else value if isinstance(value, tuple) else (value,)
        for item in values:
            if isinstance(item, (bytes, bytearray, memoryview)) and len(item) == RAW_BYTES:
                produced.add(digest(bytes(item)))

    def observe(frame, event, result):
        if event not in ('call', 'return') or frame.f_code.co_filename != target:
            return
        code = frame.f_code
        name = code.co_name.lower()
        if event == 'return' and any(s in name for s in ('prov', 'proof', 'serializ', 'encode', 'pack')):
            remember_producer(result)
        if 'verif' not in name:
            return
        key = id(frame)
        if event == 'call':
            observed.add(name)
            for arg in code.co_varnames[:code.co_argcount + code.co_kwonlyargcount]:
                value = frame.f_locals[arg]
                if isinstance(value, (bytes, bytearray, memoryview)) and len(value) == RAW_BYTES:
                    pending[key] = (name, arg, bytes(value))
                    break
        elif key in pending:
            name, arg, blob = pending.pop(key)
            if successful_result(result):
                explicit.setdefault(digest(blob), (name, arg, blob))
            elif result is None and frame.f_lasti >= 0:
                # A normal void return is distinguishable from an exception unwind.
                # It is usable only with a byte-identical producer result below.
                opcode = dis.opname[code.co_code[frame.f_lasti]]
                if opcode in ('RETURN_VALUE', 'RETURN_CONST'):
                    normal_void.setdefault(digest(blob), (name, arg, blob))

    args, search, previous = sys.argv, sys.path[:], sys.getprofile()
    output = io.StringIO()
    try:
        sys.argv = [target]
        sys.path.insert(0, str(PROTOTYPE.parent))
        with contextlib.redirect_stdout(output):
            sys.setprofile(observe)
            try:
                runpy.run_path(target, run_name='__main__')
            except SystemExit as stop:
                if stop.code not in (None, 0):
                    raise
    finally:
        sys.setprofile(previous)
        sys.argv = args
        sys.path[:] = search
    matches = explicit or {k: v for k, v in normal_void.items() if k in produced}
    if len(matches) != 1:
        raise RuntimeError(f'Expected one identifiable two-input proof, found {len(matches)}. Verifier functions: {sorted(observed)}. Prototype output tail: {output.getvalue()[-800:]}')
    name, arg, blob = next(iter(matches.values()))
    return blob, {'function': name, 'argument': arg, 'evidence': 'explicit verifier success' if explicit else 'producer output and normal verifier return', 'prototype_sha256': digest(PROTOTYPE.read_bytes())}


def measure(blob):
    encodings = [('zlib-wrapped DEFLATE level 9', zlib.compress(blob, 9), zlib.decompress), ('XZ preset 6', lzma.compress(blob, format=lzma.FORMAT_XZ, preset=6), lzma.decompress)]
    rows = []
    for name, encoded, decode in encodings:
        if decode(encoded) != blob:
            raise ValueError(f'{name} failed the byte-for-byte round trip')
        size = len(encoded)
        rows.append({'codec': name, 'bytes': size, 'sha256': digest(encoded), 'standard_relay_headroom_bytes': RELAY_CEILING - size, 'tree_parity_headroom_bytes': TREE_CEILING - size})
    return rows


def archive(receipt):
    original = DRAFT.read_bytes()
    source = original.decode('utf-8')
    if source.count(LABEL) > 1:
        raise ValueError('Duplicate archive heading')
    if LABEL in source:
        return {'status': 'prior measurement already archived'}
    first, second = receipt['encodings']
    section = f'\n\n== Lossless encoding of the two-input HORS/FRI proof {LABEL}\nThe prototype supplied {RAW_BYTES:,} proof bytes to its verifier. On that sample, {first["codec"]} produced {first["bytes"]:,} bytes and {second["codec"]} produced {second["bytes"]:,} bytes. Both decoded to the original proof byte for byte. The SHA-256 of the measured proof was `{receipt["proof_sha256"]}`.\n\nTurn 392 gives two comparison points for the existing transaction framing. A proof of at most {RELAY_CEILING:,} bytes fits the standard transaction weight limit. At most {TREE_CEILING:,} bytes matches the two-input tree sweep. The codec lengths include their stream headers. A compressed on-chain format would also need a specified decoder, resource limits and a verification cost measurement. The council rejection applies to the measured raw encoding.\n'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
        staged = Path(temp) / 'candidate.typ'
        pdf = Path(temp) / 'private.pdf'
        # Keep relative includes anchored at the same directory as the real draft.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as sibling:
            candidate = Path(sibling.name)
        try:
            staged.write_bytes(original + section.encode('utf-8'))
            candidate.write_bytes(staged.read_bytes())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True, timeout=90)
            query = subprocess.check_output(['typst', 'query', '--root', str(ROOT), str(candidate), LABEL], cwd=ROOT, timeout=90)
            if len(json.loads(query)) != 1 or not pdf.read_bytes().startswith(b'%PDF-'):
                raise ValueError('Private draft heading or PDF check failed')
            if DRAFT.read_bytes() != original:
                raise RuntimeError('Draft changed during compilation; retry against the latest draft')
            candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
            os.replace(candidate, DRAFT)
            return {'status': 'private draft updated', 'draft_sha256': digest(DRAFT.read_bytes()), 'private_pdf_sha256': digest(pdf.read_bytes())}
        finally:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    options = parser.parse_args()
    models = replay_models()
    blob, capture = capture_proof()
    receipt = {'schema': 'sitoshi/release/stark-lossless-size/1', 'proof_bytes': len(blob), 'proof_sha256': digest(blob), 'capture': capture, 'encodings': measure(blob), 'formal_replays': models, 'standard_relay_ceiling_bytes': RELAY_CEILING, 'tree_parity_ceiling_bytes': TREE_CEILING, 'public_release_requested': False}
    if options.archive:
        receipt['archive'] = archive(receipt)
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
