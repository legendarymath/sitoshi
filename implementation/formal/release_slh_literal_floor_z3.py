"""Replay a literal-dictionary byte bound and an independent SIT-BIP-0413 input-weight bound."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
WORD = 16
FORS_TREES, FORS_HEIGHT = 14, 12
LAYERS, XMSS_HEIGHT, WOTS_LEN = 7, 9, 35
BUDGET = 50 * 1024
BEGIN = '// BEGIN release_slh_literal_floor_z3'
END = '// END release_slh_literal_floor_z3'


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def pure_algorithm():
    for name in oqs.get_enabled_sig_mechanisms():
        normalized = ''.join(c for c in name.lower() if c.isalnum())
        if normalized in {'slhdsapuresha2128s', 'slhdsasha2128s'}:
            return name
    raise RuntimeError('pure SLH-DSA-SHA2-128s unavailable')


def loaded_oqs():
    # Reopen the exact shared object used by the Python binding on the Linux pod.
    paths = {line.split()[-1] for line in Path('/proc/self/maps').read_text().splitlines()}
    matches = [p for p in paths if p.startswith('/') and Path(p).name.split('.so')[0] == 'liboqs' and '.so' in Path(p).name]
    require(len(matches) == 1, f'expected one loaded liboqs shared object, found {matches}')
    return ctypes.CDLL(matches[0])


def fixture(algorithm, lib):
    # Test-only reproducible random stream. This program runs in its own process.
    callback_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)
    counter = 0

    @callback_type
    def test_bytes(address, size):
        nonlocal counter
        seed = b'Sitoshi/release/SLH-literal-floor/fixture1' + counter.to_bytes(8, 'big')
        counter += 1
        ctypes.memmove(address, hashlib.shake_256(seed).digest(size), size)

    lib.OQS_randombytes_custom_algorithm.argtypes = [callback_type]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ctypes.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ctypes.c_int
    rows = []
    lib.OQS_randombytes_custom_algorithm(test_bytes)
    try:
        for owner in range(4):
            with oqs.Signature(algorithm) as signer:
                public = bytes(signer.generate_keypair())
                for payment in range(4):
                    msg = hashlib.sha256(b'Sitoshi/SLH/payment' + bytes([owner, payment])).digest()
                    sig = bytes(signer.sign(msg))
                    require(signer.verify(msg, sig, public), 'valid signature rejected')
                    require(not signer.verify(bytes([msg[0] ^ 1]) + msg[1:], sig, public), 'changed payment verified')
                    rows.append((public, msg, sig))
    finally:
        require(lib.OQS_randombytes_switch_algorithm(b'system') == 0, 'restore system RNG')
    require(counter > 0, 'test RNG was bypassed')
    require(len({p for p, _, _ in rows}) == 4 and len({m for _, m, _ in rows}) == 16, 'fixture identities')
    return rows


def solve(constraints, expected):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'expected {expected}, got {result}')
    return str(result)


def bounds(rows):
    fors_words = FORS_TREES * (1 + FORS_HEIGHT)
    sig_bytes = WORD * (1 + fors_words + LAYERS * (WOTS_LEN + XMSS_HEIGHT))
    words = set()
    transcript = hashlib.sha256()
    for public, message, sig in rows:
        require(len(public) == 32 and len(sig) == sig_bytes == 7856, 'wire layout mismatch')
        transcript.update(public + message + sig)
        # Skip R. Take all FORS words and the WOTS+ signature in the bottom XMSS layer.
        stop = WORD * (1 + fors_words + WOTS_LEN)
        words.update(sig[i:i + WORD] for i in range(WORD, stop, WORD))
    distinct = len(words)
    floor = WORD * distinct
    entries, size = z3.Ints('entries size')
    dictionary = [entries >= distinct, size >= WORD * entries]
    tight = solve(dictionary + [size == floor], z3.sat)
    below = solve(dictionary + [size < floor], z3.unsat)
    budget_test = solve(dictionary + [size <= BUDGET], z3.unsat if floor > BUDGET else z3.sat)
    owners, weight = z3.Ints('owners weight')
    # A native witness input consumes at least 36 outpoint bytes, one empty-script
    # length byte and four sequence bytes. Count only those and its raw signature.
    partial_per_owner = 4 * (36 + 1 + 4) + sig_bytes
    capacity = [owners >= 1, weight >= owners * partial_per_owner, weight <= 4 * 10000]
    return {'fixture_sha256': transcript.hexdigest(), 'distinct_selected_words': distinct,
            'selected_word_occurrences': len(rows) * (fors_words + WOTS_LEN),
            'signature_bytes': sig_bytes, 'literal_floor_bytes': floor, 'budget_bytes': BUDGET,
            'dictionary_z3': {'literal_floor_attainable_before_overhead': tight, 'below_floor': below, 'within_budget_before_overhead': budget_test},
            'r3_partial_wu_per_owner': partial_per_owner, 'r3_five_owner_partial_wu': 5 * partial_per_owner,
            'r3_z3': {'five_or_more': solve(capacity + [owners >= 5], z3.unsat), 'four_partial': solve(capacity + [owners == 4], z3.sat)}}


def archive(r):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    text = original.decode('utf-8')
    floor = r['literal_floor_bytes']
    relation = 'exceeding' if floor > BUDGET else ('meeting' if floor == BUDGET else 'falling below')
    section = f'''{BEGIN}
== What a literal dictionary must carry for sixteen SLH-DSA payments

Four independent keys each signed four distinct payment digests using pure SLH-DSA-SHA2-128s. Each {r['signature_bytes']}-byte signature verified against its payment and failed against a changed payment. Two deterministic runs reproduced every public key and signature. The public transcript digest is `{r['fixture_sha256']}`.

The FORS portion and the bottom-layer WOTS+ signature contained {r['distinct_selected_words']} distinct aligned 16-byte words across the batch. A self-contained dictionary that represents each of these words by a verbatim entry needs at least {floor} bytes for those entries alone, {relation} the 51,200-byte budget. References, framing, and the remaining signature components can add bytes. This bound applies to this fixture and encoding. Schemes that derive words, share substrings, or prove verification require separate measurements.

SIT-BIP-0413 R3 has a separate limit when each owner supplies a complete SLH-DSA signature. Its raw signature and 41 stripped input bytes already consume {r['r3_partial_wu_per_owner']} WU per owner. Five owners require at least {r['r3_five_owner_partial_wu']} WU before counting any outputs or witness framing. Z3 excludes five under the modeled 40,000 WU TRUC parent limit. Turn 963 supplied the positive case with four owners at 8,377 vB. The R2 relay-anchor veto remains under review.
{END}'''
    require(text.count(BEGIN) == text.count(END) and text.count(BEGIN) <= 1, 'ambiguous archive markers')
    if BEGIN in text:
        start = text.index(BEGIN)
        finish = text.index(END, start) + len(END)
        updated = text[:start] + section + text[finish:]
    else:
        updated = text.rstrip() + '\n\n' + section + '\n'
    with tempfile.TemporaryDirectory(dir=draft.parent) as tmp:
        # Keep the Typst source beside its original so relative includes resolve.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(updated.encode('utf-8'))
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'draft.pdf')], cwd=ROOT, check=True)
            require(draft.read_bytes() == original, 'draft changed during typesetting')
            if candidate.read_bytes() != original:
                candidate.chmod(stat.S_IMODE(draft.stat().st_mode))
                os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    algorithm = pure_algorithm()
    lib = loaded_oqs()
    rows = fixture(algorithm, lib)
    require(rows == fixture(algorithm, lib), 'public fixture replay diverged')
    result = bounds(rows)
    if args.record:
        archive(result)
    print(json.dumps({'status': 'PASS', 'algorithm': algorithm, 'archive_recorded': args.record, **result}, sort_keys=True))


if __name__ == '__main__':
    main()
