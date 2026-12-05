import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
N = 16
LAYERS = 7
FORS = 14 * (1 + 12) * N
PREFIX = N + FORS
WOTS = 35 * N
AUTH = 9 * N
SIGNATURE = PREFIX + LAYERS * (WOTS + AUTH)
TARGET = 50_000
MARKER = '// release-editor: slh128s-complete-fors-floor-v1'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def formal_checks():
    payments, overhead, saving = z3.Ints('payments overhead saving')
    entries = [z3.Int(f'layer_{j}_whole_wots_entries') for j in range(LAYERS)]
    # Separate layer dictionaries, complete WOTS+ entries, no external cache.
    # Every nonempty payment batch needs an entry in each layer. Give all
    # authentication nodes, addresses, references and framing away for free.
    conditions = [payments >= 1, overhead >= 0]
    conditions += [z3.And(count >= 1, count <= payments) for count in entries]
    size = payments * PREFIX + WOTS * z3.Sum(entries) + overhead
    results = {}

    def check(label, extra, expected):
        solver = z3.Solver()
        solver.add(*(conditions + extra))
        actual = solver.check()
        require(actual == expected, f'{label}: expected {expected}, got {actual}')
        results[label] = str(actual)

    check('below_formula_at_any_positive_count', [size < payments * PREFIX + LAYERS * WOTS], z3.unsat)
    check('at_least_16_payments_below_target', [payments >= 16, size < TARGET], z3.unsat)
    check('15_payments_fit_relaxed_accounting', [payments == 15, size < TARGET], z3.sat)
    check('16_payment_arithmetic_floor_attained_in_relaxation', [payments == 16, size == 50_768], z3.sat)
    check('saving_up_to_768_more_bytes_is_insufficient', [payments == 16, saving >= 0, saving <= 768, size - saving < TARGET], z3.unsat)
    check('saving_769_bytes_can_cross_relaxed_boundary', [payments == 16, size - 769 < TARGET], z3.sat)
    check('prefix_alone_exceeds_target_from_64', [payments >= 64, payments * PREFIX < TARGET], z3.unsat)
    return results


def signed_batch():
    algorithms = oqs.get_enabled_sig_mechanisms()
    names = ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple')
    # Require the FIPS 205 pure interface for this receipt.
    normalize = lambda s: ''.join(c for c in s.lower() if c.isalnum())
    accepted = {normalize(s) for s in names[:2]}
    accepted.add('slhdsasha2128spure')
    matches = [s for s in algorithms if normalize(s) in accepted]
    require(matches, f'FIPS 205 SHA2-128s pure mechanism missing: {[s for s in algorithms if "128s" in s.lower() and "sha2" in s.lower()]}')
    algorithm = matches[0]
    dictionaries = [set() for _ in range(LAYERS)]
    fixture = hashlib.sha256()
    with oqs.Signature(algorithm) as signer, oqs.Signature(algorithm) as verifier:
        key = signer.generate_keypair()
        require(len(key) == 32 and signer.details['length_signature'] == SIGNATURE == 7856, 'parameter mismatch')
        fixture.update(key)
        for index in range(16):
            message = hashlib.sha256(b'Sitoshi/SLH-complete-FORS-floor/v1' + index.to_bytes(4, 'big')).digest()
            signature = signer.sign(message)
            require(len(signature) == SIGNATURE and verifier.verify(message, signature, key), f'invalid fixture {index}')
            fixture.update(message + signature)
            offset = PREFIX
            for layer in range(LAYERS):
                block = signature[offset:offset + WOTS]
                require(len(block) == WOTS, 'short WOTS+ block')
                dictionaries[layer].add(block)
                offset += WOTS + AUTH
            require(offset == len(signature), 'trailing signature bytes')
        require(not verifier.verify(message + b'!', signature, key), 'changed-message control accepted')
    counts = [len(items) for items in dictionaries]
    floor = 16 * PREFIX + sum(counts) * WOTS
    require(50_768 <= floor <= 16 * SIGNATURE, 'observed dictionary floor outside model')
    return {'algorithm': algorithm, 'fixture_sha256': fixture.hexdigest(), 'accepted_payments': 16,
            'distinct_whole_wots_per_layer': counts, 'fixture_floor_bytes': floor,
            'fixture_bytes_to_remove_to_reach_49999': floor - (TARGET - 1)}


def objects_in(value):
    if isinstance(value, dict):
        yield value
        for item in value.values():
            yield from objects_in(item)
    elif isinstance(value, list):
        for item in value:
            yield from objects_in(item)


def replay(filename, expected):
    output = subprocess.run([sys.executable, str(FORMAL / filename)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, check=True, timeout=120).stdout
    decoder = json.JSONDecoder()
    # Prior scripts may print progress before their single- or multi-line JSON.
    for offset, character in enumerate(output):
        if character != '{':
            continue
        try:
            value, _ = decoder.raw_decode(output, offset)
        except ValueError:
            continue
        if any(all(obj.get(k) == v for k, v in expected.items()) for obj in objects_in(value)):
            return {'script': filename, 'matched': expected}
    raise RuntimeError(f'{filename}: historical fields missing from successful replay')


def checked_archive():
    section = '''// release-editor: slh128s-complete-fors-floor-v1
== SLH-DSA payments with complete FORS signatures

Turn 1099 reconstructed the ordinary signatures for 1,024 same-key payments. Its batch payload occupied 7,569,654 bytes against 8,044,544 ordinary signature bytes. Decoding and stock verification took a median 522.8256995 ms on one core. Ordinary verification took 442.8000005 ms. These medians describe the measured batch. Consensus work accounting still uses the ordinary debit.

Consider a self-contained batch that transmits the 16-byte randomizer and the complete 2,912-byte FORS signature separately for every payment. Suppose the wallet can share whole WOTS+ signatures within each hypertree layer. Even granting free authentication paths, free references and free framing, each nonempty layer needs at least one 560-byte WOTS+ entry. The resulting lower bound is 2,928 bytes per payment plus 3,920 bytes for seven layers. At 16 payments this gives 50,768 bytes. Reaching 49,999 bytes requires removing at least 769 more bytes from the material counted here. At 64 payments the randomizers and FORS signatures alone occupy 187,392 bytes.

The Z3 check covers every positive batch size under these encoding rules. Its 15-payment satisfiability control establishes arithmetic feasibility in the relaxed model. A fresh 16-payment liboqs check counts distinct whole WOTS+ signatures within each layer. Schemes that reconstruct FORS data, compress entries internally or use another proof system require separate accounting.
'''
    original = DRAFT.read_bytes()
    current = original.decode('utf-8')
    normalized = current.replace('\r\n', '\n')
    if MARKER in normalized:
        require(normalized.count(MARKER) == 1 and section in normalized, 'archive marker content differs')
        candidate = original
    else:
        newline = '\r\n' if '\r\n' in current else '\n'
        candidate = original + ('\n\n' + section).replace('\n', newline).encode('utf-8')
    with tempfile.TemporaryDirectory() as tmp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            scratch = Path(handle.name)
        try:
            scratch.write_bytes(candidate)
            preview = Path(tmp) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(scratch), str(preview)], cwd=ROOT, check=True, timeout=120)
            require(preview.read_bytes().startswith(b'%PDF-'), 'draft preview missing')
            require(DRAFT.read_bytes() == original, 'archival draft changed during verification')
            if candidate != original:
                os.chmod(scratch, DRAFT.stat().st_mode & 0o777)
                os.replace(scratch, DRAFT)
        finally:
            scratch.unlink(missing_ok=True)
    return sha(candidate)


def main():
    require(sha(PUBLIC.read_bytes()) == PUBLIC_SHA, 'public v0.7 digest mismatch')
    checks = formal_checks()
    batch = signed_batch()
    history = [replay('release_pq_frame_overhead_z3.py', {'verified_frame_bytes': 286, 'turn_938_count': 28, 'turn_938_unused_bytes': 184}),
               replay('release_ots_key_reference_scope_z3.py', {'inputs': 16, 'distinct_fixture_digests': 16, 'admitted_key_counts_for_distinct_digests': [16]})]
    archived = checked_archive()
    print(json.dumps({'status': 'PASS', 'z3_version': z3.get_version_string(), 'checks': checks,
                      'relaxed_floor_bytes': {n: n * PREFIX + LAYERS * WOTS for n in (16, 64, 256, 1024)},
                      'fresh_signed_batch': batch, 'historical_replays': history,
                      'archival_typst_sha256': archived, 'public_v07_sha256': PUBLIC_SHA}, sort_keys=True))


if __name__ == '__main__':
    main()
