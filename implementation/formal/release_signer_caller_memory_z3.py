import argparse
import ctypes as ct
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_HASH = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
BUDGET = 32 * 1024
DIGEST = hashlib.sha256(b'Sitoshi caller memory fixture v1').digest()
SCHEMES = (
    (('ML-DSA-44',), 1312, 2420),
    (('Falcon-padded-512',), 897, 666),
    (('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s', 'SPHINCS+-SHA2-128s-simple'), 32, 7856),
)
REPLAYS = {
    'migration_destination_binding_z3.py': (
        'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
        '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'),
    'release_oversize_accounting_z3.py': (
        '956a024be58c2b2c47c39f5d4f3f299d4db8fa1db469404d786c3e5626af9a62',
        'fbf3e32fd11408bdfa4a0dc4cc63901cb4d3a4eac705d2cbd37a7cf06ca016fb'),
}
BEGIN = '// BEGIN release_signer_caller_memory_z3'
END = '// END release_signer_caller_memory_z3'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def loaded_liboqs():
    # Use the library that supplied the Python wrapper's length metadata.
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(None, 5)
        if len(fields) == 6:
            path = Path(fields[5])
            if path.name == 'liboqs.so' or path.name.startswith('liboqs.so.'):
                paths.add(path.resolve())
    require(len(paths) == 1, f'Expected one loaded liboqs shared object, found {paths}')
    path = paths.pop()
    lib = ct.CDLL(str(path))
    ptr, size = ct.c_void_p, ct.c_size_t
    signatures = {
        'OQS_SIG_new': ([ct.c_char_p], ptr),
        'OQS_SIG_free': ([ptr], None),
        'OQS_SIG_keypair': ([ptr, ptr, ptr], ct.c_int),
        'OQS_SIG_sign': ([ptr, ptr, ct.POINTER(size), ptr, size, ptr], ct.c_int),
        'OQS_SIG_verify': ([ptr, ptr, size, ptr, size, ptr], ct.c_int),
    }
    for name, (args, result) in signatures.items():
        function = getattr(lib, name)
        function.argtypes = args
        function.restype = result
    return lib, sha(path.read_bytes())


def packing_check(lengths):
    remaining = BUDGET - sum(lengths)
    require(remaining >= 0, 'Four caller buffers exceed the test arena')
    results = []
    for extra, expected in ((remaining, z3.sat), (remaining + 1, z3.unsat)):
        sizes = [*lengths, extra]
        starts = [z3.Int(f'start_{i}') for i in range(len(sizes))]
        solver = z3.SolverFor('QF_LIA')
        for i, (start, size) in enumerate(zip(starts, sizes)):
            solver.add(start >= 0, start + size <= BUDGET)
            for j in range(i):
                solver.add(z3.Or(start + size <= starts[j], starts[j] + sizes[j] <= start))
        result = solver.check()
        require(result == expected, f'Unexpected placement result for {extra} bytes: {result}')
        results.append(str(result))
    return remaining, results


def measure(lib, enabled, aliases, expected_pk, expected_sig):
    name = next((item for item in aliases if item in enabled), None)
    require(name is not None, f'No enabled backend for {aliases}')
    with oqs.Signature(name) as mechanism:
        details = dict(mechanism.details)
    pk = int(details['length_public_key'])
    sk = int(details['length_secret_key'])
    capacity = int(details['length_signature'])
    require(pk == expected_pk and sk > 0 and capacity == expected_sig, f'Unexpected sizes for {name}')
    lengths = [pk, sk, len(DIGEST), capacity]
    live = sum(lengths)
    remaining, results = packing_check(lengths)
    # The marker bytes are test instrumentation outside the four-buffer payload.
    guard = 64
    slab = (ct.c_ubyte * (guard + live + guard))()
    ct.memset(ct.addressof(slab), 0xA5, ct.sizeof(slab))
    public = ct.addressof(slab) + guard
    secret = public + pk
    message = secret + sk
    signature = message + len(DIGEST)
    ctx = lib.OQS_SIG_new(name.encode('ascii'))
    require(ctx, f'OQS_SIG_new failed for {name}')
    try:
        require(lib.OQS_SIG_keypair(ctx, public, secret) == 0, f'Key generation failed for {name}')
        ct.memmove(message, DIGEST, len(DIGEST))
        written = ct.c_size_t(0)
        result = lib.OQS_SIG_sign(ctx, signature, ct.byref(written), message, len(DIGEST), secret)
        require(result == 0 and written.value == capacity, f'Unexpected signature length for {name}')
        require(ct.string_at(message, len(DIGEST)) == DIGEST, 'Signing changed the payment digest')
        require(lib.OQS_SIG_verify(ctx, message, len(DIGEST), signature, written.value, public) == 0, f'Positive verification failed for {name}')
        slab[guard + pk + sk] ^= 1
        require(lib.OQS_SIG_verify(ctx, message, len(DIGEST), signature, written.value, public) != 0, f'Changed digest accepted by {name}')
        marker = bytes([0xA5]) * guard
        require(bytes(slab[:guard]) == marker and bytes(slab[-guard:]) == marker, f'Outer marker changed for {name}')
    finally:
        ct.memset(secret, 0, sk)
        lib.OQS_SIG_free(ctx)
    return {'backend': name, 'public_key': pk, 'expanded_secret': sk, 'digest': len(DIGEST), 'signature_capacity': capacity, 'signed_bytes': written.value, 'caller_bytes': live, 'remaining_bytes': remaining, 'placement_at_limit_and_one_past': results}


def replay(previous):
    # Earlier release checks may produce receipts or edit a working draft.
    # Run the archived versions against disposable copies of their inputs.
    for directory in ('specs', 'implementation', 'benchmarks'):
        shutil.copytree(ROOT / directory, previous / directory, ignore=shutil.ignore_patterns('__pycache__'))
    receipts = {}
    for name, (source_hash, stdout_hash) in REPLAYS.items():
        script = previous / 'implementation/formal' / name
        require(sha(script.read_bytes()) == source_hash, f'Archived source differs for {name}')
        result = subprocess.run([sys.executable, str(script)], cwd=previous, stdout=subprocess.PIPE, check=True, timeout=180)
        actual = sha(result.stdout)
        require(actual == stdout_hash, f'Turn 238 replay differs for {name}: {actual}')
        receipts[name] = actual
    return receipts


def archival_section(rows, library_hash):
    headings = ['Backend', 'Public key', 'Secret key', 'Digest', 'Signature', 'Caller total', 'Space left']
    keys = ['backend', 'public_key', 'expanded_secret', 'digest', 'signature_capacity', 'caller_bytes', 'remaining_bytes']
    lines = [BEGIN, '= Release evidence after council turn 238', '',
             'At the turn 238 checkpoint the council had one approval in five and an open Red-Team veto. Public v0.1 remained current. This checkpoint supersedes earlier vote counts in the draft.', '',
             '== Memory needed by the signing caller', '',
             'Turn 233 tested guarded host stacks of 32, 64 and 128 KiB. The following fixture keeps an expanded secret key, public key, 32-byte digest and signature output live at the same time. Each backend signed directly into the packed output buffer and verified the payment. Changing one digest byte caused verification to fail. All table entries are bytes.', '',
             '#table(columns: (2.4fr, 1fr, 1fr, 0.9fr, 1.2fr, 1.1fr, 1.1fr), inset: 3pt,',
             '  table.header(' + ', '.join('[*' + h + '*]' for h in headings) + '),']
    for row in rows:
        # Allow wrapping at algorithm-name separators in a narrow table cell.
        label = row['backend'].replace('_', '_\u200b').replace('-', '-\u200b')
        cells = ['text(' + json.dumps(label, ensure_ascii=False) + ')'] + ['[' + str(row[key]) + ']' for key in keys[1:]]
        lines.append('  ' + ', '.join(cells) + ',')
    lines += [')', '', 'Space left is the largest additional contiguous allocation in a 32,768-byte arena under byte alignment. Z3 allowed the five disjoint buffers in any order. For each backend it found a placement at the reported size and ruled out every placement one byte larger. Firmware must also budget for its stack, heap, library context, alignment and other live state. Physical wallet RAM and latency remain open.', '',
              'Loaded liboqs binary SHA-256 ' + '#raw(' + json.dumps(library_hash) + ').', '',
              '== Decisions and outstanding measurements', '',
              'The council adopted SIT-BIP-0401 R22 for wallet advice. Turn 237 reproduced the turn 235 freeze gate at a 288-tip hold. The worst tested 10% duty cycle reached 0.0004437 per year at mean plus two standard errors, below the modeled 0.001 budget. Honest median advice was 17 confirmations. The modeled 20% single switch reached 0.001891. This residual is deferred to v0.3. The wallet rule has no consensus effect.', '',
              'For SIT-BIP-0002 R6.8, the shallow ML-DSA reference fixture weighs 2,658 WU on the wire and incurs a 3,256 WU charge. Disclosure weighs and costs 3,973 WU. Turn 236 reverted the native verifier submission after verification failed. Authenticated leaf integration and transaction-scoped key resolution remain open at this checkpoint.', '',
              'Commit-reveal retains the C+2016 opening deadline. The replay checks destination binding. Completeness of competing openings and enrollment priority remain separate adoption questions.', '',
              'Turn 238 measured 71,037 individual witness bytes for nine SHA2-128s owners. Under its aggregate framing, a 70,717-byte payload leaves a one-byte saving. The catalog estimate of 45,000 bytes still needs a serialized proof and independent verification against the ordered authorizations.', END]
    return '\n'.join(lines) + '\n'


def render_draft(section, work, install):
    before = DRAFT.read_bytes()
    text = before.decode('utf-8')
    require(text.count(BEGIN) == text.count(END) and text.count(BEGIN) <= 1, 'Ambiguous archival section')
    if BEGIN in text:
        first = text.index(BEGIN)
        last = text.index(END, first) + len(END)
        candidate = text[:first] + section.rstrip('\n') + text[last:]
    else:
        candidate = text + '\n\n' + section
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        staged = Path(out.name)
        out.write(candidate.encode('utf-8'))
    try:
        pdf = work / 'private-preview.pdf'
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(pdf)], cwd=ROOT, check=True, timeout=120)
        require(pdf.read_bytes().startswith(b'%PDF-'), 'Typst preview is missing a PDF header')
        require(sha(PUBLIC.read_bytes()) == PUBLIC_HASH, 'Published v0.1 digest differs')
        if install and staged.read_bytes() != before:
            require(DRAFT.read_bytes() == before, 'Archival source changed during verification')
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)
    return sha(candidate.encode('utf-8'))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    enabled = set(oqs.get_enabled_sig_mechanisms())
    lib, library_hash = loaded_liboqs()
    rows = [measure(lib, enabled, *scheme) for scheme in SCHEMES]
    with tempfile.TemporaryDirectory(prefix='sitoshi-caller-memory-') as directory:
        work = Path(directory)
        receipts = replay(work / 'replay')
        draft_hash = render_draft(archival_section(rows, library_hash), work, args.update_draft)
    print(json.dumps({'schema': 1, 'arena_bytes': BUDGET, 'rows': rows, 'liboqs_sha256': library_hash, 'z3': z3.get_version_string(), 'replayed_stdout_sha256': receipts, 'rendered_typst_source_sha256': draft_hash, 'public_v01_sha256': PUBLIC_HASH}, sort_keys=True))
    print('PASS caller-buffer signing, exact placement bounds, archived proof replays and private Typst render')


if __name__ == '__main__':
    main()
