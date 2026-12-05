"""Archive the R6.14 producer result and verify its witness-weight scope.

Run from any directory. Pass --update-draft to install the checked Typst text.
The serializer below measures witness bytes. It does not decide spend validity.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from z3 import If, Int, Or, Solver, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
SOURCES = {
    'specs/drafts/sit_bip_0002_r614_spend_bundle.py': '060d2fcae93c70eaad207e8c569e019eb78b833726de959d34f025ae4f6cbde4',
    'implementation/redteam/r611_shortcut_verifier_audit.py': '02ff970a08eab86b6f1fc5b6f4507f7c1e88b87b2415e0d0e14c6044e4652b54',
}
REPLAYS = ('migration_destination_binding_z3.py', 'first_use_input_budget_z3.py', 'release_block_weight_archive_replay.py')
MARK = '// R6.14 producer evidence, council turns 321 and 322'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    for marker, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([marker]) + n.to_bytes(width, 'little')
    raise ValueError(n)


def encode_witness(hash_type, annex_length):
    # Width fixtures only. A nonzero hash type is serialized after the signature.
    signature = bytes(2420) + (bytes([hash_type]) if hash_type else b'')
    items = [signature, bytes(1312), bytes(34), b'\xc1' + bytes(32)]
    if annex_length:
        items.append(b'\x50' + bytes(annex_length - 1))
    return compact(len(items)) + b''.join(compact(len(item)) + item for item in items)


def witness_check():
    sizes = {}
    for ht in (0, 1, 2, 3, 129, 130, 131):
        for length in (0, 1, 252, 253, 65535, 65536):
            actual = len(encode_witness(ht, length))
            prefix = 0 if not length else len(compact(length))
            require(actual == 3808 + int(ht != 0) + length + prefix, (ht, length, actual))
            sizes[f'{ht:02x}/{length}'] = actual
    # Model the serialized count and each of the four mandatory item lengths.
    suffix, annex = Int('suffix_bytes'), Int('annex_bytes')
    def prefix(n):
        return If(n < 253, 1, If(n <= 65535, 3, 5))
    sig = 2420 + suffix
    serialized = prefix(If(annex == 0, 4, 5)) + prefix(sig) + sig
    for width in (1312, 34, 33):
        serialized = serialized + prefix(width) + width
    serialized = serialized + If(annex == 0, 0, prefix(annex) + annex)
    solver = Solver()
    solver.add(Or(suffix == 0, suffix == 1), annex >= 0, annex <= 4_000_000)
    solver.add((serialized == 3808) != ((suffix == 0) & (annex == 0)))
    require(solver.check() == unsat, 'unexpected 3,808 WU framing or solver failure')
    return sizes


def replay(name):
    result = subprocess.run([sys.executable, '-B', str(Path(__file__).with_name(name))], cwd=ROOT, stdout=subprocess.PIPE, timeout=60, check=True)
    require(result.stdout.strip(), f'empty replay output from {name}')
    return {'source_sha256': sha(Path(__file__).with_name(name).read_bytes()), 'stdout_sha256': sha(result.stdout)}


def section(sizes):
    return f'''{MARK}
== Signed P2MR spend evidence

Turn 322 rebuilt the R6.11 cases as signed depth-one P2MR transactions. Each of the 77 rows supplies the signed transaction, the spent outputs and the input index. The Architect's verifier reconstructed the key commitment, Merkle root and signing digest from those inputs. It obtained 32 accepts and 45 rejects across 14 hash-type and annex combinations. All 77 digests agreed with the R6.11 reference calculation. Twelve additional cases exercised the carrier rules. These are results for the newly signed R6.14 corpus. Turn 319 credited zero native spend verdicts to the earlier archive.

The R6.14 key commitment uses the exact tag `SitoshiPQ/KeyCommit` and the message `0x01 || pk`. The leaf is 34 bytes. Its control byte is `0xc1`. A receiving wallet checks that every satisfying path in its proposed tree requires a PQ signature. A spend reveals only its selected leaf and the sibling hashes along its Merkle path.

At depth one, the four witness items are the signature, the 1,312-byte public key, the 34-byte leaf and the 33-byte control block. With the default hash type and no annex they occupy {sizes['00/0']:,} WU including framing. A nondefault hash-type suffix brings that witness to {sizes['01/0']:,} WU. An annex adds its payload and its own CompactSize length prefix. These figures cover the witness of one input. The stripped input and the transaction overhead are accounted for separately.

Turn 321 tested a separate corpus. Seven shortcut verifiers each matched all 77 original verdicts. Withholding the answer fields removed two shortcuts, and 38 additional cases distinguished the other five. The reference verifier matched all 115 verdicts. The 38 supplemental cases and the 12 R6.14 carrier controls have distinct purposes and are reported separately.

The independent release receipt remains due from the Benchmarker. It must trace the 77 spend verdicts to the supplied bytes, compare the 14 digest cells and report the 23 frozen mutation checks. Expected verdicts, mutation labels and stored digest answers belong on the comparison side of the replay. Council turn 322 closed the fixture-data gap. The public edition at that turn was v0.1.
'''


def check_draft(note, install):
    old = DRAFT.read_bytes()
    addition = note.encode('utf-8')
    if MARK.encode() in old:
        require(old.count(MARK.encode()) == 1 and addition in old, 'existing R6.14 section differs; preserve editorial changes')
        candidate = old
    else:
        candidate = old + b'\n\n' + addition
    # Keep relative imports anchored in the draft directory. Both builds read
    # the same candidate. Install only after reproduction and a fresh read.
    env = dict(os.environ, SOURCE_DATE_EPOCH='1704067200')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='r614-', suffix='.typ', delete=False) as file:
        path = Path(file.name)
        file.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as folder:
            hashes = []
            for i in range(2):
                out = Path(folder) / f'private-{i}.pdf'
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(out)], cwd=ROOT, env=env, timeout=35, check=True)
                pdf = out.read_bytes()
                require(pdf.startswith(b'%PDF-'), 'private build produced no PDF')
                hashes.append(sha(pdf))
            require(hashes[0] == hashes[1], 'private PDF builds differ')
        require(DRAFT.read_bytes() == old, 'archival draft changed during verification')
        if install and candidate != old:
            path.chmod(DRAFT.stat().st_mode & 0o777)
            os.replace(path, DRAFT)
        if install:
            require(DRAFT.read_bytes() == candidate, 'draft readback differs')
        return {'candidate_sha256': sha(candidate), 'private_pdf_sha256': hashes, 'draft_updated_or_current': install}
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    for name, expected in SOURCES.items():
        require(sha((ROOT / name).read_bytes()) == expected, f'cited source differs: {name}')
    require(sha(PUBLIC.read_bytes()) == PUBLIC_SHA, 'public v0.1 checksum mismatch')
    sizes = witness_check()
    replays = {name: replay(name) for name in REPLAYS}
    build = check_draft(section(sizes), args.update_draft)
    print(json.dumps({'cited_runpod_sources': SOURCES, 'fresh_replays': replays, 'depth_one_witness_bytes_by_hash_type_and_annex_length': sizes, 'counterexample_to_3808_iff_default_and_annex_absent': 'unsat', 'build': build, 'public_v01_sha256': PUBLIC_SHA, 'independent_native_spend_receipt': 'pending'}, sort_keys=True))


if __name__ == '__main__':
    main()
