"""Check what shorter references can save on the measured Turn 454 tokenization."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARK = '// release-evidence: stark-reference-coverage-v1'
END = '// end release-evidence: stark-reference-coverage-v1'

# Transcribed from Core RunPod receipt 454. The two ceilings come from Turn 392.
RAW = 578212
ENCODED = 431631
REFERENCES = 5370
WIDTH = 32
RELAY = 399279
TREE = 3769
RAW_HASH = 'e4f9d1bba4aa022db03f4a241a944f614aeac2e980d938ea15590d2b3bfb075e'
ENCODED_HASH = 'abf5122b071efce3670e787cf2165f2703ab61fd44c034b0f92c603748f29467'
PROTOTYPE_HASH = 'e634701e8d7f03de3b3aced657321aca541355e2104d68f751a4b7cae9918b13'
REPLAYS = {
    'migration_destination_binding_z3.py': 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    'release_0103_replacement_fee_z3.py': '52c392c75d092210c5888b5a6e4db0284e40a095e7370cf6e25484ac3b00a2ff',
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def replay(name, expected):
    path = ROOT / 'implementation/formal' / name
    if sha(path.read_bytes()) != expected:
        raise ValueError(f'Archived proof source changed: {name}')
    run = subprocess.run([sys.executable, '-B', str(path)], cwd=ROOT,
                         capture_output=True, timeout=180)
    if run.returncode or not run.stdout.strip():
        raise RuntimeError(f'{name} exit {run.returncode}: {run.stderr[-2000:]!r}')
    return {'file': name, 'source_sha256': expected, 'exit_code': run.returncode,
            'stdout_sha256': sha(run.stdout)}


def expect(label, constraints, expected):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    if result != expected:
        raise AssertionError(f'{label}: expected {expected}, got {result}')
    return str(result)


def frontier(ceiling):
    # Coverage counts distinct raw byte positions. Overlap can only reduce it.
    # Every uncovered byte is carried literally. Permit zero cost for all metadata.
    extra, covered, metadata, size = z3.Ints('extra covered metadata size')
    rules = [extra >= 0, covered >= 0, covered <= RAW,
             covered <= WIDTH * (REFERENCES + extra), metadata >= 0,
             size == RAW - covered + metadata]
    literal_floor = RAW - WIDTH * REFERENCES
    needed = (literal_floor - ceiling + WIDTH - 1) // WIDTH
    checks = {
        'observed_encoded_size_consistent': expect('observed size', rules + [extra == 0, covered == WIDTH * REFERENCES, size == ENCODED], z3.sat),
        'current_match_count_fits': expect('fixed matches', rules + [extra == 0, size <= ceiling], z3.unsat),
        'literal_floor_reachable_in_model': expect('literal floor', rules + [extra == 0, size == literal_floor], z3.sat),
        'fewer_extra_matches_fit': expect('below match threshold', rules + [extra < needed, size <= ceiling], z3.unsat),
        'threshold_fits_in_ideal_model': expect('at match threshold', rules + [extra == needed, size <= ceiling], z3.sat),
    }
    return {'ceiling_bytes': ceiling, 'literal_floor_bytes': literal_floor,
            'minimum_excess_with_current_matches_bytes': literal_floor - ceiling,
            'minimum_extra_full_width_matches_at_zero_cost': needed, 'z3': checks}


def section(relay, tree):
    floor = relay['literal_floor_bytes']
    gap = relay['minimum_excess_with_current_matches_bytes']
    count = relay['minimum_extra_full_width_matches_at_zero_cost']
    return '\n'.join([
        MARK,
        '== Two-input STARK proof under standard relay policy',
        f'Turn 454 encoded the {RAW:,}-byte HORS/FRI proof in {ENCODED:,} bytes. Its decoder reconstructed the original proof and the prototype verified it with the original public inputs. Decoding and verification together took a median 92,458,238 ns of thread CPU time. The tested transaction framing leaves {RELAY:,} bytes under the standard relay weight limit.',
        '',
        f'The encoder used {REFERENCES:,} references, each covering {WIDTH} raw bytes. Even if the header and references occupy zero bytes, the other literal bytes occupy at least {floor:,} bytes. Z3 found that this exceeds the relay allowance by at least {gap:,} bytes. A codec that keeps all remaining bytes literal would need at least {count:,} additional nonoverlapping full-width matches, even with free references. Whether the proof contains those matches is open. A codec that also compresses the literals has a different bound.',
        '',
        f'The same framing leaves {TREE:,} proof bytes to match the weight of the SIT-BIP-0102 tree sweep. The idealized literal floor exceeds that allowance by {tree["minimum_excess_with_current_matches_bytes"]:,} bytes. Turn 446 measured {412300:,} bytes with XZ, which also exceeded the standard relay allowance. These comparisons cover one proof and one transaction framing.',
        '',
        '== Sweep signer evidence for the v0.4 review',
        'Turn 450 held the modeled SIT-BIP-0103 signer to 10,280 sat on both fresh and restored device state. Turn 451 mined a 674 WU Taproot join paying 8,280 sat. In the verification replay, changing either input amount or either input script invalidated the detached ML-DSA approval and both Schnorr signatures. Bitcoin Core enforced the Schnorr signatures. The software wrapper checked the ML-DSA approval. The frozen spend signer still needs an integrated replay with trusted enrollment and successor checks.',
        '',
        'Turn 452 identified a recovery boundary in the Turn 443 keyless reviewer. It approved an odd-residual split, then refused a child when it read the same split from history. At 100 sat/kvB its archive limit also stopped the linear history at hop 684 with 2,084 sat of allowance left. The split rule must agree at signing and restoration. An integrated rollover test must show that a successor inherits the remaining fee allowance.',
        END,
    ])


def archive(block):
    original = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in original else '\n'
    entry = block.replace('\n', newline).encode('utf-8')
    if MARK.encode() in original or END.encode() in original:
        if original.count(MARK.encode()) != 1 or original.count(END.encode()) != 1 or entry not in original:
            raise ValueError('Existing archival section differs from the verified text')
        candidate = original
    else:
        candidate = original + (newline * 2).encode() + entry + newline.encode()
    # Keep the staged source beside the draft so Typst resolves its imports there.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.reference-coverage-',
                                     suffix='.typ', delete=False) as staged:
        path = Path(staged.name)
    try:
        path.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'private-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)],
                           cwd=ROOT, check=True, timeout=180)
            pdf_bytes = pdf.read_bytes()
            if not pdf_bytes.startswith(b'%PDF-'):
                raise ValueError('Private draft compilation produced no PDF')
            private_hash = sha(pdf_bytes)
        if DRAFT.read_bytes() != original:
            raise RuntimeError('Draft changed during private compilation')
        if candidate != original:
            shutil.copymode(DRAFT, path)
            os.replace(path, DRAFT)
        return {'changed': candidate != original, 'draft_sha256': sha(candidate),
                'private_build_sha256': private_hash}
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    prototype = ROOT / 'implementation/crypto/stark_pq_agg_proto.py'
    if sha(prototype.read_bytes()) != PROTOTYPE_HASH:
        raise ValueError('Prototype source differs from the Turn 454 receipt')
    relay = frontier(RELAY)
    tree = frontier(TREE)
    receipt = {
        'schema': 'sitoshi/release/stark-reference-coverage/1',
        'prior_wire_evidence': {'turn': 454, 'raw_bytes': RAW, 'raw_sha256': RAW_HASH,
                                'encoded_bytes': ENCODED, 'encoded_sha256': ENCODED_HASH,
                                'reference_count': REFERENCES, 'reference_width': WIDTH},
        'standard_relay': relay, 'tree_sweep_parity': tree,
        'formal_replays': [replay(name, digest) for name, digest in REPLAYS.items()],
        'z3_version': z3.get_version_string(), 'public_release_requested': False,
        'scope': 'Wire bytes and timing are credited to Turn 454. This run checks coverage arithmetic and replays two archived proofs. The SAT threshold assumes additional matches exist and have zero wire cost.'
    }
    if args.archive:
        receipt['archive'] = archive(section(relay, tree))
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
