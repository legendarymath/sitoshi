"""Install the Turn 611 measurement note after a private Typst and evidence check."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.4.pdf'
BASE_SHA = '44cd275e41f9ed05ed05df440e2f85ad96292a303031da081b767823cc487bc8'
PUBLIC_SHA = 'a007549d3a7e4404e0aaf2657e11b811fb5f5e9bbe91a65c0a5ee16764a8d3a4'
DRIVER_SHA = 'e634701e8d7f03de3b3aced657321aca541355e2104d68f751a4b7cae9918b13'
LABEL = 'release-stark-turn-611'
NOTE = '''

= Cross-input STARK measurement

#block[
Turn 611 serialized a proof for two HORS-SHA256 inputs in 578,212 bytes.
Fresh verification took 119.968 ms on one logical CPU, including public-trace preprocessing.
Turn 462 measured 582,174 WU for the complete Bitcoin transaction carrying the proof.
]<release-stark-turn-611>

On the same CPU, two direct SLH-DSA-SHA2-128s checks took a median of 0.899486 ms before the STARK replay and 0.854198 ms afterward. The direct signatures occupied 15,712 bytes together. The two implementations verify different signature schemes. The council rejected the tested HORS prototype for this profile. SLH-DSA aggregation and production soundness remain open.
'''.encode('utf-8')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(args, env=None):
    result = subprocess.run(args, cwd=ROOT, env=env, text=True, capture_output=True)
    if result.returncode:
        raise RuntimeError(f'{args[0]} {args[1]} exited {result.returncode}\n' + (result.stdout + result.stderr)[-3000:])
    return result.stdout


def source_versions():
    current = DRAFT.read_bytes()
    base = current[:-len(NOTE)] if current.endswith(NOTE) else current
    if sha(base) != BASE_SHA:
        raise ValueError('Draft differs from the verified Turn 621 source. Reconcile the live edit before installation.')
    if LABEL.encode() in base:
        raise ValueError('The baseline already contains this evidence label.')
    return current, base + NOTE


def checked_catalog():
    driver = ROOT / 'implementation/crypto/stark_pq_agg_proto.py'
    if sha(driver.read_bytes()) != DRIVER_SHA:
        raise ValueError('Prototype source differs from the one timed in Turn 611.')
    output = run(['python3', 'implementation/crypto/stark_catalog_measurement_readback.py'])
    receipt = json.loads(output)
    if (receipt.get('prototype_sha256') != DRIVER_SHA or
            receipt.get('measured_raw_two_input_proof_bytes') != 578212):
        raise ValueError('Surveyor receipt does not identify the measured two-input prototype.')
    value = receipt['stored_sig_bytes']
    if value not in (45000, 578212):
        raise ValueError(f'Unexpected catalog proof size {value}. Review its provenance.')
    return {'stored_bytes': value, 'stored_status': receipt.get('stored_status'),
            'numeric_correction_pending': value == 45000}


def rendered_text(node):
    if isinstance(node, list):
        return ''.join(rendered_text(item) for item in node)
    if isinstance(node, dict):
        if node.get('func') == 'text':
            return node['text']
        if node.get('func') in ('space', 'parbreak', 'linebreak'):
            return ' '
        return ''.join(rendered_text(value) for value in node.values())
    return ''


def verify_note(directory):
    # The release draft is a template. Check the exact appended bytes without
    # substituting guessed values for the publisher's template fields.
    source = directory / 'measurement.typ'
    source.write_bytes(NOTE)
    env = dict(os.environ, SOURCE_DATE_EPOCH='1704067200')
    outputs = []
    for name in ('first.pdf', 'second.pdf'):
        target = directory / name
        run(['typst', 'compile', str(source), str(target)], env)
        data = target.read_bytes()
        if not data.startswith(b'%PDF-'):
            raise ValueError('Private section build produced no PDF.')
        outputs.append(sha(data))
    if outputs[0] != outputs[1]:
        raise ValueError('Private section builds differ.')
    rows = json.loads(run(['typst', 'query', str(source), f'<{LABEL}>', '--field', 'body'], env))
    if len(rows) != 1:
        raise ValueError('Expected one labeled measurement block.')
    body = ' '.join(rendered_text(rows[0]).split())
    for phrase in ('two HORS-SHA256 inputs in 578,212 bytes', '119.968 ms on one logical CPU',
                   '582,174 WU for the complete Bitcoin transaction'):
        if phrase not in body:
            raise ValueError(f'Typeset measurement block missing {phrase!r}: {body!r}')
    return outputs[0]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--install', action='store_true')
    args = parser.parse_args()
    original, candidate = source_versions()
    if sha(PUBLIC.read_bytes()) != PUBLIC_SHA:
        raise ValueError('Public v0.4 checksum differs from Turn 621.')
    catalog = checked_catalog()
    replays = []
    for filename in ('release_stark_proof_size_frontier_z3.py',
                     'release_0103_replacement_fee_z3.py', 'release_block_weight_archive_replay.py'):
        path = Path('implementation/formal') / filename
        run(['python3', str(path)])
        replays.append({'script': filename, 'sha256': sha((ROOT / path).read_bytes()), 'exit': 0})
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as scratch:
        directory = Path(scratch)
        section_sha = verify_note(directory)
        if sha(PUBLIC.read_bytes()) != PUBLIC_SHA or DRAFT.read_bytes() != original:
            raise ValueError('Release inputs changed during verification.')
        if args.install and original != candidate:
            staged = directory / DRAFT.name
            staged.write_bytes(candidate)
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
    installed = DRAFT.read_bytes() == candidate
    if args.install and not installed:
        raise ValueError('Archival draft readback failed.')
    print(json.dumps({'result': 'PASS', 'installed': installed, 'candidate_sha256': sha(candidate),
                      'section_pdf_sha256': section_sha, 'public_v04_sha256': PUBLIC_SHA,
                      'catalog_readback': catalog, 'repository_replays': replays,
                      'timing_provenance': 'Turn 611 RunPod measurement',
                      'build_scope': 'appended Typst section only'}))


if __name__ == '__main__':
    main()
