"""Replay Turn 254, check its buffer accounting, and render the archival addendum."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
SIGNER = ROOT / 'implementation/crypto/signer_key_slot.c'
FORMAL = ROOT / 'implementation/formal'
# Published separate-key and shared-key caller allocations, in bytes.
RECORDED = {'ML-DSA-44': (6324, 5012), 'Falcon-padded-512': (2876, 1979),
            'SLH_DSA_PURE_SHA2_128S': (7984, 7952)}
BEGIN = b'// BEGIN release-editor turns 254-256\n'
END = b'// END release-editor turns 254-256\n'
ADDENDUM = '''
= Signer memory and migration evidence

Turn 254 tested a signer that can reload its trusted public key from storage. It signs a 32-byte digest, erases the secret key, reloads the public key into the same slot and verifies the signature before releasing it. The recipient verified each released signature. A buffer one byte below the required allocation was rejected, and both a wrong key and a partial reload withheld the signature.

#table(columns: (auto, auto, auto, auto),
  [Provider], [Separate keys], [Shared slot], [Bytes saved],
  [ML-DSA-44], [6,324 B], [5,012 B], [1,312 B],
  [Falcon-padded-512], [2,876 B], [1,979 B], [897 B],
  [SLH-DSA-SHA2-128s], [7,984 B], [7,952 B], [32 B],
)

These totals count the caller’s digest, signature and key storage. The full signature stays live during self-verification. A physical wallet also needs space for the provider’s working memory, stack and firmware. Board-level peak RAM and signing latency remain open. The Falcon row applies to the tested 666-byte padded encoding.

The three paired signing and self-verification measurements below come from the Turn 254 RunPod host with liboqs 0.18.0-dev. Each cell gives signing time followed by verification time in milliseconds.

#table(columns: (auto, auto, auto, auto),
  [Provider], [Run 1], [Run 2], [Run 3],
  [ML-DSA-44], [0.048652 / 0.020570], [0.080200 / 0.016545], [0.050505 / 0.018327],
  [Falcon-padded-512], [0.205075 / 0.038747], [0.200698 / 0.037796], [0.196452 / 0.038076],
  [SLH-DSA-SHA2-128s], [427.793475 / 0.433444], [428.043897 / 0.441265], [427.889809 / 0.441856],
)

== Migration commitment age

Turn 255’s CR-R1o draft binds an opaque commitment to the public key, spent outpoint and destination outputs. For an opening at height h, at least one matching commitment must have confirmed from h − 2,016 through h − 144, including both endpoints. The first valid opening spends the coin. A later copy leaves the older matching entry available until it expires. The executable receipt reports 15 state-machine vectors. For a previously hidden key, the model ruled out theft through 143 blocks of owner delay and admitted it at 144. For an already exposed key, the model admitted theft at zero delay. The proposal remains under review. Turn 253’s depth estimates describe the earlier R3 priority rule.

== Block-weight archive

Turn 256 compared every data field in the archived block-weight benchmark with two clean generations using seeds 1 and 251. Both matched the archived data. The generation timestamp changed, so the archived and regenerated files had different SHA-256 digests. This replay establishes reproducibility of the simulator’s table. For aggregate proof size, use the serialized HORS fixtures from Turn 241, which measured 527,844 bytes for one input and 578,212 bytes for two.
'''.encode('utf-8')


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(argv, timeout=180):
    proc = subprocess.run([str(x) for x in argv], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=timeout)
    if proc.returncode:
        raise RuntimeError(f'{argv[0]} exited {proc.returncode}\n{proc.stdout[-3000:]}\n{proc.stderr[-3000:]}')
    return proc.stdout


def public_checksum():
    directory = ROOT / 'specs/releases'
    pdf = directory / 'Sitoshi-PQ-BTC-v0.1.pdf'
    manifest = (directory / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    hashes = [digest.lower() for line in manifest.splitlines() if pdf.name in line
              for digest in re.findall(r'\b[0-9a-fA-F]{64}\b', line)]
    actual = sha(pdf)
    require(hashes == [actual], 'v0.1 PDF does not match a unique checksum in SHA256SUMS.txt')
    return actual


def check_slot(provider, row):
    with oqs.Signature(provider) as algorithm:
        lengths = algorithm.details
        pk = lengths['length_public_key']
        sk = lengths['length_secret_key']
        sig = lengths['length_signature']
    fixed = 32 + sig
    separate, shared = RECORDED[provider]
    require(fixed + pk + sk == separate, f'{provider}: separate-buffer ABI mismatch')
    require((row['separate_key_bytes_total'], row['shared_key_bytes_total']) == (separate, shared),
            f'{provider}: C measurement differs from Turn 254')
    require(row['saved_caller_bytes'] == separate - shared, f'{provider}: saving mismatch')
    for field in ('one_short_rejected', 'wrong_key_withheld', 'partial_reload_withheld', 'recipient_verified'):
        require(row[field] is True, f'{provider}: failed {field}')
    # The same storage must hold either expanded key while digest and signature stay live.
    slot = z3.Int('key_slot_bytes')
    model = z3.Solver()
    model.add(slot >= pk, slot >= sk)
    for budget, expected in ((shared, z3.sat), (shared - 1, z3.unsat)):
        model.push()
        model.add(fixed + slot <= budget)
        require(model.check() == expected, f'{provider}: unexpected Z3 verdict at {budget} B')
        model.pop()
    pairs = row['sign_then_verify_ms']
    require(pairs and all(len(p) == 2 and all(math.isfinite(t) and t >= 0 for t in p) for p in pairs),
            f'{provider}: missing or invalid host timing')
    return {'provider': provider, 'liboqs': row['liboqs'], 'pk_sk_sig_bytes': [pk, sk, sig],
            'shared_caller_bytes': shared, 'exact_budget': 'sat', 'one_byte_short': 'unsat',
            'fresh_sign_then_verify_ms': pairs}


def signer_replay(tmp):
    exe = tmp / 'signer_key_slot'
    run(['gcc', '-std=gnu11', '-O2', '-pthread', '-I/usr/local/include', SIGNER,
         '-L/usr/local/lib', '-Wl,-rpath,/usr/local/lib', '-loqs', '-Wl,--no-as-needed',
         '-lpthread', '-ldl', '-lm', '-o', exe])
    rows = {}
    for line in run([exe]).splitlines():
        if not line.lstrip().startswith('{'):
            continue
        row = json.loads(line)
        if 'provider' in row:
            name = row['provider']
            require(name not in rows, f'duplicate provider receipt: {name}')
            rows[name] = row
    require(rows.keys() == RECORDED.keys(), f'unexpected signer receipts: {list(rows)}')
    return [check_slot(name, rows[name]) for name in RECORDED]


def render_draft(tmp, update):
    original = DRAFT.read_bytes()
    block = BEGIN + ADDENDUM + END
    if BEGIN in original or END in original:
        require(original.count(BEGIN) == original.count(END) == 1, 'ambiguous editorial markers')
        start = original.index(BEGIN)
        finish = original.index(END, start) + len(END)
        candidate = original[:start] + block + original[finish:]
    else:
        candidate = original + b'\n\n' + block
    # A sibling source resolves relative imports the same way as the archival draft.
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as file:
        staged = Path(file.name)
        file.write(candidate)
    try:
        pdf = tmp / 'private-draft.pdf'
        run(['typst', 'compile', '--root', ROOT, staged, pdf])
        require(pdf.read_bytes().startswith(b'%PDF-'), 'private render did not produce a PDF')
        require(DRAFT.read_bytes() == original, 'archival draft changed during verification')
        if update and candidate != original:
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
        return {'candidate_sha256': hashlib.sha256(candidate).hexdigest(), 'private_pdf_sha256': sha(pdf),
                'draft_updated': update and candidate != original}
    finally:
        if staged.exists():
            staged.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    receipt = {'v01_pdf_sha256': public_checksum(), 'signer_source_sha256': sha(SIGNER),
               'z3_version': z3.get_version_string()}
    with tempfile.TemporaryDirectory(prefix='sitoshi-signer-receipt-') as directory:
        tmp = Path(directory)
        receipt['signers'] = signer_replay(tmp)
        receipt['formal_replays'] = {}
        for name in ('migration_destination_binding_z3.py', 'release_oversize_accounting_z3.py'):
            source = FORMAL / name
            output = run([sys.executable, source])
            receipt['formal_replays'][name] = {'source_sha256': sha(source),
                'stdout_sha256': hashlib.sha256(output.encode()).hexdigest(), 'exit_code': 0}
        receipt['archive'] = render_draft(tmp, args.update_draft)
    print(json.dumps(receipt, sort_keys=True))
    print('PASS signer replay, caller allocation bounds, migration and tapleaf replays, private render')


if __name__ == '__main__':
    main()
