"""Reconstruct Turn 311 witness framing and update the private release draft."""
import argparse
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
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
REPLAYS = (
    'implementation/formal/migration_destination_binding_z3.py',
    'implementation/formal/first_use_input_budget_z3.py',
    'implementation/formal/release_block_weight_archive_replay.py',
)
HEADING = '= P2MR deposits and wallet approval limits'
SECTION = '''= P2MR deposits and wallet approval limits

The council adopted the BIP-360 P2MR carrier for SIT-BIP-0002 deposits. Taproot exposes an output key and permits a key-path spend even when its script tree contains a PQ leaf. Turn 311 demonstrated key-path authorization given the output secret. P2MR commits directly to the script-tree root. A wallet issuing a PQ-only deposit must require the intended PQ authorization on every spendable branch. This adoption applies to the v0.2 research profile.

#table(columns: (2fr, 1fr, 1fr),
  [Depth-zero leaf witness], [Taproot], [P2MR],
  [ML-DSA-44], [3,808 WU], [3,776 WU],
  [SLH-DSA-SHA2-128s], [7,962 WU], [7,930 WU],
)

These figures count the serialized witness for one input. Transaction weight also includes stripped input bytes, and the SIT-BIP-0002 charge has its own floor. Both output carriers serialize to 43 bytes. P2MR removes the 32-byte internal key from the control block. At depth 7 the Taproot control block is 257 bytes and needs a three-byte length prefix. The P2MR control block is 225 bytes and needs one prefix byte. This accounts for the 34 WU saving. Turn 311 measured 32 WU at depths 0 through 6 and at depth 8. The release framing check extends the arithmetic through depth 128, where depth 7 is the sole exception to the 32 WU saving.

The R6.12-S2 wallet policy treats an approval as one budget across signing sessions. Each live outpoint reserves the largest exposure among its released signatures. Turn 312 tested release depths D from 1 through 8 against reorganization depths from 0 through 8. In 36 of the 72 pairs, the reorganization reached D and revived exposure the wallet had released. Choosing D therefore makes the depth assumption explicit. Each enrolled device enforces a share of the approval, and all shares together must fit the owner's cap. In the tested restore policy, the wallet gives new SINGLE and NONE signatures a zero budget until the coins unspent at restore have been swept and the sweeps reach D. These are signer rules. The consensus hash modes stay as specified in R6.10.

At Turn 313 the council had four approvals. The Turn 306 native receipt calls for 77 spend verdicts (32 accepts and 45 rejects), coverage of 14 digest cells, and detection of all 23 designated mutations. The carrier measurements establish witness sizes. Native spend conformance has its own receipt.
'''


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(args, cwd):
    env = dict(os.environ, SOURCE_DATE_EPOCH='1704067200', PYTHONDONTWRITEBYTECODE='1')
    proc = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=300)
    if proc.returncode:
        diagnostic = (proc.stdout + b'\n' + proc.stderr)[-4000:].decode(errors='replace')
        raise RuntimeError(f'{args[0]} exited {proc.returncode}\n{diagnostic}')
    return proc.stdout


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if 253 <= n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError(f'length outside fixture range: {n}')


def serialized_size(widths):
    return len(compact(len(widths)) + b''.join(compact(w) + bytes(w) for w in widths))


def carrier_check():
    # Zero-filled fields reproduce wire lengths only. No signature verdict is inferred.
    profiles = [('ML-DSA-44', 1312, 2420, 3739, 3808, 3776),
                ('SLH-DSA-SHA2-128s', 32, 7856, 7893, 7962, 7930)]
    rows = {}
    for name, pk, sig, direct, tr0, mr0 in profiles:
        if serialized_size([sig, pk]) != direct:
            raise ValueError(f'{name}: Turn 248 witness mismatch')
        sizes = []
        for depth in range(129):
            branch = 32 * depth
            tr = serialized_size([sig, pk, 34, 33 + branch])
            mr = serialized_size([sig, pk, 34, 1 + branch])
            if depth == 0 and (tr, mr) != (tr0, mr0):
                raise ValueError(f'{name}: Turn 311 depth-zero mismatch')
            if tr - mr != (34 if depth == 7 else 32):
                raise ValueError(f'{name}: unexpected difference at depth {depth}')
            if depth in (0, 7, 8):
                sizes.append({'depth': depth, 'taproot_witness_wu': tr, 'p2mr_witness_wu': mr})
        rows[name] = sizes
    depth = z3.Int('merkle_depth')
    tr_len, mr_len = 33 + 32 * depth, 1 + 32 * depth
    def framed(n):
        return n + z3.If(n < 253, 1, 3)
    solver = z3.Solver()
    solver.add(depth >= 0, depth <= 128)
    solver.add(framed(tr_len) - framed(mr_len) != z3.If(depth == 7, 34, 32))
    if solver.check() != z3.unsat:
        raise ValueError('Z3 did not establish the control-block bound')
    if 8 + len(compact(34)) + 34 != 43:
        raise ValueError('serialized output width mismatch')
    return rows


def update_bytes(original):
    text = original.decode('utf-8').replace('\r\n', '\n')
    if HEADING in text:
        if text.count(HEADING) != 1 or SECTION.rstrip() not in text:
            raise ValueError('existing carrier section differs; preserve it for reconciliation')
        return original
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    return original.rstrip(b'\r\n') + newline * 2 + SECTION.encode().replace(b'\n', newline)


def install(path, original, candidate):
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix='.carrier-', delete=False) as f:
        tmp = Path(f.name)
    try:
        tmp.write_bytes(candidate)
        tmp.chmod(stat.S_IMODE(path.stat().st_mode))
        if path.read_bytes() != original:
            raise RuntimeError('draft changed during verification; rerun against the current text')
        os.replace(tmp, path)
    finally:
        tmp.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    path = ROOT / DRAFT
    original = path.read_bytes()
    candidate = update_bytes(original)
    if update_bytes(candidate) != candidate:
        raise ValueError('section update is not idempotent')
    report = {'witness_sizes': carrier_check(), 'framing_counterexample_depth_0_to_128': 'unsat',
              'z3': z3.get_version_string(), 'replays': {}}
    with tempfile.TemporaryDirectory(prefix='sitoshi-carrier-') as tmp:
        stage = Path(tmp)
        for directory in ('implementation', 'benchmarks', 'specs'):
            shutil.copytree(ROOT / directory, stage / directory, ignore=shutil.ignore_patterns('__pycache__'))
        # Archive helpers may write files. Run historical checks in the private copy.
        for rel in REPLAYS:
            source_hash = sha((stage / rel).read_bytes())
            output = run([sys.executable, rel], stage)
            report['replays'][rel] = {'source_sha256': source_hash, 'stdout_sha256': sha(output)}
        (stage / DRAFT).write_bytes(candidate)
        builds = []
        for name in ('first.pdf', 'second.pdf'):
            run(['typst', 'compile', '--root', '.', str(DRAFT), name], stage)
            pdf = (stage / name).read_bytes()
            if not pdf.startswith(b'%PDF-'):
                raise ValueError('invalid private build')
            builds.append(sha(pdf))
        if builds[0] != builds[1]:
            raise ValueError('private PDF builds differ')
        report['private_pdf_sha256'] = builds[0]
    if args.update_draft and candidate != original:
        install(path, original, candidate)
    report['candidate_typst_sha256'] = sha(candidate)
    report['draft_contains_verified_candidate'] = path.read_bytes() == candidate
    if args.update_draft and not report['draft_contains_verified_candidate']:
        raise RuntimeError('draft digest changed before receipt')
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
