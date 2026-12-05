"""Verify the evidence behind the R6.10 and CR-R3 archival corrections."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile

from z3 import And, Array, If, Int, IntSort, Or, Select, Solver, Sum, sat, unsat


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PINS = {
    'specs/drafts/sit_bip_0002_r610_tx_digest_vectors.py': 'c474d4758ff02f50ef3176e6279642da6c5fe65649c886d61842016454e68961',
    'implementation/redteam/commit_reveal_reserve_broadcast_guard.py': '4b4c7d4820557cdb43a3b73eaf518b7c5e7f3cf25b8eab9faf893c5b5c0c5921',
    'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf': '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018',
}
MARKER = b'// Release evidence from council turns 282 and 283'
SECTION = '''// Release evidence from council turns 282 and 283
== Transaction signing and migration fee evidence

*Signing rule.* SIT-BIP-0002 R6.10 uses the TapSighash tag and epoch byte zero. Its BIP-341 signature message uses extension flag 2. The spend-type byte is 4 without an annex and 5 with an annex. The 70-byte extension contains the 32-byte tapleaf hash, one byte of key version (zero), the four-byte little-endian code separator position, one algorithm byte and the 32-byte public-key commitment, in that order.

*What ran.* In Turn 282, Bitcoin Core accepted all seven defined hash types on the classical Taproot control, rejected the signature made with the wrong spent amount and mined the default-hash-type spend. The PQ reference implementation evaluated 30 transaction-based vectors, accepting four and rejecting 26. The base case and 23 transaction or signing-context changes produced 24 distinct digests. The native release gate still requires independently computed digests for the applicable cases, structural rejections where a digest cannot be formed, and complete spend verdicts. The earlier 11 witness fixtures use a fixed signing digest.

*Migration fees.* At a migrating value of 100 BTC and a congestion fraction of 0.99, CR-R3 specifies a 14,335,151 sat reserve. Turn 283 placed that reserve on a classical Bitcoin Core 28 regtest fixture. The 65 vB child exceeded the highest accepted positive RPC cap of 99,999,999 sat/kvB. The tested one-input, one-data-output format could reach 143 standard vB. At that size Core admitted a 14,299,999 sat fee and refused 14,300,000 sat. Paying the full reserve under that cap would require at least 144 vB.

With the RPC fee cap disabled, the canonical child relayed and mined with a fee of exactly 14,335,151 sat. The outstanding CR-R3 wallet rule is to verify the signed child spends the committed reserve, pays exactly the authorized fee and has a single zero-value OP_RETURN output before selecting this broadcast mode. The separate 65 vB positive-cap coin boundary of 4,534,283,279 sat remains a Turn 280 model result. Turn 285 stopped during wallet funding, before either boundary package reached admission.
'''.encode('utf-8')


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def signing_layout():
    # Offsets start at the epoch byte of the tagged-hash input. The hash
    # type at offset 1 determines which aggregate hashes precede spend_type.
    offsets = {0: 170, 1: 170, 2: 138, 3: 138, 129: 42, 130: 10, 131: 10}
    message = Array('preimage', IntSort(), IntSort())
    mode = Select(message, 1)
    legal = Or(*[mode == key for key in offsets])
    derived = 10 + If(mode < 128, 128, 0) + If(Or(mode == 0, mode % 128 == 1), 32, 0)
    tabulated = Sum(*[If(mode == key, position, 0) for key, position in offsets.items()])
    pq_annex, other_annex, extension = (Int(n) for n in ('pq_annex', 'other_annex', 'extension'))
    solver = Solver()
    solver.add(legal, Or(pq_annex == 0, pq_annex == 1), Or(other_annex == 0, other_annex == 1))
    solver.push()
    solver.add(derived != tabulated)
    require(solver.check() == unsat, 'spend-type offset disagrees with wire table')
    solver.pop()
    solver.add(Select(message, derived) == 4 + pq_annex)
    for key in offsets:
        for annex in (0, 1):
            solver.push()
            solver.add(mode == key, pq_annex == annex)
            require(solver.check() == sat, 'unreachable PQ mode or annex')
            solver.pop()
    solver.add(And(extension >= 0, extension <= 1), Select(message, tabulated) == 2 * extension + other_annex)
    require(solver.check() == unsat, 'classical and PQ layouts accept the same preimage')
    return {'spend_type_offsets_from_epoch': offsets, 'reachable_pq_layouts': 14, 'shared_classical_pq_preimage': 'unsat'}


def run(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    require(result.returncode == 0, f'{args} failed\n{result.stdout[-3500:].decode(errors="replace")}')
    return result.stdout


def main():
    for name, expected in PINS.items():
        require(digest((ROOT / name).read_bytes()) == expected, f'evidence hash changed: {name}')
    layout = signing_layout()
    original = DRAFT.read_bytes()
    if MARKER in original:
        require(original.count(MARKER) == 1 and SECTION in original, 'archival section differs; review the existing edit')
        candidate = original
    else:
        candidate = original + b'\n\n' + SECTION
    env = dict(os.environ, SOURCE_DATE_EPOCH='946684800', PYTHONDONTWRITEBYTECODE='1')
    with tempfile.TemporaryDirectory() as tmp:
        stage = Path(tmp) / 'repo'
        for name in ('implementation', 'benchmarks', 'specs'):
            shutil.copytree(ROOT / name, stage / name, ignore=shutil.ignore_patterns('__pycache__'))
        checks = ('migration_destination_binding_z3.py', 'first_use_input_budget_z3.py', 'release_block_weight_archive_replay.py')
        transcripts = {}
        for name in checks:
            script = stage / 'implementation/formal' / name
            output = run([sys.executable, str(script)], stage, env)
            transcripts[name] = {'source_sha256': digest(script.read_bytes()), 'stdout_sha256': digest(output)}
        # Compile from the actual draft tree so relative imports use the same
        # sources the installed specification will use. Keep both PDFs private.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            staged_draft = Path(handle.name)
        try:
            staged_draft.write_bytes(candidate)
            pdf = Path(tmp) / 'private.pdf'
            command = ['typst', 'compile', '--root', str(ROOT), str(staged_draft), str(pdf)]
            run(command, ROOT, env)
            first = pdf.read_bytes()
            require(first.startswith(b'%PDF-'), 'first build lacks a PDF header')
            pdf.unlink()
            run(command, ROOT, env)
            require(first == pdf.read_bytes(), 'private builds differ')
            require(DRAFT.read_bytes() == original, 'draft changed during verification; retry against the newer text')
            if candidate != original:
                staged_draft.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(staged_draft, DRAFT)
        finally:
            if staged_draft.exists():
                staged_draft.unlink()
    require(DRAFT.read_bytes() == candidate, 'installed draft differs from verified source')
    print(json.dumps({'evidence_sha256': PINS, 'signing_layout': layout, 'successful_replays': transcripts, 'draft_sha256': digest(candidate), 'identical_private_builds': 2, 'private_pdf_sha256': digest(first), 'private_pdf_bytes': len(first)}, sort_keys=True))


if __name__ == '__main__':
    main()
