from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PDF = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.8.pdf'
PDF_HASH = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
R65 = ROOT / 'implementation/formal/release_r65_mixed_row_work_bound_z3.py'
R65_HASH = '340a2347d5d8ac6a4ead079810a4ea3ef8bb18aa10536a8893c998d640ba16ec'
GATE = ROOT / 'implementation/redteam/community_t005_s421_s378_oracle_and_release_scope_gate.py'
MARKER = b'// release-editor-v09-scope-and-fe1-mixed-block-v1'
SCOPE = 'Annex P is excluded from v0.9.'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rational(value):
    return z3.RealVal(str(value))


def expect(result, *constraints):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    actual = solver.check()
    require(actual == result, f'expected {result}, obtained {actual}')


def check_block():
    # One block in the five-row model. FD-1 and SLH-DSA have count zero here.
    fe, falcon, ml = 2506, 6, 1
    weight = 1018 + 1591 * fe + 1446 * falcon + 3256 * ml
    require(weight == 3999996 and weight <= 4000000, 'weight mismatch')
    honest_falcon, honest_ml = 2306, 1024
    ceiling = Fraction(6, 5)
    fixed_work = Fraction(falcon, honest_falcon) + Fraction(ml, honest_ml)
    limit = (ceiling - fixed_work) * honest_falcon / fe
    old = Fraction(2301, 2090)
    require(limit == Fraction(7062907, 6415360) and limit < old, 'timing limit mismatch')
    time = z3.Real('fe1_time_in_stock_falcon_units')
    work = (fe * time + falcon) / honest_falcon + rational(Fraction(ml, honest_ml))
    expect(z3.unsat, time >= 0, time <= rational(limit), work > rational(ceiling))
    expect(z3.unsat, time > rational(limit), work <= rational(ceiling))
    expect(z3.sat, time == rational(old), work > rational(ceiling))
    require(fixed_work + fe * limit / honest_falcon == ceiling, 'boundary is not attained')
    return {'weight_WU': weight, 'fe1': fe, 'stock_falcon': falcon, 'ml_dsa_44': ml,
            'old_limit': str(old), 'binding_limit': str(limit),
            'work_at_old_limit': str(fixed_work + fe * old / honest_falcon)}


def replay(path):
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=120)
    require(result.returncode == 0, f'{path.name} failed\n{result.stdout[-3500:]}')
    return result.stdout


def archive_section(block):
    text = f'''\n\n{MARKER.decode()}\n== v0.9 release scope and verification work\n\n{SCOPE} The council has deferred the relay extension. AP-F13, AP-F16 and AP-F17 remain with its separate adoption review. The adopted SIT-BIP-0002 consensus rows retain their existing charges. Red-Team records its own release vote.\n\nTurn 1639 checked the three community work claims against the stock PQ rows. Its upper bounds using signature bytes alone were 0.52732× for shard 421, zero for shard 378 and 0.416305× for shard 508, in honest-block equivalents. The 640 WU reported by shard 378 cannot hold the smallest 666-byte signature in that model. With R6.5 charges, the global three-row maximum was 21958553/18300416, below 1.2×. These bounds cover modeled PQ verification work.\n\nTurn 1640 added ML-DSA-44 and SLH-DSA-SHA2-128s to the three-row FE-1 timing table. Eight of its eleven earlier vertices then fell outside the permitted region. One binding block uses {block['fe1']:,} FE-1 checks, six stock Falcon checks and one ML-DSA-44 check. Including 1,018 WU overhead, it weighs {block['weight_WU']:,} WU. If an FE-1 check takes $t$ stock Falcon checks' worth of CPU time, this block costs $(2506 t + 6) / 2306 + 1 / 1024$ honest blocks. Setting that expression equal to $6/5$ gives $t = 7062907/6415360$. Using $2301/2090$ exceeds the budget. This is a modeled timing limit. ARM64 measurements remain pending.\n'''
    return text.encode('utf-8')


def replace_checked(expected, replacement):
    fd, name = tempfile.mkstemp(prefix='.v09-scope-', suffix='.typ', dir=DRAFT.parent)
    staged = Path(name)
    try:
        with os.fdopen(fd, 'wb') as stream:
            stream.write(replacement)
            stream.flush()
            os.fsync(stream.fileno())
        staged.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        require(DRAFT.read_bytes() == expected, 'draft changed during verification')
        os.replace(staged, DRAFT)
    finally:
        staged.unlink(missing_ok=True)


def private_compile(candidate):
    # Keep the source beside the draft so relative Typst imports resolve identically.
    with tempfile.TemporaryDirectory(prefix='sitoshi-v09-scope-') as tmp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.v09-proof-', suffix='.typ', delete=False) as stream:
            source = Path(stream.name)
        try:
            source.write_bytes(candidate)
            output = Path(tmp) / 'private.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(output)],
                           cwd=ROOT, check=True, timeout=100)
            with output.open('rb') as stream:
                require(stream.read(5) == b'%PDF-', 'private typesetting failed')
        finally:
            source.unlink(missing_ok=True)


def main():
    require(digest(PDF) == PDF_HASH, 'published v0.8 digest mismatch')
    require(digest(R65) == R65_HASH, 'R6.5 replay source differs from Turn 1640')
    gate_hash = digest(GATE)
    block = check_block()
    replay(R65)
    original = DRAFT.read_bytes()
    section = archive_section(block)
    if MARKER in original:
        require(original.count(MARKER) == 1 and section in original, 'archived section needs review')
        candidate = original
    else:
        candidate = original + section
    private_compile(candidate)
    changed = candidate != original
    if changed:
        replace_checked(original, candidate)
    try:
        require(DRAFT.read_bytes() == candidate, 'gate input differs from compiled text')
        report = replay(GATE)
        summaries = [line for line in report.splitlines() if line.startswith('PASS:') and 'Annex P in release:' in line]
        require(len(summaries) == 1, 'missing Red-Team release summary\n' + report[-2500:])
        scope_status = summaries[0].split('Annex P in release:', 1)[1].split(';', 1)[0].strip()
        require('EXCLUDED' in scope_status.upper(), 'gate scope requires review: ' + summaries[0])
        require(digest(GATE) == gate_hash, 'Red-Team source changed during replay')
        require(digest(PDF) == PDF_HASH, 'public v0.8 digest changed')
        require(DRAFT.read_bytes() == candidate, 'draft changed during gate replay')
    except BaseException:
        if changed and DRAFT.read_bytes() == candidate:
            replace_checked(candidate, original)
        raise
    print(json.dumps({'status': 'PASS', 'mixed_block': block, 'z3': z3.get_version_string(),
                      'r65_replay_sha256': R65_HASH, 'red_team_gate_sha256': gate_hash,
                      'red_team_summary': summaries[0], 'draft_sha256': digest(DRAFT),
                      'v08_sha256': PDF_HASH, 'public_release': False,
                      'scope': 'Private editorial exclusion and a binding modeled block. Council votes are recorded separately.'}))


if __name__ == '__main__':
    main()
