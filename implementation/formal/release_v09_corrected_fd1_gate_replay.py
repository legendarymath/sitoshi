"""Check the current archival source against the audit that issued the FD-1 veto."""
import hashlib
import json
import re
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
GATE = ROOT / 'implementation/redteam/sit_bip_0001_v09_fd1_joint_polygon_and_stale_fd1_claim_audit.py'
TURN_1653_DRAFT = 'b9ed0af66f477e0b15f665611b75b12869cad08f17268c9cbc6923da8027ffbe'
V08 = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
FE = F(7062907, 6415360)
FD = F(5041162, 4840145)
WORK_LIMIT = F(6 * 2306, 5)  # Stock Falcon verification times per block.


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def public_archive():
    lines = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    verified = {}
    for minor in range(1, 9):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        entries = [line for line in lines if name in line]
        if len(entries) != 1:
            raise ValueError(f'Expected one manifest entry for {name}, found {len(entries)}')
        hashes = re.findall(r'(?<![0-9a-fA-F])[0-9a-fA-F]{64}(?![0-9a-fA-F])', entries[0])
        actual = digest(RELEASES / name)
        if len(hashes) != 1 or actual != hashes[0].lower():
            raise ValueError(f'Manifest mismatch for {name}')
        verified[name] = actual
    if verified['Sitoshi-PQ-BTC-v0.8.pdf'] != V08:
        raise ValueError('v0.8 differs from the published Turn 1653 digest')
    return verified


def rational(value):
    return z3.RealVal(str(value))


def prove(label, assumptions, violation):
    solver = z3.Solver()
    solver.set(timeout=60000)
    solver.add(*assumptions, violation)
    outcome = solver.check()
    if outcome != z3.unsat:
        detail = solver.model() if outcome == z3.sat else solver.reason_unknown()
        raise RuntimeError(f'{label}: {outcome}, {detail}')
    return str(outcome)


def check_timing():
    fe, fd, falcon, ml, slh = z3.Ints('fe fd falcon ml slh')
    weight = 1018 + 1591 * fe + 1780 * fd + 1446 * falcon + 3256 * ml + 6721 * slh
    allowed = [fe >= 0, fd >= 0, falcon >= 0, ml >= 0, slh >= 0, weight <= 4000000]
    stock_work = falcon + rational(F(2306, 1024)) * ml + rational(F(2306, 496)) * slh
    work = stock_work + rational(FE) * fe + rational(FD) * fd
    # Replace every FD-1 with one FE-1 at the proved ceiling. All stock rows stay in the block.
    folded_weight = 1018 + 1591 * (fe + fd) + 1446 * falcon + 3256 * ml + 6721 * slh
    folded_work = stock_work + rational(FE) * (fe + fd)
    proofs = {
        'replacement_weight': prove('replacement weight', allowed, folded_weight != weight - 189 * fd),
        'replacement_understates_work': prove('replacement work', allowed, folded_work < work),
        'zero_fd_block_over_ceiling': prove('zero-FD ceiling', [*allowed, fd == 0], work > rational(WORK_LIMIT)),
    }
    # The same zero-FD witness binds even when FD-1 is admitted at the measured cost.
    binding_weight = 1018 + 2506 * 1591 + 6 * 1446 + 3256
    binding_work = 2506 * FE + 6 + F(2306, 1024)
    if binding_weight != 3999996 or binding_work != WORK_LIMIT or FD > FE:
        raise ValueError('Binding block or replacement premise failed exact arithmetic')
    return {'z3': proofs, 'fe_limit': str(FE), 'recorded_fd_cost': str(FD),
            'replacement_saves_WU_per_fd': 189, 'binding_weight_WU': binding_weight,
            'binding_normalized_work': str(binding_work / 2306)}


def check_current_veto_gate():
    run = subprocess.run([sys.executable, str(GATE)], cwd=ROOT, capture_output=True,
                         text=True, errors='replace', timeout=240)
    if run.returncode:
        raise RuntimeError(f'Turn 1651 exited {run.returncode}\n{run.stdout[-2500:]}\n{run.stderr[-1500:]}')
    summaries = [line.strip() for line in run.stdout.splitlines() if line.startswith('PASS: five-row polygon')]
    if len(summaries) != 1:
        raise ValueError(f'Expected one Turn 1651 verdict, found {len(summaries)}')
    summary = summaries[0]
    counts = re.search(r'\bTurn 1647 stale (\d+);\s*blockers (\d+);\s*vote\s+(.+)$', summary)
    joint = re.search(r'FE-1 limit at FD-1\s+(\d+/\d+)\s*=\s*(\d+/\d+)', summary)
    if not counts or not joint:
        raise ValueError(f'Unrecognized Turn 1651 verdict: {summary}')
    if (int(counts[1]), int(counts[2])) != (0, 0):
        raise ValueError(f'Turn 1651 still reports a release blocker: {summary}')
    if (F(joint[1]), F(joint[2])) != (FD, FE):
        raise ValueError(f'Turn 1651 disagrees with the independent timing check: {summary}')
    return {'summary': summary, 'gate_vote_text': counts[3]}


def main():
    draft_hash = digest(DRAFT)
    gate_hash = digest(GATE)
    archive = public_archive()
    timing = check_timing()
    gate = check_current_veto_gate()
    if digest(DRAFT) != draft_hash or digest(GATE) != gate_hash:
        raise RuntimeError('Source changed during replay; rerun against one revision')
    print(json.dumps({'status': 'PASS', 'draft_sha256': draft_hash,
                      'matches_turn_1653_draft': draft_hash == TURN_1653_DRAFT,
                      'turn_1651_gate_sha256': gate_hash, 'turn_1651': gate,
                      'z3_version': z3.get_version_string(), 'timing': timing,
                      'verified_public_pdfs': archive, 'public_release': False,
                      'scope': 'Archived R6.5 model at the recorded FD-1 cost. Device timing and council votes are recorded separately.'}, sort_keys=True))


if __name__ == '__main__':
    main()
