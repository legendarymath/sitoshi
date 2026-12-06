"""Repair historical timing claims and verify the private v0.9 draft on the Core pod."""
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
AUDIT = ROOT / 'implementation/redteam/sit_bip_0001_v09_sentence_gate_and_annex_p6_f20_wallclock_quota_audit.py'
OLD_FE = '2301/2090'
OLD_FD = '1256/1045'
LIMIT = '7062907/6415360'
FD_COST = '5041162/4840145'
V08 = 'a13db4e347aedf30a487bc180ec117407df5733371c7feb2a6686d872e473ef8'
ARCHIVAL_PREFIX = 'The earlier timing calculation reported “'
SR_NOTE = '''
== BIP-32 master chain-code proof size

Turn 1655 compared two proofs of the same 256-bit master chain code using the same encoder and 219 repetitions. Removing gates used only by the private half of the digest eliminated 1,004 AND gates and saved 27,375 serialized bytes. The resulting proof occupied 3,072,170 bytes. Across four alternating trials per circuit on one pinned RunPod CPU, median verification time was 299.972 ms for the full circuit and 297.221 ms for the sliced circuit. Turn 1650 used different opening framing. Binding the seed to the wallet public key and derivation path remains open under SIT-BIP-0501.
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def check_archive():
    releases = ROOT / 'specs/releases'
    manifest = (releases / 'SHA256SUMS.txt').read_text().splitlines()
    hashes = {}
    for line in manifest:
        if not line.strip():
            continue
        expected, name = line.split(maxsplit=1)
        name = Path(name.lstrip('*')).name
        if name in hashes or not re.fullmatch(r'[0-9a-fA-F]{64}', expected):
            raise ValueError(f'Invalid archive entry for {name}')
        actual = digest((releases / name).read_bytes())
        if actual != expected.lower():
            raise ValueError(f'Archive checksum mismatch for {name}')
        hashes[name] = actual
    required = {f'Sitoshi-PQ-BTC-v0.{i}.pdf' for i in range(1, 9)}
    if not required <= hashes.keys() or hashes['Sitoshi-PQ-BTC-v0.8.pdf'] != V08:
        raise ValueError('Published baseline differs from the Turn 1657 archive')
    return hashes


def revise(text):
    edits = []
    result = []
    in_raw = False
    for number, line in enumerate(text.splitlines(keepends=True), 1):
        if line.lstrip().startswith('```'):
            in_raw = not in_raw
        if in_raw or not any(value in line for value in (OLD_FE, OLD_FD)):
            result.append(line)
            continue
        # Preserve tables, source examples and Typst directives. The independent
        # gate still reads the entire source and must clear any remaining match.
        if line.lstrip().startswith(('#', '//', '=', '[', '$', '```')):
            result.append(line)
            continue
        sentences = re.split(r'(?<=[.!?])(?=[ \t]+\S)', line)
        for index, sentence in enumerate(sentences):
            if not any(value in sentence for value in (OLD_FE, OLD_FD)):
                continue
            if ARCHIVAL_PREFIX in sentence:
                continue
            if re.search(r'\b(?:exceeds?|exceeded|inadmissible|unsafe|over budget)\b', sentence, re.I):
                continue
            match = re.fullmatch(r'(\s*(?:[-+]\s+)?)(\S.*?)([.!?]?)(\s*)', sentence, re.S)
            if not match:
                raise ValueError(f'Unrecognized prose at line {number}')
            indent, body, _, tail = match.groups()
            if OLD_FD in body:
                qualification = 'the quoted FD-1 result assumes the earlier row set, and its pairing with FE-1 at `2301/2090` exceeds the five-row work budget even with zero FD-1 checks'
            else:
                qualification = 'that FE-1 cost exceeds the five-row work ceiling even with zero FD-1 checks'
            sentences[index] = f'{indent}{ARCHIVAL_PREFIX}{body}”, but {qualification}.{tail}'
            edits.append({'line': number, 'before': sentence.strip(), 'after': sentences[index].strip()})
        result.append(''.join(sentences))
    candidate = ''.join(result)
    if not all(value in candidate for value in (LIMIT, FD_COST, 'Annex P')):
        raise ValueError('Expected mixed-block result or Annex P scope text missing')
    proof_already_recorded = re.search(r'(?<!\d)3,?072,?170(?!\d)', candidate) is not None
    if not proof_already_recorded:
        newline = '\r\n' if '\r\n' in text else '\n'
        candidate = candidate.rstrip('\r\n') + newline + SR_NOTE.replace('\n', newline)
    return candidate, edits, not proof_already_recorded


def install_if_current(expected, replacement):
    mode = stat.S_IMODE(DRAFT.stat().st_mode)
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.v09-sentence-', delete=False) as tmp:
        path = Path(tmp.name)
        try:
            tmp.write(replacement)
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            path.unlink(missing_ok=True)
            raise
    try:
        path.chmod(mode)
        if DRAFT.read_bytes() != expected:
            raise RuntimeError('Draft changed during verification. Preserve the newer edit.')
        os.replace(path, DRAFT)
    finally:
        path.unlink(missing_ok=True)


def read_report(output):
    decoder = json.JSONDecoder()
    for match in re.finditer(r'(?m)^\{', output):
        try:
            report, _ = decoder.raw_decode(output[match.start():])
        except ValueError:
            continue
        if isinstance(report, dict) and report.get('status') == 'PASS':
            return report
    raise RuntimeError('Turn 1654 did not emit a structured PASS report')


def gate_fields(node, path=()):
    if not isinstance(node, dict):
        return
    for key, value in node.items():
        location = path + (key,)
        yield location, value
        yield from gate_fields(value, location)


def run_gate():
    proc = subprocess.run([sys.executable, str(AUDIT)], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=240)
    if proc.returncode:
        raise RuntimeError(f'Turn 1654 exited {proc.returncode}\n{proc.stderr[-3000:]}\n{proc.stdout[-2000:]}')
    report = read_report(proc.stdout)
    lists = {}
    votes = {}
    for path, value in gate_fields(report):
        key = path[-1].lower()
        label = '.'.join(path)
        if 'blocker' in key and isinstance(value, list):
            lists[label] = value
        if isinstance(value, str) and ('vote' in key or 'verdict' in key):
            votes[label] = value
    if not lists or any(lists.values()):
        raise RuntimeError(f'Turn 1654 blocker lists: {lists}\n{proc.stderr[-1600:]}')
    # Require the combined gate's own disposition. A nested prior-turn vote
    # alone cannot authorize an editorial pass. Reported votes remain advisory.
    approval = re.compile(r'\bAPPROVE(?:_NEXT_TURN)?\b', re.I)
    summary = '\n'.join(line for line in proc.stdout.splitlines() if line.startswith('PASS:'))
    combined_vote = any(approval.fullmatch(v.strip()) for k, v in votes.items() if '.' not in k or '1651' not in k and '1647' not in k)
    if not (combined_vote or re.search(r'\bvote\s+APPROVE(?:_NEXT_TURN)?\b', summary, re.I)):
        raise RuntimeError(f'Combined audit disposition needs inspection: {votes}\n{summary}')
    return {'blockers': lists, 'reported_dispositions': votes, 'summary': summary}


def main():
    archived = check_archive()
    original = DRAFT.read_bytes()
    candidate, edits, added = revise(original.decode('utf-8'))
    if revise(candidate)[0] != candidate:
        raise RuntimeError('Draft correction is not idempotent')
    proposed = candidate.encode('utf-8')
    changed = proposed != original
    if changed:
        install_if_current(original, proposed)
    try:
        with tempfile.TemporaryDirectory(prefix='sitoshi-private-v09-') as work:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(DRAFT), str(Path(work) / 'proof.pdf')], cwd=ROOT, check=True, timeout=180)
        gate = run_gate()
        if DRAFT.read_bytes() != proposed or check_archive() != archived:
            raise RuntimeError('Verified inputs changed during the gate')
    except BaseException:
        if changed and DRAFT.read_bytes() == proposed:
            install_if_current(proposed, original)
        raise
    print(json.dumps({'status': 'PASS', 'before_sha256': digest(original), 'draft_sha256': digest(proposed),
                      'sentence_edits': edits, 'turn_1655_note_added': added, 'turn_1654': gate,
                      'audit_sha256': digest(AUDIT.read_bytes()), 'archive_entries_verified': len(archived),
                      'public_release': False}, ensure_ascii=False))


if __name__ == '__main__':
    main()
