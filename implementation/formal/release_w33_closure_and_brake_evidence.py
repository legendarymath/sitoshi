"""Reconcile the W3.3 archival record and locate Core T-005 dispositions."""
from fractions import Fraction
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
REPLAYS = {
    'release_mldsa44_hint_reference_crossover_z3.py': '2ec67a0c9537fdb5adcd4f4b9225b2e0bf03c5344ca2db683e6b12dbc8ce879c',
    'release_sr1h_scalar_range_prefix_deficits_z3.py': '058499846abe50d24af075b46a0a1995bc0acfc472b0b718910034340038b6fb',
}
SHARDS = (358, 376, 406, 421, 488)
TASK = re.compile(r'\bt[\s_-]*0*5\b|community_t005', re.I)
DISPOSITION = re.compile(r'disposition|withdraw|inapplicab|outside|reject|reproduc|unresolved|open brake|closed|dismiss|release.block', re.I)
MARKER = '// release-editor: w33-closure-through-turn-1913'
NOTE = '''

// release-editor: w33-closure-through-turn-1913
= W3.3 release record through Turn 1913

Red-Team withdrew its W3.3 veto at Turn 1911. The rule charges 7,859 WU per SLH-DSA-128s check, including the 3-byte length prefix on a 7,856-byte signature. The ML-DSA-44 and Falcon charges remain 3,256 and 1,446 WU. At the SLH charge, 508 checks consume 3,992,372 WU before other block data. A 509th would exceed the block ceiling by 231 WU. Actual transactions must also fit their inputs, outputs and remaining witness data.

Turn 1907 tested 13 layouts on one server. Its worst normalized score was 0.86934 at 7,859 WU, against a pass threshold of 1. The minimum passing integer charge was 6,833 WU. The Turn 1911 closure replay selected a different worst layout and measured 0.86021, requiring 6,761 WU. The adopted charge exceeds the larger measured minimum by 1,026 WU. These timings cover warm native signature verification on that host. Consumer x86, ARM64 and Apple Silicon timings remain open under T-W33F1-XCPU. The release scope excludes FE-1 and SR-1H.

Turn 1910 independently confirmed the Turn 1909 witness crossover in 64 mined regtest sweeps of 32 inputs each. At six distinct funding keys, the MAYO-2 carrier saved 1,542 WU against Falcon. At seven keys it cost 489 WU more. A separate native check verified all 2,048 input signatures against the fixture digest. Bitcoin Core confirmed carrier weight. This experiment establishes no MAYO consensus admission.

Turn 1913 recovered the same SLH-DSA public key and byte-identical 7,856-byte deterministic payment signature from each of four public 48-byte key-generation fixtures. An independent implementation checked the top XMSS root. The 16-byte saving relative to the 64-byte expanded key counts raw backup material. Wallet metadata, target-firmware latency and physical leakage remain outside that measurement.
'''


def digest(data):
    return sha256(data).hexdigest()


def replay_formal():
    results = {}
    for name, expected in REPLAYS.items():
        script = Path(__file__).with_name(name)
        if digest(script.read_bytes()) != expected:
            raise ValueError(f'Formal replay source changed: {name}')
        run = subprocess.run([sys.executable, str(script)], cwd=ROOT, check=True,
                             stdout=subprocess.PIPE, timeout=60)
        results[name] = digest(run.stdout)
    return results


def verify_reported_floors():
    # A normalized score at charge C scales inversely with C. Use the full
    # rounding interval so a rounded display cannot decide a one-WU boundary.
    for turn, displayed, minimum in [(1907, '0.86934', 6833), (1911, '0.86021', 6761)]:
        center = Fraction(displayed)
        half_unit = Fraction(1, 200000)
        lo, hi = center - half_unit, center + half_unit
        score = z3.Real(f'score_{turn}')
        solver = z3.Solver()
        solver.add(score >= z3.Q(lo.numerator, lo.denominator),
                   score <= z3.Q(hi.numerator, hi.denominator))
        solver.add(z3.Or(7859 * score <= minimum - 1, 7859 * score > minimum))
        if solver.check() != z3.unsat:
            raise ValueError(f'Printed score does not establish the stated floor at turn {turn}')
    if divmod(4_000_000, 7859) != (508, 7628) or 7859 - 6833 != 1026:
        raise ValueError('W3.3 capacity or margin mismatch')


def brake_evidence(archive):
    # Return reviewable Core source locations. A filename, PASS string, or
    # absence of a match never automatically adjudicates a community report.
    evidence = {shard: [] for shard in SHARDS}
    sources = {DRAFT: archive}
    for area in ('implementation/redteam', 'implementation/formal', 'specs/drafts'):
        for path in sorted((ROOT / area).glob('*')):
            if path == Path(__file__).resolve() or not TASK.search(path.stem.replace('_', ' ')):
                continue
            if path.is_file() and path.suffix in {'.py', '.md', '.typ', '.json'}:
                sources[path] = path.read_text(encoding='utf-8')
    for path, source in sources.items():
        lines = source.splitlines()
        dedicated = path != DRAFT
        for shard in SHARDS:
            number = re.compile(rf'(?<![\d.]){shard}(?![\d.])')
            candidates = []
            for i, line in enumerate(lines):
                match = number.search(line)
                if not match:
                    continue
                # Anchor on the actual shard occurrence even in long Typst paragraphs.
                excerpt = line[max(0, match.start()-150):match.end()+230].strip()
                near = ' '.join(lines[max(0, i-1):i] + [excerpt] + lines[i+1:i+2])
                if not dedicated and not TASK.search(near):
                    continue
                candidates.append((bool(DISPOSITION.search(near)), i+1, excerpt))
            if candidates:
                _, line_no, excerpt = max(candidates, key=lambda item: (item[0], item[1]))
                evidence[shard].append({'file': str(path.relative_to(ROOT)), 'line': line_no, 'excerpt': excerpt})
    return evidence


def stage_archive(original):
    appendix = NOTE.encode('utf-8')
    if MARKER.encode() in original and not original.endswith(appendix):
        # Later turns can extend the archive after this note.
        if original.count(appendix) != 1:
            raise ValueError('Existing W3.3 note differs; reconcile the archival text')
    proposed = original if MARKER.encode() in original else original + appendix
    with tempfile.TemporaryDirectory() as build:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as src:
            candidate = Path(src.name)
        try:
            candidate.write_bytes(proposed)
            pdf = Path(build) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)],
                           cwd=ROOT, check=True, timeout=90)
            with pdf.open('rb') as rendered:
                if rendered.read(5) != b'%PDF-':
                    raise ValueError('Typst output lacks PDF header')
            if DRAFT.read_bytes() != original:
                raise RuntimeError('Archival source changed during compilation')
            if proposed != original:
                candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
                os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return digest(proposed)


def main():
    if digest(PUBLIC.read_bytes()) != PUBLIC_HASH:
        raise ValueError('Published v0.9 differs from its recorded SHA-256')
    replay_hashes = replay_formal()
    verify_reported_floors()
    original = DRAFT.read_bytes()
    evidence = brake_evidence(original.decode('utf-8'))
    draft_hash = stage_archive(original)
    for shard in SHARDS:
        print(json.dumps({'T-005_shard': shard, 'core_source_leads': evidence[shard]}, sort_keys=True))
    print(json.dumps({'formal_and_typst': 'PASS', 'public_v09_sha256': PUBLIC_HASH,
                      'draft_sha256': draft_hash, 'formal_stdout_sha256': replay_hashes,
                      'core_source_matches_by_shard': {k: len(v) for k, v in evidence.items()},
                      'W33_veto': 'withdrawn at Turn 1911',
                      'release_decision': 'pending review of T-005 dispositions'}, sort_keys=True))


if __name__ == '__main__':
    main()
