"""Replay release evidence, validate the archival draft, and check issued PDF hashes."""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from fractions import Fraction
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / 'implementation/formal'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
MARKER = '// sitoshi-release-v1.1-frontier-receipt'
SECTION = '''// sitoshi-release-v1.1-frontier-receipt
#pagebreak()
= v1.1 verified research record

== How much signature work fits in 810,000 WU?

The adopted W3.3 model charges 3,256 WU per ML-DSA-44 check, 1,446 per Falcon check and 7,859 per SLH-DSA check. At the weight reported by T-005 shard 460, the unique maximizing mix is 239 ML-DSA checks, 22 Falcon checks and zero SLH-DSA checks. It uses 809,996 WU and buys exactly 286831/1180672 reference blocks of modeled signature work. The earlier example of 248 ML-DSA checks and one Falcon check falls below this maximum. Transaction framing can reduce the space available for checks. Turns 1948, 1950, 1951 and 1955 establish the bound and trace the community report. Its reported ratio has no established conversion to elapsed Core CPU time.

The Red-Team ledger cleared the five earlier T-005 reports under W3.3 in Turn 1923. Turns 1948 and 1950 cleared shard 460 at its stated weight. Turn 1953 separately bounded W3.3 signature-work density at 1.19971 times the reference density across block weights. The T-018 relay-pinning counts measure a different outcome.

== Falcon disclosure pricing at the 685-byte boundary

SIT-BIP-0304 R6.5.4 passed the x86 slope test at 0.000980 Falcon-verification units per byte against a limit of 0.0020754. At exactly 685 bytes, however, the slowest tested encoding cost 123.38 ns more than the even encoding. The measured allowance was 7.54 ns. A surcharge beginning at byte 686 leaves that boundary unchanged (Turns 1954 and 1960).

R6.5.5 raised the base charge from 1,591 to 1,602 WU. In the Turn 1958 calculation, 1,601 WU allowed 237.17 ns and 1,602 WU allowed 260.88 ns. The latter covered twice the earlier 123.38 ns observation. Above 685 bytes the rule adds two surcharge WU per extra operand byte alongside its ordinary witness WU. Counting both gives three marginal WU per byte.

The fresh Core x86 panel covered five encodings at each of 2,901 lengths. Its measured slope was 0.000315 Falcon-verification units per byte. At the boundary the measured uplift was 108.65 ns against a half-budget of 130.44 ns. This clears the R6.5.5 x86 gate. The proposal remains under review for deployment across architectures.

== Falcon payment encoding and relay

Turn 1949 verified 256 payment conversions in each direction between stock compressed and padded Falcon encodings. All 512 changed-digest controls failed verification. Turn 1955 checked the serialization boundary separately. With 392 unary zero bits the field occupies 666 bytes. With 393 it needs 667 bytes. These boundary examples use synthetic coefficient encodings.

Turn 1957 tested the distinction between stock verification and the SIT-BIP-0002 witness rule. Raw liboqs accepted a length-class mutation for each of the 256 padded samples. The consensus wrapper rejected all 7,903 padded-sample mutations. The adopted algorithm row requires the 666-byte field.

Turn 1956 tested a relay format that lets a receiver recover the original witness. The baseline payload was 106,657 bytes and the experimental payload was 105,962 bytes across 64 signed transactions. All 64 original witness transaction IDs matched after reconstruction. The 695-byte saving applies to that relay sample. Turn 1959 stopped at compilation, so signer latency and stack use with general-purpose registers remain unmeasured in that experiment.
'''


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def issued_pdf(version):
    name = f'Sitoshi-PQ-BTC-{version}.pdf'
    pdf = RELEASES / name
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    entries = []
    for line in manifest.splitlines():
        gnu = re.fullmatch(r'\s*([0-9a-fA-F]{64})\s+\*?(.+?)\s*', line)
        bsd = re.fullmatch(r'\s*SHA256\s*\((.+?)\)\s*=\s*([0-9a-fA-F]{64})\s*', line)
        if gnu:
            digest, path = gnu.groups()
        elif bsd:
            path, digest = bsd.groups()
        else:
            continue
        if Path(path).name == name:
            entries.append(digest.lower())
    data = pdf.read_bytes()
    actual = hashlib.sha256(data).hexdigest()
    require(data.startswith(b'%PDF-') and data.rstrip().endswith(b'%%EOF'), f'Invalid PDF framing for {name}')
    require(entries == [actual], f'Missing, duplicated or mismatched manifest entry for {name}')
    if version == 'v1.0':
        require(len(data) == 1091806 and actual.startswith('1b0739b52294'), 'Unexpected v1.0 baseline')
    return {'file': name, 'bytes': len(data), 'sha256': actual}


def replay(filename):
    result = subprocess.run([sys.executable, str(FORMAL / filename)], cwd=ROOT, env={**os.environ, 'PYTHONOPTIMIZE': '0'}, capture_output=True, text=True, timeout=180)
    if result.returncode:
        raise RuntimeError(f'{filename} exited {result.returncode}\n{result.stdout[-2500:]}\n{result.stderr[-2500:]}')
    require(bool(result.stdout.strip()), f'{filename} emitted no replay receipt')
    print(f'[{filename}]\n{result.stdout[-1800:]}', flush=True)
    return {'script': filename, 'source_sha256': hashlib.sha256((FORMAL / filename).read_bytes()).hexdigest(), 'exit': result.returncode}


def verify_release_numbers():
    # Work in integer units of 1/lcm(1024,2306,496) reference blocks.
    from math import lcm
    refs = (1024, 2306, 496)
    scale = lcm(*refs)
    m, f, s = z3.Ints('v11_m v11_f v11_s')
    counts = (m, f, s)
    cost = 3256*m + 1446*f + 7859*s
    work = sum(n * (scale // h) for n, h in zip(counts, refs))
    target = Fraction(286831, 1180672) * scale
    require(target.denominator == 1, 'Incompatible reference-work scale')
    solver = z3.Solver()
    solver.add(m >= 0, f >= 0, s >= 0, cost <= 810000)
    checks = {}
    def check(label, condition, expected):
        solver.push()
        solver.add(condition)
        result = solver.check()
        solver.pop()
        require(result == expected, f'{label} returned {result}')
        checks[label] = str(result)
    check('published_mix', z3.And(m == 239, f == 22, s == 0, cost == 809996, work == target.numerator), z3.sat)
    check('strictly_larger_work', work > target.numerator, z3.unsat)
    check('second_maximizer', z3.And(work == target.numerator, z3.Or(m != 239, f != 22, s != 0)), z3.unsat)
    # Integer hundredths of a nanosecond. These compare archived measurements.
    require(23717 < 2 * 12338 <= 26088, 'Prior uplift fails the quoted twofold test')
    require(2 * 10865 <= 26088 and 106657 - 105962 == 695, 'Fresh timing or relay arithmetic disagrees')
    return checks


def stage_archive():
    original = DRAFT.read_bytes()
    text = original.decode('utf-8').replace('\r\n', '\n')
    if MARKER in text:
        require(text.count(MARKER) == 1 and SECTION in text, 'Conflicting v1.1 archive section')
        candidate = original
    else:
        newline = '\r\n' if b'\r\n' in original else '\n'
        candidate = original + ('\n\n' + SECTION).replace('\n', newline).encode('utf-8')
    with tempfile.TemporaryDirectory() as tmp:
        pdf = Path(tmp) / 'archive-preview.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            stage = Path(stream.name)
        try:
            stage.write_bytes(candidate)
            shutil.copymode(DRAFT, stage)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(pdf)], cwd=ROOT, check=True, timeout=240)
            preview = pdf.read_bytes()
            require(preview.startswith(b'%PDF-') and preview.rstrip().endswith(b'%%EOF'), 'Incomplete preview')
            require(DRAFT.read_bytes() == original, 'Archival draft changed during verification')
            if candidate != original:
                os.replace(stage, DRAFT)
        finally:
            stage.unlink(missing_ok=True)
    return {'draft_sha256': hashlib.sha256(candidate).hexdigest(), 'typst_compile': 'PASS'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-issued', choices=('v1.0', 'v1.1'))
    args = parser.parse_args()
    if args.check_issued:
        print(json.dumps(issued_pdf(args.check_issued), sort_keys=True))
        return
    baseline = issued_pdf('v1.0')
    replays = [replay(name) for name in ('release_mldsa44_hint_reference_crossover_z3.py', 'release_sr1h_scalar_range_prefix_deficits_z3.py')]
    checks = verify_release_numbers()
    archive = stage_archive()
    print(json.dumps({'status': 'PASS', 'baseline': baseline, 'formal_replays': replays, 'shard460': checks, 'archive': archive, 'z3': z3.get_version_string()}, sort_keys=True))


if __name__ == '__main__':
    main()
