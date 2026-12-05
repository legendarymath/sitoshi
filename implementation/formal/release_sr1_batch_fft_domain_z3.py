"""Check the native FFT domain required by the SR-B batch row model."""
import hashlib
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
R6 = 'specs/drafts/sit_bip_0501_r6_batch_receipt_floor.py'
SLH = 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
GOLD = (1 << 64) - (1 << 32) + 1
ROW_COUNT = 435760
BEGIN = '// begin release SR-B native FFT domain check'
END = '// end release SR-B native FFT domain check'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def replay(relative):
    path = ROOT / relative
    digest = sha(path)
    result = subprocess.run([sys.executable, str(path)], cwd=ROOT, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=150)
    if result.returncode:
        raise RuntimeError(f'{relative} exited {result.returncode}\n{result.stdout[-4000:]}')
    check(sha(path) == digest, f'source changed during replay: {relative}')
    return result.stdout, {'exit': result.returncode, 'sha256': digest}


def replay_profiles(output):
    pattern = (r'N=\s*(\d+)\s+rows>=\s*(\d+)\s+padded\s+2\^(\d+):\s*'
               r'A>=\s*(\d+)\s+B\s*\(rate\s+1/(\d+)\s+q=(\d+)\)')
    profiles = {}
    for match in re.finditer(pattern, output):
        owners, rows, log_rows, size, blowup, queries = map(int, match.groups())
        check(owners > 0 and rows == owners * ROW_COUNT, 'R6 row model changed')
        check(log_rows == (rows - 1).bit_length(), 'R6 padding changed')
        check(blowup == 64 and queries == 64, 'R6 selected another profile')
        profiles[owners] = dict(owners=owners, rows=rows, log_rows=log_rows,
                                domain_log2=log_rows + 6, r6_modeled_bytes=size)
    expected = {1 << i for i in range(1, 11)}
    check(expected <= profiles.keys(), 'missing R6 replay rows')
    check(profiles[1024]['r6_modeled_bytes'] == 467688, 'R6 byte calibration changed')
    return [profiles[n] for n in sorted(expected)]


def root_certificate(p, bits):
    """A half-power of -1 forces every prime factor to exceed 2**bits.

    With p below (2**bits + 1)**2 this also certifies primality.
    The odd cofactor makes the reported two-adicity exact.
    """
    order = 1 << bits
    k, rem = divmod(p - 1, order)
    check(rem == 0 and k % 2 == 1 and 0 < k < order, 'invalid certificate shape')
    for base in range(2, 66):
        root = pow(base, k, p)
        if pow(root, order // 2, p) == p - 1:
            check(pow(root, order, p) == 1, 'full order check failed')
            return dict(prime=p, two_adicity=bits, odd_cofactor=k, base=base, root=root)
    return None


def alternative_field():
    bits = 35
    top_k = ((1 << 64) - 2) >> bits
    for k in range(top_k, top_k - 2048, -2):
        cert = root_certificate((k << bits) + 1, bits)
        if cert is not None:
            return cert
    raise ValueError('no certified alternative in the search interval')


def evaluate(coefficients, x, p):
    value = 0
    for coefficient in reversed(coefficients):
        value = (value * x + coefficient) % p
    return value


def fold_checks(cert, log_domain):
    """Compare interpolation from four openings with coefficient decomposition."""
    p = cert['prime']
    bits = cert['two_adicity']
    check(2 <= log_domain <= bits, 'requested domain exceeds field capacity')
    size = 1 << log_domain
    root = pow(cert['root'], 1 << (bits - log_domain), p)
    check(pow(root, size // 2, p) == p - 1, 'derived domain has short order')
    quarter_root = pow(root, size // 4, p)
    coeff = [int.from_bytes(hashlib.sha256(f'SR-B polynomial {i}'.encode()).digest(), 'big') % p
             for i in range(37)]
    indices = [0, 1, size // 4 - 1]
    indices.extend(int.from_bytes(hashlib.sha256(f'SR-B row {i}'.encode()).digest(), 'big')
                   % (size // 4) for i in range(16))
    inv4 = pow(4, -1, p)
    for index in sorted(set(indices)):
        x = pow(root, index, p)
        openings = [evaluate(coeff, x * pow(quarter_root, j, p) % p, p) for j in range(4)]
        recovered = []
        for r in range(4):
            fourier_sum = sum(value * pow(quarter_root, (-j * r) % 4, p)
                              for j, value in enumerate(openings))
            recovered.append(fourier_sum * inv4 * pow(x, -r, p) % p)
        y = pow(x, 4, p)
        direct = [evaluate(coeff[r::4], y, p) for r in range(4)]
        check(recovered == direct, 'radix-4 coefficients disagree')
        for beta in (0, 1, 7, p - 1):
            check(evaluate(recovered, beta, p) == evaluate(direct, beta, p), 'fold mismatch')
    return len(set(indices))


def owner_boundary(bits, blowup):
    capacity = (1 << bits) // blowup
    last = capacity // ROW_COUNT
    owners = z3.Int('owners')
    solver = z3.Solver()
    solver.add(owners > 0, ROW_COUNT * owners <= capacity, owners > last)
    check(solver.check() == z3.unsat, 'larger batch fits row floor')
    solver = z3.Solver()
    solver.add(owners == last, owners > 0, ROW_COUNT * owners <= capacity)
    check(solver.check() == z3.sat, 'boundary batch fails row floor')
    for n, expected in ((last, True), (last + 1, False)):
        padded = 1 << (ROW_COUNT * n - 1).bit_length()
        check((padded * blowup <= (1 << bits)) == expected, 'padding boundary differs')
    return dict(last_at_row_floor=last, spare_rows=capacity - last * ROW_COUNT,
                boundary='sat', above_boundary='unsat')


def update_archive(section):
    original = DRAFT.read_bytes()
    content = original.decode('utf-8')
    check(content.count(BEGIN) == content.count(END) <= 1, 'ambiguous archive markers')
    if BEGIN in content:
        start = content.index(BEGIN)
        stop = content.index(END, start) + len(END)
        updated = content[:start] + section + content[stop:]
    else:
        updated = content.rstrip() + '\n\n' + section + '\n'
    if updated == content:
        return 'already current'
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as out:
        candidate = Path(out.name)
    try:
        candidate.write_bytes(updated.encode('utf-8'))
        with tempfile.TemporaryDirectory() as temp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(temp) / 'draft.pdf')], cwd=ROOT, check=True, timeout=80)
        check(DRAFT.read_bytes() == original, 'archival draft changed during verification')
        candidate.chmod(stat.S_IMODE(DRAFT.stat().st_mode))
        os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    check(sha(public) == PUBLIC_SHA, 'v0.7 checksum mismatch')
    _, slh_replay = replay(SLH)
    output, r6_replay = replay(R6)
    profiles = replay_profiles(output)
    gold = root_certificate(GOLD, 32)
    check(gold is not None, 'Goldilocks certificate failed')
    alternative = alternative_field()
    gold_limit = owner_boundary(32, 64)
    alt_limit = owner_boundary(35, 64)
    check(gold_limit['last_at_row_floor'] == 154, 'Goldilocks boundary changed')
    for profile in profiles:
        bits = profile['domain_log2']
        profile['goldilocks_domain_fits'] = bits <= gold['two_adicity']
        if profile['goldilocks_domain_fits']:
            profile['goldilocks_rows_checked'] = fold_checks(gold, bits)
        profile['alternative_rows_checked'] = fold_checks(alternative, bits)
    section = '\n'.join([BEGIN, '== SR-B batch receipts on a 64-bit FFT backend', '',
        'The R6 replay assigns 435,760 minimum trace rows per owner. At 1,024 owners its 446,218,240 rows pad to `2^29`. A rate of 1/64 then requires a multiplicative evaluation domain of order `2^35`.', '',
        f'The Goldilocks prime admits domains through `2^32`. At the R6 row floor, 154 owners leave {gold_limit["spare_rows"]:,} trace rows before the padding boundary. A 155th owner exceeds it. A complete circuit may reach this boundary earlier.', '',
        f'The release check certified the 64-bit prime `{alternative["prime"]}` and the element `{alternative["root"]}` of exact order `2^35`. For each replayed batch size from 2 to 1,024 owners in powers of two, sampled radix-4 openings agreed with direct polynomial evaluation. This establishes domain availability for a candidate native backend. The 467,688-byte R6 figure remains a serializer model for the earlier field and encoding. An implementation over the candidate prime needs its own transcript analysis, serialized proof and verifier timing.', END])
    report = dict(status='PASS', z3_version=z3.get_version_string(), replays={SLH: slh_replay, R6: r6_replay},
                  goldilocks=gold, alternative=alternative, goldilocks_limit=gold_limit,
                  alternative_limit=alt_limit, profiles=profiles, public_v07_sha256=PUBLIC_SHA,
                  scope='Base-field multiplicative domains at the R6 modeled row floor. Sampled evaluations of a degree-36 polynomial. No full trace allocation, aggregate proof, timing or soundness estimate.')
    report['draft'] = update_archive(section)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
