"""Reproduce T2301 field totals and bound the number of independent disclosures.

The model covers 256 valid checks of the named, fixed-width profiles. Each check
carries its signature. A reference can use a key previously disclosed in the
same transaction. Each disclosure pays the public key's full witness length.
Giving headers, reference indices, coinbase and CPU debits zero cost gives an
optimistic necessary condition for the actual block. No relay cache is assumed.
"""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import numpy as np
import oqs
from scipy.optimize import Bounds, LinearConstraint, milp
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
PDF = RELEASES / 'Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
E4_SOURCE = ROOT / 'specs/drafts/sit_bip_0002_r6_5_e4_frozen_charge_rtq3d_closure.py'
E4 = ('OV-Ip', 'OV-Is', 'MAYO-2', 'MAYO-1', 'OV-Ip-pkc', 'OV-Ip-pkc-skc', 'OV-Is-pkc', 'OV-Is-pkc-skc', 'QRUOV-1q127L3-aes', 'MAYO-3')
CONTROLS = ('Falcon-padded-512', 'ML-DSA-44')
Q31 = 'QRUOV-1q31L3-aes'
Q127 = 'QRUOV-1q127L3-aes'
N = 256
SIG_LIMIT = 50000
WEIGHT_LIMIT = 4000000


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_public_pdf():
    entries = [line.split() for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines()]
    hashes = [entry[0].lower() for entry in entries if len(entry) == 2 and Path(entry[1].lstrip('*')).name == PDF.name]
    require(hashes == [PUBLIC_SHA] and sha(PDF) == PUBLIC_SHA, 'Public v1.3 or its manifest entry differs from the release receipt')


def measure(names):
    sizes = {}
    available = set(oqs.get_enabled_sig_mechanisms())
    for name in names:
        require(name in available, f'Missing exact liboqs profile {name}')
        with oqs.Signature(name) as signer, oqs.Signature(name) as verifier:
            key = signer.generate_keypair()
            key_size = signer.details['length_public_key']
            sig_size = signer.details['length_signature']
            require(len(key) == key_size, f'{name} public key length')
            for index in range(2):
                digest = hashlib.sha256(f'Sitoshi E4 disclosure receipt/{name}/{index}'.encode()).digest()
                sig = signer.sign(digest)
                require(len(sig) == sig_size and verifier.verify(digest, sig, key), f'{name} signature fixture {index}')
            sizes[name] = (key_size, sig_size)
    return sizes


def replay_mixed_receipts(sizes):
    totals = {}
    for name, expected in [(Q31, (48966, 3835805, 3971555)), (Q127, (55373, 3927440, 4069597))]:
        sig = 149 * sizes[name][1] + 107 * sizes['MAYO-2'][1]
        keys = 149 * sizes[name][0] + 107 * sizes['MAYO-2'][0]
        weight = keys + sig + N * 339  # T2304's measured per-payment layout overhead
        require((sig, keys, weight) == expected, f'T2301/T2299 arithmetic differs for {name}')
        totals[name] = {'signature_B': sig, 'disclosed_key_B': keys, 'T2299_layout_payment_WU': weight}
    return totals


def solve(names, sizes, all_disclosed):
    # Variables are the disclosure counts followed by the reference counts.
    k = len(names)
    keys = [sizes[name][0] for name in names]
    sigs = [sizes[name][1] for name in names]
    sig_row = sigs + sigs
    fields = [pk + sig for pk, sig in zip(keys, sigs)] + sigs
    refs = [0] * k + [1] * k
    objective = fields if all_disclosed else refs
    rows = [[1] * (2 * k), sig_row]
    low = [N, 0]
    high = [N, SIG_LIMIT]
    rows.append(refs if all_disclosed else fields)
    low.append(0)
    high.append(0 if all_disclosed else WEIGHT_LIMIT)
    for i in range(k):
        row = [0] * (2 * k)
        row[i], row[k + i] = 1 - N, 1
        rows.append(row)
        low.append(-np.inf)
        high.append(0)
    result = milp(np.array(objective, dtype=float), integrality=np.ones(2 * k), bounds=Bounds(0, N), constraints=LinearConstraint(np.array(rows), low, high), options={'mip_rel_gap': 0.0})
    require(result.success, f'MILP failed: {result.message}')
    counts = [int(round(x)) for x in result.x]
    d, r = counts[:k], counts[k:]
    signature_bytes = sum((a + b) * s for a, b, s in zip(d, r, sigs))
    field_bytes = signature_bytes + sum(a * p for a, p in zip(d, keys))
    require(sum(counts) == N and min(counts) >= 0 and signature_bytes <= SIG_LIMIT, 'Invalid integer witness')
    require(all(b <= (N - 1) * a for a, b in zip(d, r)), 'Reference without a disclosure')
    require(sum(r) == 0 if all_disclosed else field_bytes <= WEIGHT_LIMIT, 'Witness outside requested budget')
    best = field_bytes if all_disclosed else sum(r)

    # A second formulation uses total checks and full key occurrences. The SAT
    # control pins every count. The strict better-than query leaves all counts free.
    solver = z3.Solver()
    solver.set(timeout=90000)
    checks = [z3.Int(f'checks_{i}') for i in range(k)]
    full = [z3.Int(f'full_{i}') for i in range(k)]
    for n, f in zip(checks, full):
        solver.add(f >= 0, n >= f, n <= N * f)
    sig_total = z3.Sum([n * s for n, s in zip(checks, sigs)])
    field_total = sig_total + z3.Sum([f * p for f, p in zip(full, keys)])
    missing = N - z3.Sum(full)
    solver.add(z3.Sum(checks) == N, sig_total <= SIG_LIMIT)
    solver.add(missing == 0 if all_disclosed else field_total <= WEIGHT_LIMIT)
    cost = field_total if all_disclosed else missing
    solver.push()
    for i in range(k):
        solver.add(checks[i] == d[i] + r[i], full[i] == d[i])
    solver.add(cost == best)
    require(solver.check() == z3.sat, 'Z3 rejected exact MILP witness')
    solver.pop()
    solver.add(cost < best)
    outcome = solver.check()
    require(outcome == z3.unsat, f'Strict improvement query returned {outcome}')
    return {'disclosures': sum(d), 'references': sum(r), 'signature_B': signature_bytes, 'key_plus_signature_B': field_bytes, 'mix': {name: {'full': d[i], 'ref': r[i]} for i, name in enumerate(names) if d[i] + r[i]}, 'exact_witness': 'sat', 'strict_improvement': 'unsat'}


def update_archive(panels):
    start = '// BEGIN release-e4-disclosure-frontier'
    end = '// END release-e4-disclosure-frontier'
    lines = [start, '== Independent key disclosure under the E4 profile list', '', 'Turn 2307 passed 25 of 25 checks on the ten frozen E4 reference prices. The separate Red-Team receipt at Turn 2306 tested its E2 inputs. Independent confirmation of the frozen E4 table remains open. The priced QRUOV profile is q127-AES. The q31-AES relay fixture at Turn 2303 used 49,722 bytes.', '']
    for label, panel in panels.items():
        full = panel['all_disclosed']
        joint = panel['both_budgets']
        lines.append(f"{label}. With 256 signatures and a 50,000-byte signature budget, disclosing all 256 keys requires at least {full['key_plus_signature_B']:,} witness bytes for keys and signatures. With a further limit of 4,000,000 WU, at most {joint['disclosures']} checks can carry a full key and at least {joint['references']} need a transaction-scoped key reference in this model.")
        lines.append('')
    lines.extend(['Each signature uses the fixed width of its named profile. Every referenced profile needs a full disclosure in the same transaction. For an arithmetic witness, all its checks may occupy one transaction with each disclosure ordered before its references. A qualifying block must also pay for transaction framing, scripts, reference indices, the coinbase and applicable verification charges. The 50,000-byte limit here counts signatures alone. The receipt establishes necessary bounds for these profile lists. It does not certify a mined block, an aggregate proof or a new algorithm activation.', end])
    section = '\n'.join(lines)
    old = DRAFT.read_bytes()
    source = old.decode('utf-8')
    require(source.count(start) == source.count(end) <= 1, 'Ambiguous archive markers')
    if start in source:
        left, right = source.split(start)
        require(end in right, 'Out-of-order archive markers')
        new = left + section + right.split(end, 1)[1]
    else:
        new = source + '\n\n' + section + '\n'
    with tempfile.TemporaryDirectory() as tmpdir, tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as temp:
        candidate = Path(temp.name)
        try:
            temp.write(new.encode('utf-8'))
            temp.close()
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmpdir) / 'draft.pdf')], cwd=ROOT, check=True)
            check_public_pdf()
            require(DRAFT.read_bytes() == old, 'Archival source changed during compilation')
            if new != source:
                shutil.copymode(DRAFT, candidate)
                os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated' if new != source else 'already current'


def main():
    check_public_pdf()
    sizes = measure(E4 + CONTROLS + (Q31,))
    baseline = replay_mixed_receipts(sizes)
    panels = {}
    for label, names in [('Ten E4 profiles', E4), ('E4 plus Falcon-padded-512 and ML-DSA-44', E4 + CONTROLS)]:
        panels[label] = {'all_disclosed': solve(names, sizes, True), 'both_budgets': solve(names, sizes, False)}
    report = {'E4_source_sha256': sha(E4_SOURCE), 'public_v13_sha256': PUBLIC_SHA, 'z3': z3.get_version_string(), 'liboqs': oqs.oqs_version(), 'profiles_pk_sig_B': sizes, 'reproduced_arithmetic': baseline, 'panels': panels}
    report['draft'] = update_archive(panels)
    report['status'] = 'PASS'
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
