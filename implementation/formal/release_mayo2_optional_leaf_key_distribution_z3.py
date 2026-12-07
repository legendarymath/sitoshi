"""Weight of a dual Falcon/MAYO spending policy when input ownership varies."""
import hashlib
import json
import os
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
FALCON = 'Falcon-padded-512'
MAYO = 'MAYO-2'
N = 64
SIBLING = 32
HEADING = '== Optional MAYO-2 spending across independently enrolled keys'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    if n < 65536 and n >= 253:
        return b'\xfd' + n.to_bytes(2, 'little')
    raise ValueError('field outside this fixture')


def item(data):
    return compact(len(data)) + data


def stock_costs(algorithm):
    with oqs.Signature(algorithm) as signer:
        pk = signer.generate_keypair()
        msg = b'Sitoshi optional-leaf framing control'
        sig = signer.sign(msg)
        require(signer.verify(msg, sig, pk), algorithm)
    # Count and two CompactSize-framed authorization items, as in T2658.
    return (1 + len(item(pk)) + len(item(sig)),
            1 + len(item(bytes(1))) + len(item(sig)))


def group_cost(size, costs):
    direct, reference = costs
    return direct + (size - 1) * reference


def exclude(name, constraints):
    solver = z3.Solver()
    solver.set(timeout=30000)
    solver.add(*constraints)
    result = solver.check()
    require(result == z3.unsat, f'{name}: {result}')
    return name


def analyze(falcon, mayo):
    # The opening premium is the extra cost of disclosing a key over a reference.
    premium = (mayo[0] - mayo[1]) - (falcon[0] - falcon[1])
    per_repeat = falcon[1] - mayo[1]
    require((premium, per_repeat) == (2031, 429), 'T2658 wire premiums changed')
    crossover = premium // per_repeat + 1
    require(crossover == 5, 'dual path crossover')
    k, large, inputs = z3.Ints('key_count large_group_count inputs_in_large_groups')
    # Groups below crossover have 1..4 inputs. Each large group has at least 5.
    domain = [k >= 1, k <= N, large >= 0, large <= k, inputs >= crossover * large,
              inputs <= N, z3.Implies(large == 0, inputs == 0),
              N - inputs >= k - large, N - inputs <= (crossover - 1) * (k - large)]
    delta = SIBLING * N - per_repeat * inputs + premium * large
    nf, nm = z3.Ints('falcon_uses mayo_uses')
    mixed = group_cost(nf, falcon) + group_cost(nm, mayo)
    claims = [exclude('mixing_algorithms_within_one_group_cannot_improve_its_minimum',
                      [nf >= 1, nm >= 1, mixed <= group_cost(nf + nm, mayo)]),
              exclude('through_12_keys_every_partition_strictly_saves', domain + [k <= 12, delta >= 0]),
              exclude('from_56_keys_every_partition_strictly_costs_more', domain + [k >= 56, delta <= 0])]

    # Independent exact extrema over compositions. Each transition adds one key.
    bounds = {(0, 0): (0, 0)}
    for count in range(1, N + 1):
        for total in range(count, N + 1):
            lows, highs = [], []
            for size in range(1, total - count + 2):
                prior = bounds.get((count - 1, total - size))
                if prior is None:
                    continue
                f = group_cost(size, falcon)
                m = group_cost(size, mayo)
                change = SIBLING * size + min(f, m) - f
                lows.append(prior[0] + change)
                highs.append(prior[1] + change)
            bounds[count, total] = min(lows), max(highs)
    rows = {count: bounds[count, N] for count in range(1, N + 1)}
    require(all(high < 0 for count, (_, high) in rows.items() if count <= 12), 'universal savings')
    require(all(low < 0 < high for count, (low, high) in rows.items() if 13 <= count <= 55), 'mixed region')
    require(all(low > 0 for count, (low, _) in rows.items() if count >= 56), 'universal premium')
    return rows, claims


def signed_partition(sizes):
    # Research witness framing only. Equal-sized script and control placeholders
    # isolate authorization and sibling lengths. No claim of script execution.
    require(sum(sizes) == N, 'payment width')
    totals = dict(fixed=0, dual=0)
    position = 0
    verified = 0
    for size in sizes:
        first = position
        group_bytes = {}
        for algorithm in (FALCON, MAYO):
            with oqs.Signature(algorithm) as signer:
                pk = signer.generate_keypair()
                with oqs.Signature(algorithm) as receiver:
                    disclosed = {}
                    witness_bytes = 0
                    for offset in range(size):
                        index = first + offset
                        msg = hashlib.sha256(b'Sitoshi optional leaf layout v1' + bytes(sizes) + bytes([index])).digest()
                        sig = signer.sign(msg)
                        key_field = pk if offset == 0 else bytes([first])
                        if offset == 0:
                            disclosed[index] = key_field
                        resolved = disclosed[first] if offset == 0 else disclosed[key_field[0]]
                        require(receiver.verify(msg, sig, resolved), 'stock signature verification')
                        verified += 1
                        fields = (sig, key_field, bytes(34), bytes(33))
                        witness_bytes += len(compact(len(fields)) + b''.join(map(item, fields)))
                    group_bytes[algorithm] = witness_bytes
        totals['fixed'] += group_bytes[FALCON]
        totals['dual'] += min(group_bytes.values()) + size * (len(item(bytes(65))) - len(item(bytes(33))))
        position += size
    return {'sizes': sizes, 'dual_minus_fixed_WU': totals['dual'] - totals['fixed'], 'stock_verifications': verified}


def check_public_manifest():
    seen = set()
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, filename = line.split(maxsplit=1)
        name = Path(filename.lstrip('*')).name
        require(re.fullmatch(r'Sitoshi-PQ-BTC-v\d+\.\d+\.pdf', name) and name not in seen, 'manifest filename')
        require(hashlib.sha256((RELEASES / name).read_bytes()).hexdigest() == digest.lower(), name)
        seen.add(name)
    require(seen == {p.name for p in RELEASES.glob('*.pdf')} and 'Sitoshi-PQ-BTC-v1.3.pdf' in seen, 'manifest coverage')
    return len(seen)


def archive(section):
    original = DRAFT.read_bytes()
    fragment = section.encode()
    if HEADING.encode() in original:
        require(original.count(HEADING.encode()) == 1 and fragment in original, 'archived section differs')
        return 'existing section matched'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as scratch:
        # Keep the preview alongside the source so relative Typst imports resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.mayo-distribution-', suffix='.typ', delete=False) as f:
            preview = Path(f.name)
        try:
            preview.write_bytes(original.rstrip(b'\r\n') + b'\n\n' + fragment + b'\n')
            shutil.copymode(DRAFT, preview)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(preview), str(Path(scratch) / 'preview.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == original, 'draft changed during preview')
            os.replace(preview, DRAFT)
        finally:
            preview.unlink(missing_ok=True)
    return 'preview compiled and section archived'


def main():
    f, m = stock_costs(FALCON), stock_costs(MAYO)
    require((N * f[0], group_cost(N, f), N * m[0], group_cost(N, m)) == (100480, 43906, 203008, 18481), 'T2658 receipt')
    fixed_delta = group_cost(N, m) - group_cost(N, f)
    require((fixed_delta, fixed_delta + SIBLING * N, SIBLING * N) == (33496 - 58921, 35544 - 58921, 60969 - 58921), 'T2662 Core weight differences')
    first_dual_win = next(size for size in range(1, N + 1) if group_cost(size, m) + SIBLING * size < group_cost(size, f))
    require(first_dual_win == 6, 'T2662 first win')
    rows, claims = analyze(f, m)
    balanced = signed_partition([5] * 12 + [4])
    concentrated = signed_partition([52] + [1] * 12)
    hi = balanced['dual_minus_fixed_WU']
    lo = concentrated['dual_minus_fixed_WU']
    require((lo, hi) == rows[13] and lo < 0 < hi, 'signed extrema at 13 keys')
    pdfs = check_public_manifest()
    section = f'''{HEADING}

Turn 2662 measured complete transaction weights with Bitcoin Core. At 64 inputs controlled by one key, fixed Falcon used 58,921 WU and the dual-leaf MAYO-2 path used 35,544 WU. The following extension counts differences in witness weight for a fixed transaction body. Each deposit in a group offers both algorithms, each input carries its own signature, and a repeated key uses a one-byte reference to its first disclosure. Both leaves have equal script length. Opening either leaf adds one 32-byte sibling per input relative to a single Falcon leaf.

For a group of $s$ inputs, choosing MAYO-2 in place of Falcon on the same dual tree changes the authorization by $2031 - 429 s$ bytes. A wallet minimizing weight chooses MAYO-2 from five inputs per group. Using both algorithms within one group requires two disclosures. The solver checked that such a split always costs more than choosing MAYO-2 throughout that group.

Across 64 inputs, the optional policy beats fixed Falcon for every ownership distribution with 1–12 keys. With 13–55 keys, distributions yielding either outcome exist at every key count. With 56–64 keys, every distribution costs more. At 13 keys, twelve five-input groups and one four-input group cost {hi:,} additional WU. One 52-input group and twelve singletons save {-lo:,} WU. Stock liboqs verified both algorithm choices for every input in these two examples. The multi-key result covers witness framing. Deployment, payment authorization rules, block verification time and the R6.5 veto require separate evidence.'''
    receipt = {'status': 'passed', 'direct_and_reference_bytes': {FALCON: f, MAYO: m}, 'T2658_and_T2662_controls_matched': True, 'z3_unsat': claims, 'extrema_by_key_count_dual_minus_fixed_WU': rows, 'signed_examples': [balanced, concentrated], 'public_pdfs_hash_checked': pdfs, 'draft': archive(section)}
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
