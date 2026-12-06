"""Exact worst-position key-recovery costs for the T2265 fixed-slot relay model."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
N = 256
BUDGET = 50_000
HEADER = 4
REQUEST = 64
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
TITLE = '= Relay bytes when any funded key may be missing'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def overhead(missing):
    return HEADER + (REQUEST if missing else 0)


def census():
    rows = {}
    for name in sorted(oqs.get_enabled_sig_mechanisms()):
        with oqs.Signature(name) as signer:
            d = signer.details
            pk, sig = int(d['length_public_key']), int(d['length_signature'])
        require(min(pk, sig) > 0, f'invalid lengths for {name}')
        rows[name] = (pk, sig)
    require(rows.get('ML-DSA-44') == (1312, 2420), 'ML-DSA metadata drift')
    require(rows.get('Falcon-padded-512') == (897, 666), 'Falcon metadata drift')
    return rows


def replay_t2265(rows):
    ov_pk, ov_sig = rows['OV-Ip-pkc']
    sq_pk, sq_sig = rows['SQIsign-p324-3']
    def wire(sq_count, missing_ov, missing_sq):
        return overhead(missing_ov + missing_sq) + (N - sq_count) * ov_sig + sq_count * sq_sig + missing_ov * ov_pk + missing_sq * sq_pk
    at, after = wire(103, 0, 103), wire(104, 0, 104)
    require((at, after) == (49872, 50020), 'T2265 bitmap boundary drift')
    return {'103_missing_sq_B': at, '104_missing_sq_B': after, 'one_missing_ov_in_103_sq_mix_B': wire(103, 1, 0)}


def best(rows, missing):
    # For any allocation, the largest k keys sum to at least k/N of all key bytes.
    # Adding signatures gives at least the weighted mean of the all-one-suite bills.
    # Funding every position with a minimizing suite attains that lower bound.
    return min((overhead(missing) + N * sig + missing * pk, name) for name, (pk, sig) in rows.items())


def pareto_sizes(rows):
    sizes = sorted(set(rows.values()))
    kept = []
    for pk, sig in sizes:
        if not kept or sig < kept[-1][1]:
            kept.append((pk, sig))
    # Replacing a dominated position reduces or preserves the signature sum and
    # every subset's key sum, including the most expensive subset of k positions.
    require(all(any(a <= pk and b <= sig for a, b in kept) for pk, sig in sizes), 'incomplete frontier')
    return kept


def prove_endpoint(sizes, missing, expected):
    counts = [z3.Int(f'n_{i}') for i in range(len(sizes))]
    solver = z3.Solver()
    solver.set(timeout=60000)
    solver.add(*(c >= 0 for c in counts), z3.Sum(counts) == N)
    bill = overhead(missing) + z3.Sum([c * sig for c, (_, sig) in zip(counts, sizes)])
    # Count the bytes in the k largest keys by successive key-length thresholds.
    previous = 0
    for i, (pk, _) in enumerate(sizes):
        at_least = z3.Sum(counts[i:])
        bill += (pk - previous) * z3.If(at_least <= missing, at_least, missing)
        previous = pk
    solver.push()
    solver.add(bill < expected)
    lower = solver.check()
    solver.pop()
    require(lower == z3.unsat, f'lower-bound query at k={missing}: {lower}')
    solver.add(bill == expected)
    endpoint = solver.check()
    require(endpoint == z3.sat, f'attainment query at k={missing}: {endpoint}')
    return {'below_minimum': str(lower), 'minimum_attained': str(endpoint), 'minimum_B': expected}


def native_one_miss(name, sizes, expected):
    pk_len, sig_len = sizes
    keys, signatures, messages = [], [], []
    for i in range(N):
        message = hashlib.sha256(b'Sitoshi relay arbitrary miss v1' + i.to_bytes(2, 'big')).digest()
        with oqs.Signature(name) as signer:
            key = signer.generate_keypair()
            signature = signer.sign(message)
        require((len(key), len(signature)) == (pk_len, sig_len), f'{name}: native fixture does not realize its reserved widths')
        keys.append(key)
        signatures.append(signature)
        messages.append(message)
    require(len(set(keys)) == N, 'repeated public key')
    hashes = [hashlib.sha256(key).digest() for key in keys]
    order = hashlib.sha256(b''.join(hashes)).digest()
    frame = N.to_bytes(4, 'little') + b''.join(signatures)
    bitmap = bytearray(32)
    missing_index = N - 1
    bitmap[missing_index // 8] = 1 << (missing_index % 8)
    request = order + bytes(bitmap)
    cache = dict(zip(hashes[:-1], keys[:-1]))
    require(request[:32] == order and int.from_bytes(request[32:], 'little').bit_count() == 1, 'request framing')
    wanted = int.from_bytes(request[32:], 'little').bit_length() - 1
    require(wanted == missing_index and hashes[wanted] not in cache, 'missing position')
    reply = keys[wanted]
    require(hashlib.sha256(reply).digest() == hashes[wanted], 'reply commitment')
    cache[hashes[wanted]] = reply
    require(int.from_bytes(frame[:4], 'little') == N and len(frame) == HEADER + N * sig_len, 'signature framing')
    with oqs.Signature(name) as verifier:
        for i, message in enumerate(messages):
            start = HEADER + i * sig_len
            require(verifier.verify(message, frame[start:start + sig_len], cache[hashes[i]]), f'verification failed at {i}')
    total = len(frame) + len(request) + len(reply)
    require(len(request) == REQUEST and total == expected, 'one-miss native bill differs from theorem')
    return {'suite': name, 'verified': N, 'frame_B': len(frame), 'request_B': len(request), 'reply_B': len(reply), 'total_B': total}


def archive(section):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    source = original.decode('utf-8').replace('\r\n', '\n')
    if TITLE in source:
        require(section in source, 'archived result differs from this replay')
        return 'already present'
    newline = b'\r\n' if b'\r\n' in original else b'\n'
    addition = ('\n\n' + section + '\n').encode().replace(b'\n', newline)
    with tempfile.TemporaryDirectory(dir=draft.parent) as work:
        # Keep the source beside the real draft so relative includes resolve equally.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as temp:
            candidate = Path(temp.name)
        try:
            candidate.write_bytes(original + addition)
            candidate.chmod(draft.stat().st_mode)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(work) / 'preview.pdf')], cwd=ROOT, check=True)
            require(draft.read_bytes() == original, 'draft changed during preview')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
    require(hashlib.sha256(pdf.read_bytes()).hexdigest() == PUBLIC_HASH, 'v1.3 PDF digest mismatch')
    rows = census()
    previous = replay_t2265(rows)
    minima = [best(rows, k) for k in range(N + 1)]
    require(all(a[0] <= b[0] for a, b in zip(minima, minima[1:])), 'nonmonotone recovery bill')
    feasible = [k for k, (bill, _) in enumerate(minima) if bill <= BUDGET]
    require(feasible, 'no cached-key baseline fits')
    cutoff = max(feasible)
    sizes = pareto_sizes(rows)
    endpoints = sorted({0, 1, cutoff, min(cutoff + 1, N), N})
    proofs = {k: prove_endpoint(sizes, k, minima[k][0]) for k in endpoints}
    minimum, winner = minima[1]
    native = native_one_miss(winner, rows[winner], minimum)
    section = '\n\n'.join([TITLE,
        f'For 256 independently funded payments, the smallest transfer covering any one missing public key was {minimum:,} bytes across {len(rows)} enabled liboqs profiles using fixed signature slots. The uniform `{winner}` allocation attained the bound. The receiver verified 256 fresh signatures after fetching the missing key. Its signature frame used {native["frame_B"]:,} bytes, its bitmap request used 64 bytes, and its reply used {native["reply_B"]:,} bytes.',
        f'Within 50,000 bytes the largest guaranteed number of arbitrary missing positions was {cutoff}. For a fixed allocation, the receiver must budget for the largest keys that could be absent. Their mean size is at least the mean across all positions. The resulting bill is at least the average of the corresponding single-suite batch bills, weighted by the number of positions funded with each suite. Using the cheapest single suite attains the minimum. Z3 checked the integer allocation endpoints.',
        f'Turn 2265 measured a different cache condition. Its 103-SQIsign allocation used 49,872 bytes when all 103 missing keys belonged to SQIsign. In that same allocation a single missing OV key costs {previous["one_missing_ov_in_103_sq_mix_B"]:,} bytes including the 64-byte request. Both models assume authenticated funding order, raw public-key replies and a four-byte signature-frame header. The census reserves each suite’s advertised maximum signature width. Prior key delivery, transport envelopes, on-chain disclosure and CPU admission are outside this byte count.'
    ])
    result = {'T2265_replay': previous, 'enabled_profiles': len(rows), 'pareto_size_pairs': sizes, 'maximum_guaranteed_missing': cutoff, 'one_miss_native': native, 'z3_endpoints': proofs, 'z3_version': z3.get_version_string(), 'public_v1.3_sha256': PUBLIC_HASH}
    result['archive'] = archive(section) if args.archive else 'verification only'
    print(json.dumps(dict(status='PASS', **result), sort_keys=True))


if __name__ == '__main__':
    main()
