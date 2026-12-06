import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
N = 256
LIMIT = 50000
SUITE = 'QRUOV-1q31L3-aes'
BEGIN = '// BEGIN release-one-missing-key-prepaid-parity'
END = '// END release-one-missing-key-prepaid-parity'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def census():
    names = sorted(oqs.get_enabled_sig_mechanisms())
    sizes = {}
    for name in names:
        with oqs.Signature(name) as alg:
            sizes[name] = (int(alg.details['length_public_key']), int(alg.details['length_signature']))
    require(all(a > 0 and b > 0 for a, b in sizes.values()), 'invalid liboqs widths')
    require(sizes[SUITE] == (23641, 157), 'native QRUOV profile differs from T2266')
    require(sizes['Falcon-padded-512'] == (897, 666) and sizes['ML-DSA-44'] == (1312, 2420), 'baseline profile mismatch')
    # Replacing a dominated position weakly decreases both frame length and every repair cost.
    # Keep the smallest signature at each successive public-key size that improves the frontier.
    frontier = []
    for key, sig in sorted(set(sizes.values())):
        if not frontier or sig < frontier[-1][1]:
            frontier.append((key, sig))
    require(all(any(k <= key and s <= sig for k, s in frontier) for key, sig in sizes.values()), 'incomplete frontier')
    return sizes, frontier


def feasible(frontier, limit, min_prefix, max_prefix):
    solver = z3.Solver()
    prefix = z3.Int('prepaid_prefix_bytes')
    counts = [z3.Int(f'count_{i}') for i in range(len(frontier))]
    solver.add(prefix >= min_prefix, prefix <= max_prefix, z3.Sum(counts) == N)
    frame = 4 + z3.Sum([n * sig for n, (_, sig) in zip(counts, frontier)])
    for n, (key, _) in zip(counts, frontier):
        # Short keys are zero-extended when forming parity. A fully recovered key needs no request.
        repair = z3.If(key > prefix, 64 + key - prefix, 0)
        solver.add(n >= 0, z3.Implies(n > 0, frame + repair <= limit))
    result = solver.check()
    require(result != z3.unknown, solver.reason_unknown())
    return str(result)


def boundaries(frontier):
    checks = {}
    for label, limit, lo, hi, expected in [
        ('T2273_no_parity_51350', 51350, 0, 0, 'unsat'),
        ('T2273_no_parity_51351', 51351, 0, 0, 'sat'),
        ('inclusive_shorter_prefix', 50000, 0, 13900, 'unsat'),
        ('inclusive_endpoint', 50000, 13901, 13901, 'sat'),
        ('strict_shorter_prefix', 49999, 0, 13901, 'unsat'),
        ('strict_endpoint', 49999, 13902, 13902, 'sat'),
    ]:
        checks[label] = feasible(frontier, limit, lo, hi)
        require(checks[label] == expected, f'{label}: {checks[label]}')
    return checks


def cohort_id(commitments, prefix):
    domain = b'Sitoshi/QRUOV-1q31L3-aes/ordered-key-parity/v1\x00'
    return digest(domain + struct.pack('<II', N, prefix) + b''.join(commitments))


def xor_prefix(keys, prefix):
    value = 0
    for key in keys:
        value ^= int.from_bytes(key[:prefix], 'little')
    return value.to_bytes(prefix, 'little')


def serve(request, cohort, keys, prefix):
    require(len(request) == 64 and request[:32] == cohort, 'request cohort mismatch')
    mask = int.from_bytes(request[32:], 'little')
    require(mask.bit_count() == 1, 'expected a single missing position')
    return keys[mask.bit_length() - 1][prefix:]


def recover(record, cohort, available, commitments, reply, prefix):
    require(len(record) == 32 + prefix and record[:32] == cohort, 'invalid parity record')
    require(len(reply) == 23641 - prefix, 'invalid suffix length')
    missing = [i for i, key in enumerate(available) if key is None]
    require(len(missing) == 1, 'expected one absent public key')
    known = xor_prefix((key for key in available if key is not None), prefix)
    recovered = bytes(a ^ b for a, b in zip(record[32:], known)) + reply
    index = missing[0]
    require(digest(recovered) == commitments[index], 'funding commitment mismatch')
    return index, recovered


def native_replay():
    keys, messages, signatures = [], [], []
    for i in range(N):
        msg = digest(b'Sitoshi/parity/payment-fixture/v1' + struct.pack('<I', i))
        with oqs.Signature(SUITE) as signer:
            key = signer.generate_keypair()
            sig = signer.sign(msg)
        require((len(key), len(sig)) == (23641, 157), 'fixture is not fixed width')
        keys.append(key)
        messages.append(msg)
        signatures.append(sig)
    commitments = [digest(key) for key in keys]
    require(len(set(commitments)) == N, 'duplicate funding key')
    frame = struct.pack('<I', N) + b''.join(signatures)
    count, = struct.unpack_from('<I', frame)
    require(count == N and len(frame) == 4 + count * 157, 'signature frame length')
    panels = {}
    with oqs.Signature(SUITE) as verifier:
        for prefix, expected in [(13900, 50001), (13901, 50000), (13902, 49999)]:
            cohort = cohort_id(commitments, prefix)
            record = cohort + xor_prefix(keys, prefix)
            positions = range(N) if prefix == 13901 else (0, N - 1)
            verified = 0
            for missing in positions:
                available = list(keys)
                available[missing] = None
                request = cohort + (1 << missing).to_bytes(32, 'little')
                reply = serve(request, cohort, keys, prefix)
                index, key = recover(record, cohort, available, commitments, reply, prefix)
                require(index == missing, 'reconstruction index')
                offset = 4 + index * 157
                require(verifier.verify(messages[index], frame[offset:offset + 157], key), 'native signature check')
                online = len(frame) + len(request) + len(reply)
                require(online == expected, 'serialized online cost')
                verified += 1
            panels[str(prefix)] = {'prior_parity_record_B': len(record), 'online_B': online, 'combined_B_excluding_prior_keys': len(record) + online, 'frame_B': len(frame), 'request_B': len(request), 'reply_B': len(reply), 'recovered_positions_verified': verified}
    return panels


def archive(text):
    before = DRAFT.read_bytes()
    document = before.decode('utf-8')
    require(document.count(BEGIN) == document.count(END) <= 1, 'ambiguous archive markers')
    block = BEGIN + '\n' + text.strip() + '\n' + END
    if BEGIN in document:
        start = document.index(BEGIN)
        stop = document.index(END, start) + len(END)
        candidate = document[:start] + block + document[stop:]
    else:
        candidate = document.rstrip() + '\n\n' + block + '\n'
    if candidate == document:
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as directory:
        path = Path(directory) / 'candidate.typ'
        # Compile a sibling of the real draft so its relative includes keep their original base.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as tmp:
            sibling = Path(tmp.name)
        try:
            sibling.write_bytes(candidate.encode('utf-8'))
            os.chmod(sibling, DRAFT.stat().st_mode & 0o777)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(sibling), str(path.with_suffix('.pdf'))], check=True)
            require(DRAFT.read_bytes() == before, 'draft changed during preview')
            os.replace(sibling, DRAFT)
        finally:
            sibling.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    actual = hashlib.sha256(PUBLIC.read_bytes()).hexdigest()
    require(actual == PUBLIC_HASH, 'public v1.3 SHA-256 mismatch')
    sizes, frontier = census()
    checks = boundaries(frontier)
    panels = native_replay()
    panel = panels['13901']
    prior_keys = (N - 1) * sizes[SUITE][0]
    note = f'''== Recovering one missing public key from prepaid parity

Turn 2273 measured a minimum of 51,351 online bytes for any one missing position in a 256-payment fixed-width frame. A fresh Z3 replay reproduced that boundary. A receiver can lower the online transfer to {panel['online_B']:,} bytes when it already knows the ordered funding commitments, retains the other 255 public keys, and has received a {panel['prior_parity_record_B']:,}-byte parity record. The native QRUOV replay reconstructed the key at each of the {panel['recovered_positions_verified']} positions, checked its SHA-256 funding commitment and verified the corresponding signature with liboqs.

The sender XORs the first 13,901 bytes of the 256 public keys and binds the record to the ordered funding cohort with a 32-byte identifier. During recovery the receiver uses a 64-byte request and receives the remaining {panel['reply_B']:,} key bytes alongside a {panel['frame_B']:,}-byte signature frame. Advance and online transfers together cost {panel['combined_B_excluding_prior_keys']:,} bytes, in addition to {prior_keys:,} bytes of surviving cached public keys and the previously authenticated funding context. The accounting covers the application payload. Funding transactions and network transport framing are outside the measurement.

Across {len(sizes)} enabled profiles at their catalogued signature widths, Z3 excluded every shorter common XOR prefix for the inclusive 50,000-byte limit, even allowing mixed funding and a free request when parity recovers the complete key. A strict limit below 50,000 bytes took a 13,902-byte prefix. These bounds apply to a single shared prefix-parity record and one missing key in a predetermined cohort. The receipt measures relay bytes and successful native verification. It grants no QRUOV consensus algorithm ID.

The separate native pricing veto remains open. Turn 2274 passed 40 of 40 Q4 checks with Python-to-liboqs timings. Turn 2270 measured 36,866 ns for native Falcon verification and 2,317 ns of wrapper overhead on its host. Q4's sampled timing ratios do not discharge that finding.'''
    receipt = {'status': 'PASS', 'z3': z3.get_version_string(), 'enabled_profiles': len(sizes), 'pareto_pk_sig_B': frontier, 'proofs': checks, 'native': panels, 'prior_surviving_key_payload_B': prior_keys, 'public_v1.3_sha256': actual}
    receipt['draft'] = archive(note) if args.archive else 'read-only replay'
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
