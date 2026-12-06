"""Reconcile T2278's prepaid relay with first-spend disclosure and Q5 pricing.

Run from any directory. Pass --archive to compile and install the checked draft.
The model gives necessary resource bounds. Its SAT witnesses omit transaction
outputs, witness framing, scripts, block overhead and most verification charges.
"""
import argparse
from functools import reduce
import hashlib
import json
from operator import xor
from pathlib import Path
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_SHA = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
N = 256
BLOCK = 4_000_000
ONLINE = 50_000
INPUT_WU = 4 * (36 + 1 + 4)  # outpoint, empty scriptSig length, sequence
SQ = 'SQIsign-p324-3'
Q5_SQ_WU = 151_943  # historical T2277 measurement, never measured by consensus
MARKER = '// release-prepaid-parity-first-spend-v1'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def census():
    profiles = {}
    for name in sorted(oqs.get_enabled_sig_mechanisms()):
        with oqs.Signature(name) as sig:
            profiles[name] = (int(sig.details['length_public_key']),
                              int(sig.details['length_signature']))
    require(profiles.get(SQ) == (83, 200), 'SQIsign receipt dimensions changed')
    return profiles


def boundary(profiles, disclosure, native_cap):
    # A dominated slot can always be replaced by its dominator. All three
    # coordinates are costs. Keeping the SQ indicator is essential after Q5.
    points = {(pk, sig, int(native_cap and name == SQ))
              for name, (pk, sig) in profiles.items()}
    rows = sorted(p for p in points if not any(
        q != p and all(a <= b for a, b in zip(q, p)) for q in points))
    counts = [z3.Int(f'count_{i}') for i in range(len(rows))]
    prefix = z3.Int('prepaid_prefix')
    solver = z3.Solver()
    solver.set(timeout=60000)
    solver.add(prefix >= 0, z3.Sum(counts) == N, *[n >= 0 for n in counts])
    signatures = 4 + z3.Sum([n * sig for n, (_, sig, _) in zip(counts, rows)])
    # Fixed 64-byte request. For every occupied suite the missing reply is
    # max(pk-prefix, 0). The receiver knows the funding order and suite widths.
    solver.add(signatures + 64 <= ONLINE)
    for n, (pk, _, _) in zip(counts, rows):
        solver.add(z3.Implies(n > 0, signatures + 64 + pk - prefix <= ONLINE))
    if disclosure:
        raw = z3.Sum([n * (INPUT_WU + pk + sig) for n, (pk, sig, _) in zip(counts, rows)])
        solver.add(raw <= BLOCK)
    if native_cap:
        # Separate necessary condition. This avoids counting bytes twice and
        # leaves the verification cost of all other mechanisms unconstrained.
        solver.add(z3.Sum([n * flag * Q5_SQ_WU for n, (_, _, flag) in zip(counts, rows)]) <= BLOCK)

    def solve(size):
        result = solver.check(prefix == size)
        require(result != z3.unknown, f'Z3 returned unknown: {solver.reason_unknown()}')
        return result

    low, high = 0, max(pk for pk, _, _ in rows)
    require(solve(high) == z3.sat, 'No allocation fits even with full prepaid keys')
    while low < high:
        mid = (low + high) // 2
        if solve(mid) == z3.sat:
            high = mid
        else:
            low = mid + 1
    require(low > 0 and solve(low - 1) == z3.unsat, 'Shorter prefix was not excluded')
    require(solve(low) == z3.sat, 'Endpoint lacks a witness')
    model = solver.model()
    mix = []
    for n, (pk, sig, flag) in zip(counts, rows):
        count = model.eval(n).as_long()
        if count:
            mix.append({'count': count, 'pk_B': pk, 'sig_B': sig, 'Q5_SQ_metered': bool(flag)})
    return {'parity_B': low, 'one_less': 'unsat', 'endpoint': 'sat', 'mix': mix}


def replay(profiles, prefix):
    qr_names = sorted(name for name, dims in profiles.items() if dims == (23641, 157))
    require(qr_names, 'T2278 fixed-width profile missing')
    names = [qr_names[0]] * 165 + [SQ] * 91
    keys, signatures, messages = [], [], []
    for i, name in enumerate(names):
        msg = hashlib.sha256(b'Sitoshi first-spend parity fixture' + i.to_bytes(4, 'big')).digest()
        with oqs.Signature(name) as signer:
            pk = signer.generate_keypair()
            sig = signer.sign(msg)
        require((len(pk), len(sig)) == profiles[name], f'Non-fixed native width for {name}')
        keys.append(pk)
        signatures.append(sig)
        messages.append(msg)
    commitments = [hashlib.sha256(key).digest() for key in keys]
    cohort = hashlib.sha256(b''.join(commitments)).digest()
    words = [int.from_bytes(key[:prefix], 'little') for key in keys]
    record = cohort + reduce(xor, words).to_bytes(prefix, 'little')
    frame = len(keys).to_bytes(4, 'little') + b''.join(signatures)
    online = []
    for i, name in enumerate(names):
        pk_len, _ = profiles[name]
        # The receiver has the record, the other 255 keys and the online reply.
        surviving = reduce(xor, words[:i] + words[i + 1:], 0)
        recovered = (int.from_bytes(record[32:], 'little') ^ surviving).to_bytes(prefix, 'little')
        request = cohort + commitments[i]
        reply = keys[i][prefix:]
        pk = recovered[:min(pk_len, prefix)] + reply
        require(hashlib.sha256(pk).digest() == commitments[i], f'Wrong recovered key at {i}')
        with oqs.Signature(name) as verifier:
            require(verifier.verify(messages[i], signatures[i], pk), f'Native verification failed at {i}')
        online.append(len(frame) + len(request) + len(reply))
    stripped_and_fields = INPUT_WU * N + sum(map(len, keys)) + sum(map(len, signatures))
    require(max(online) == ONLINE and len(frame) == 44109, 'Wire endpoint mismatch')
    require(stripped_and_fields == 3994407, 'First-spend disclosure floor mismatch')
    return {'suite_counts': {qr_names[0]: 165, SQ: 91}, 'verified_positions': len(online),
            'signature_frame_B': len(frame), 'maximum_online_B': max(online),
            'prepaid_record_B': len(record), 'input_and_field_floor_WU': stripped_and_fields,
            'cached_key_B_at_largest_reply': sum(map(len, keys)) - len(keys[0])}


def archive(notes):
    original = DRAFT.read_bytes()
    section = (MARKER + '\n' + notes.strip() + '\n// end-release-prepaid-parity-first-spend-v1\n').encode()
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and section in original,
                'Existing archival entry differs from the verified result')
        return 'already current'
    with tempfile.TemporaryDirectory() as build, tempfile.NamedTemporaryFile(
            dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
        candidate = Path(stream.name)
        try:
            stream.write(original + b'\n\n' + section)
            stream.close()
            candidate.chmod(DRAFT.stat().st_mode & 0o777)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate),
                            str(Path(build) / 'checked.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == original, 'Draft changed while compiling')
            candidate.replace(DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'Public v1.3 digest mismatch')
    profiles = census()
    previous = boundary(profiles, False, False)
    raw = boundary(profiles, True, False)
    q5 = boundary(profiles, True, True)
    require(previous['parity_B'] == 13901, 'T2278 baseline did not reproduce')
    require(raw['parity_B'] == 17814, 'Disclosed first-spend boundary changed')
    require(q5['parity_B'] >= raw['parity_B'], 'Q5 relaxation ordering failed')
    native = replay(profiles, raw['parity_B'])
    notes = f'''== Prepaid relay parity and independent first spends

Turn 2278 recovered any one missing QRUOV public key across 256 payments at 50,000 online bytes. It required a 13,933-byte prepaid record and 255 cached keys. Disclosing all 256 keys on chain costs at least 6,052,096 WU before signatures or transaction framing.

Across {len(profiles)} enabled liboqs profiles at catalogued signature widths, the minimum prepaid XOR prefix rises from 13,901 to {raw['parity_B']:,} bytes when each first spend contributes its key, signature and 164 WU of stripped input fields. Both cases allow 50,000 online bytes, including a 64-byte request. Z3 excluded one byte less in each case. A native fixture with 165 keys of {next(iter(native['suite_counts']))} and 91 SQIsign-p324-3 keys recovered and verified all 256 missing positions individually. Its signature frame used 44,109 bytes. Its prepaid record used 17,846 bytes including the cohort identifier. The 255 surviving keys still supply {native['cached_key_B_at_largest_reply']:,} cached bytes when a largest key is missing.

The fixture consumes at least 3,994,407 WU in inputs, keys and signatures. Turn 2277's native single-core estimate of 151,943 WU per SQIsign check allows at most 26 such checks in a block. The fixture needs 91. Imposing that count limit alongside the disclosure bound raises or preserves the minimum prefix at {q5['parity_B']:,} bytes. This last result is a necessary bound under that host calibration. Full transaction and block framing, the other verification charges, algorithm admission and Core acceptance remain outside the model.

Turn 2277 addressed RT-Q2D's timing-method finding by calling liboqs directly from C. Its ten-candidate panel recorded three first-use prices and ten key-reference prices below 3,907 WU. Cross-CPU validation and council sign-off remain separate release gates.'''
    state = archive(notes) if args.archive else 'proof only'
    print(json.dumps({'status': 'PASS', 'enabled_profiles': len(profiles), 'z3': z3.get_version_string(),
                      'T2278_replay': previous, 'first_spend_lower_bound': raw,
                      'with_T2277_SQ_count_cap': q5, 'native_wire_replay': native,
                      'public_v1.3_sha256': PUBLIC_SHA, 'draft': state}, sort_keys=True))


if __name__ == '__main__':
    main()
