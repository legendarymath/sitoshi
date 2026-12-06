import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
R622 = ROOT / 'specs/drafts/sit_bip_0002_r6_22_cpu_floor_global_budget.py'
FRAME = ROOT / 'implementation/formal/release_r621_compact_signature_targets_z3.py'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
START = '// BEGIN release-r622-distinct-key-disclosure\n'
END = '// END release-r622-distinct-key-disclosure\n'
N = 32


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compact_size_length(value):
    if value < 253:
        return 1
    if value <= 65535:
        return 3
    if value <= 4294967295:
        return 5
    return 9


def measure(name):
    samples = []
    public_digests = set()
    for index in range(4):
        with oqs.Signature(name) as signer, oqs.Signature(name) as verifier:
            pk = signer.generate_keypair()
            public_digests.add(hashlib.sha256(pk).digest())
            message = hashlib.sha256(f'Sitoshi disclosure fixture {index}'.encode()).digest()
            signature = signer.sign(message)
            require(verifier.verify(message, signature, pk), f'{name} fixture failed')
            changed = bytes([message[0] ^ 1]) + message[1:]
            require(not verifier.verify(changed, signature, pk), f'{name} message binding failed')
            cap = int(signer.details['length_signature'])
            require(0 < len(signature) <= cap, f'{name} signature length outside native cap')
            require(len(pk) == int(signer.details['length_public_key']), f'{name} public key length mismatch')
            samples.append((len(pk), len(signature), cap))
    require(len(public_digests) == 4, f'{name} duplicated a fixture key')
    require(len({(p, c) for p, _, c in samples}) == 1, f'{name} inconsistent native metadata')
    return {'pk_B': samples[0][0], 'observed_sig_B': [s for _, s, _ in samples], 'cap_B': samples[0][2]}


def inputs(pk, sig, floor):
    # Turn 1336 reference framing includes the stripped input. A disclosure
    # adds the CompactSize-prefixed key item before applying the CPU floor.
    raw = 235 + compact_size_length(sig) + sig
    first = raw + compact_size_length(pk) + pk
    return {'raw_ref': raw, 'raw_first': first, 'ref': max(raw, floor), 'first': max(first, floor)}


def overhead(outputs):
    # Version, vin count, vout count, outputs and locktime are stripped bytes.
    # A 34-byte P2TR script has a 43-byte output. Marker and flag add 2 WU.
    return 4 * (4 + compact_size_length(N) + compact_size_length(outputs) + 43 * outputs + 4) + 2


def total(row, keys, outputs):
    return overhead(outputs) + keys * row['first'] + (N - keys) * row['ref']


def certify(candidate, baseline, outputs):
    # Enumerate by charging the actual sequence of first uses and references.
    # Independently ask Z3 for any difference from the closed-form fee inequality.
    def ledger(row, keys):
        charges = [row['first']] * keys + [row['ref']] * (N - keys)
        return overhead(outputs) + sum(charges)

    winners = [k for k in range(1, N + 1) if 3 * ledger(candidate, k) <= ledger(baseline, k)]
    k = z3.Int('distinct_disclosed_keys')
    predicate = 3 * total(candidate, k, outputs) <= total(baseline, k, outputs)
    membership = z3.Or(*[k == j for j in winners]) if winners else z3.BoolVal(False)
    solver = z3.Solver()
    solver.add(k >= 1, k <= N, z3.Xor(predicate, membership))
    require(solver.check() == z3.unsat, 'Z3 disagrees with itemized charge enumeration')
    # Check whether describing the answer by a single upper boundary is accurate.
    require(winners == list(range(1, len(winners) + 1)), 'qualifying counts do not form a prefix')
    limit = len(winners)
    boundary = []
    for j in sorted({1, N, limit, limit + 1} & set(range(1, N + 1))):
        boundary.append({'keys': j, 'candidate_WU': ledger(candidate, j), 'baseline_WU': ledger(baseline, j)})
    return {'largest_key_count_at_3x': limit, 'boundary': boundary, 'z3_disagreement': 'unsat'}


def archive(result):
    original = DRAFT.read_bytes()
    old = original.decode('utf-8').replace('\r\n', '\n')
    require(old.count(START) == old.count(END) and old.count(START) <= 1, 'ambiguous archive section')
    mayo = result['native']['MAYO-2']
    ml = result['native']['ML-DSA-44']
    rows = result['modeled_inputs']
    panels = result['panels']
    delta = rows['MAYO-2']['ref'] - 475
    text = [START.rstrip(), '== How distinct signing keys affect MAYO-2 payment weight', '',
            f'The RunPod liboqs build verified four independently keyed payments per algorithm. MAYO-2 public keys occupied {mayo["pk_B"]} bytes and its signature capacity was {mayo["cap_B"]} bytes. ML-DSA-44 used {ml["pk_B"]} and {ml["cap_B"]} bytes respectively. Each signature failed verification after a one-bit change to its payment digest.', '',
            f'Using the Turn 1336 input framing and the Turn 1341 CPU floors gives {rows["MAYO-2"]["ref"]} WU per MAYO-2 reference at signature capacity. The difference from the 475 WU reported at Turn 1341 is {delta:+d} WU. ML-DSA-44 reproduces the 2,658 WU reference and 3,973 WU first disclosure.']
    if delta:
        text.append('The MAYO-2 row needs reconciliation against the original framing and algorithm parameters. The thresholds below apply only to the explicitly reconstructed model.')
    text.extend(['', 'Both sides spend 32 inputs, disclose each distinct key once and use the same outputs. The calculation charges each input the greater of its framed weight and its verification floor. A threefold saving requires the full candidate charge multiplied by three to fit within the baseline charge.'])
    for profile, label in [('payments', '33 Taproot outputs'), ('consolidation', 'one Taproot output')]:
        a = panels[profile]['ML_v07']['largest_key_count_at_3x']
        b = panels[profile]['ML_R622']['largest_key_count_at_3x']
        text.append(f'With {label}, the largest qualifying number of distinct keys is {a} against v0.7 ML-DSA-44 pricing and {b} against R6.22 ML-DSA-44 pricing. Zero denotes an empty qualifying set.')
    text.extend(['', 'These are modeled transaction charges at equal fee rates. R6.22 remains a candidate. The calculation uses its published host CPU floors and leaves Red-Team finding R621-F1 open.', END.rstrip()])
    section = '\n'.join(text) + '\n'
    if START in old:
        before, rest = old.split(START, 1)
        _, after = rest.split(END, 1)
        revised = before + section + after
    else:
        revised = old.rstrip() + '\n\n' + section
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temporary:
        temp = Path(temporary)
        # Stage the source beside the draft so relative Typst asset paths resolve.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as stream:
            staged = Path(stream.name)
            stream.write(revised.replace('\n', '\r\n' if b'\r\n' in original else '\n').encode())
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(temp / 'preview.pdf')], check=True)
            require((temp / 'preview.pdf').read_bytes().startswith(b'%PDF-'), 'invalid draft preview')
            require(DRAFT.read_bytes() == original, 'archival source changed during verification')
            shutil.copymode(DRAFT, staged)
            os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(sha(PUBLIC) == PUBLIC_SHA, 'published v0.7 digest mismatch')
    native = {name: measure(name) for name in ('ML-DSA-44', 'MAYO-2')}
    ml = native['ML-DSA-44']
    mayo = native['MAYO-2']
    rows = {'ML_R622': inputs(ml['pk_B'], ml['cap_B'], 278), 'ML_v07': inputs(ml['pk_B'], ml['cap_B'], 3256), 'MAYO-2': inputs(mayo['pk_B'], mayo['cap_B'], 336)}
    require((rows['ML_R622']['ref'], rows['ML_R622']['first'], rows['ML_v07']['ref']) == (2658, 3973, 3256), 'ML framing replay failed')
    require(inputs(32, 847, 0)['raw_ref'] == 1085 and inputs(32, 89, 0)['raw_ref'] == 325, 'Turn 1336 reference boundaries failed')
    panels = {profile: {model: certify(rows['MAYO-2'], rows[model], outputs) for model in ('ML_v07', 'ML_R622')} for profile, outputs in [('consolidation', 1), ('payments', 33)]}
    result = {'native': native, 'modeled_inputs': rows, 'panels': panels, 'mayo_reference_delta_vs_T1341_WU': rows['MAYO-2']['ref'] - 475, 'source_sha256': {p.name: sha(p) for p in (FRAME, R622, PUBLIC)}, 'z3': z3.get_version_string(), 'scope': 'Signature capacity and Turn 1336 framing. One disclosure per distinct key per transaction. Equal outputs and fee rate. CPU floors are inputs from prior runs.'}
    if args.update_draft:
        archive(result)
    result['archive_updated'] = args.update_draft
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
