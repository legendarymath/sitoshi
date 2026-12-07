'''Verify how partitioning 64 spends changes Falcon/MAYO-2 Taproot funding costs.'''
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
N = 64
HEADING = '= Funding 64 deposits for payments of different widths'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def item(data):
    n = len(data)
    if n < 253:
        return bytes([n]) + data
    require(n <= 65535, 'fixture item exceeds supported CompactSize range')
    return b'\xfd' + n.to_bytes(2, 'little') + data


def measure(layout):
    # Project the witness onto fields whose lengths differ. Each payment uses
    # one enrolled key per algorithm. Reference and other common fields cancel.
    lengths = {}
    signature_checks = 0
    widths = {}
    for algorithm in ('Falcon-padded-512', 'MAYO-2'):
        with oqs.Signature(algorithm) as signer, oqs.Signature(algorithm) as verifier:
            pk = signer.generate_keypair()
            payment_lengths = []
            observed = set()
            for payment, inputs in enumerate(layout):
                wire = bytearray(item(pk))
                for index in range(inputs):
                    fixture = b'Sitoshi/funding-partition/v1\x00' + bytes(layout) + bytes([payment, index])
                    digest = hashlib.sha256(fixture).digest()
                    sig = signer.sign(digest)
                    require(verifier.verify(digest, sig, pk), 'stock signature check failed')
                    encoded = item(sig)
                    observed.add((len(item(pk)), len(encoded)))
                    wire.extend(encoded)
                    signature_checks += 1
                payment_lengths.append(len(wire))
            require(len(observed) == 1, 'the selected encoding has variable item widths')
            widths[algorithm] = observed.pop()
            lengths[algorithm] = payment_lengths
    falcon, mayo = lengths['Falcon-padded-512'], lengths['MAYO-2']
    # One extra depth level changes each control item from 33 to 65 bytes.
    depth_cost = sum(layout) * (len(item(bytes(65))) - len(item(bytes(33))))
    dual = depth_cost + sum(min(f, m) for f, m in zip(falcon, mayo))
    return widths, (sum(mayo) - sum(falcon), dual - sum(falcon), min(sum(falcon), sum(mayo)) - dual), signature_checks


def prove(label, violation):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(violation)
    result = solver.check()
    require(result == z3.unsat, f'{label}: {result}')


def bounds(widths):
    fk, fs = widths['Falcon-padded-512']
    mk, ms = widths['MAYO-2']
    key_premium, sig_saving = mk - fk, fs - ms
    premium = N * (len(item(bytes(65))) - len(item(bytes(33))))
    def saving(w):
        return max(0, sig_saving * w - key_premium)
    def symbolic_saving(w):
        delta = sig_saving * w - key_premium
        return z3.If(delta > 0, delta, 0)
    def gain(layout):
        fixed_difference = len(layout) * key_premium - N * sig_saving
        return sum(saving(w) for w in layout) + min(0, fixed_difference) - premium
    a, b = z3.Ints('smaller_payment larger_payment')
    # Moving one input to the larger payment preserves both the total and
    # the number of payments. Repetition reaches the one-large-payment split.
    # Reversing transfers until all widths differ by at most one reaches the minimum.
    prove('transfer cannot reduce savings', z3.And(2 <= a, a <= b, b < N,
          symbolic_saving(a - 1) + symbolic_saving(b + 1) < symbolic_saving(a) + symbolic_saving(b)))
    k = z3.Int('payment_count')
    fixed_difference = k * key_premium - N * sig_saving
    upper = symbolic_saving(N + 1 - k) + (k - 1) * saving(1) + z3.If(fixed_difference < 0, fixed_difference, 0) - premium
    prove('exact range admitting a strict dual-leaf win', z3.And(1 <= k, k <= N,
          (upper > 0) != z3.And(k >= 3, k <= 55)))
    rows = []
    for count in range(1, N + 1):
        q, r = divmod(N, count)
        balanced = [q] * (count - r) + [q + 1] * r
        concentrated = [1] * (count - 1) + [N - count + 1]
        low, high = gain(balanced), gain(concentrated)
        require(low <= high and low < 0, 'balanced split or extremum failed')
        rows.append([count, low, high])
    return rows, gain


def check_pdfs():
    expected = {f'Sitoshi-PQ-BTC-v0.{i}.pdf' for i in range(1, 10)}
    expected.update(f'Sitoshi-PQ-BTC-v1.{i}.pdf' for i in range(4))
    seen = set()
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, name = line.strip().split(None, 1)
        filename = Path(name.strip().lstrip('*')).name
        require(re.fullmatch(r'[0-9a-fA-F]{64}', digest) and filename in expected - seen, 'unexpected manifest entry')
        actual = hashlib.sha256((RELEASES / filename).read_bytes()).hexdigest()
        require(actual == digest.lower(), f'PDF digest mismatch for {filename}')
        seen.add(filename)
    require(seen == expected, 'public release inventory changed; review the release gate')
    return len(seen)


def archive(section):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8').replace('\r\n', '\n')
    if HEADING in text:
        require(text.count(HEADING) == 1 and section in text, 'existing archive section differs')
        return 'already archived'
    insertion = ('\n\n' + section + '\n').replace('\n', '\r\n' if b'\r\n' in original else '\n').encode('utf-8')
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as temp:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.partition-', suffix='.typ', delete=False) as stage:
            candidate = Path(stage.name)
        try:
            candidate.write_bytes(original + insertion)
            shutil.copymode(DRAFT, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(temp) / 'draft.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == original, 'draft changed during build; retry against the new draft')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'compiled and archived'


def main():
    layouts = {'singletons': [1] * 64, 'one_batch': [64], 'equal_width': [4] * 16, 'mixed_width': [1] * 8 + [7] * 8}
    data = {}
    total = 0
    for name, layout in layouts.items():
        widths, deltas, checks = measure(layout)
        require(widths == {'Falcon-padded-512': (900, 669), 'MAYO-2': (2931, 240)}, 'stock fields differ from T2676')
        data[name] = deltas
        total += checks
    require(data['singletons'][:2] == (102528, 2048) and data['one_batch'][:2] == (-25425, -23377), 'failed to reproduce T2676 endpoint differences')
    rows, gain = bounds(widths)
    for name, layout in layouts.items():
        require(data[name][2] == gain(layout), f'serialized and formal costs disagree for {name}')
    equal, mixed = data['equal_width'][2], data['mixed_width'][2]
    require((equal, mixed) == (-2048, 5728) and total == 512, 'matched payment-count control failed')
    pdfs = check_pdfs()
    section = f'''{HEADING}

Under the T2676 funding model, a wallet enrolls one key per algorithm and spends all 64 deposits. Each payment discloses its chosen key once. A second Taproot leaf adds one 32-byte sibling to each spent input. The comparison uses serialized witness weight and assumes that all other field widths match between algorithms.

Padded Falcon uses a 900-byte key item and a 669-byte signature item. MAYO-2 uses 2,931 and 240 bytes respectively. For a payment with $w$ inputs, choosing MAYO-2 changes the weight by $2031 - 429 w$ WU relative to Falcon. The replay reproduced the T2676 endpoint differences and checked {total} fresh signatures over synthetic input digests with stock liboqs.

Holding the payment count at 16, funding both leaves costs {-equal:,} WU over the better fixed policy when each payment spends four inputs. It saves {mixed:,} WU when eight payments spend one input each and eight spend seven. Both cases spend the same 64 deposits.

For a fixed payment count, moving an input from a smaller payment to an equally large or larger payment can only increase the benefit of choosing the cheaper algorithm separately for each payment. Z3 checked this transfer inequality. Equalizing widths gives the minimum benefit. Putting every extra input into one payment gives the maximum. Some partition strictly favors funding both leaves exactly when the payment count is between 3 and 55 inclusive. At every count, an evenly divided partition favors a fixed policy. These bounds compare three uniform funding policies. The R6.5 verification-work veto remains open.'''
    status = archive(section)
    print(json.dumps({'status': 'passed', 'stock_signature_checks': total, 'framed_key_and_signature_B': widths, 'gain_over_better_fixed_WU': {k: v[2] for k, v in data.items()}, 'bounds_by_payment_count_count_min_max_WU': rows, 'public_PDF_hashes_checked': pdfs, 'archive': status}))


if __name__ == '__main__':
    main()
