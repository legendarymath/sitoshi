"""Cross-check independent key disclosure, Q2 CPU pricing and the T2265 relay budget."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
Q2 = ROOT / 'specs/drafts/sit_bip_0002_r6_5_q2_paired_falcon_density_sqisign.py'
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v1.3.pdf'
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
N = 256
BLOCK = 4_000_000
RELAY = 50_000
FRAME = 4
ARCHIVED_CHARGE = 147_422
TITLE = 'Independent key disclosure in the OV and SQIsign relay comparison'
BEGIN = '// BEGIN release-independent-key-disclosure-and-density\n'
END = '// END release-independent-key-disclosure-and-density\n'


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def native_widths(name):
    message = b'Sitoshi independent-key disclosure release check v1'
    with oqs.Signature(name) as signer:
        public = signer.generate_keypair()
        signature = signer.sign(message)
    with oqs.Signature(name) as verifier:
        require(verifier.verify(message, signature, public), name + ' verification failed')
        require(not verifier.verify(message + b'.', signature, public), name + ' accepted the control')
    return len(public), len(signature)


def replay_q2():
    run = subprocess.run([sys.executable, str(Q2)], cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    lines = [line for line in run.stdout.splitlines() if line.startswith('PASS: SIT-BIP-0002 R6.5-Q2')]
    require(run.returncode == 0 and len(lines) == 1, run.stdout[-4000:])
    match = re.search(r'charge\s+([\d,]+)\s+WU,\s*([\d,]+)/block', lines[0])
    require(match is not None, lines[0])
    charge, per_block = (int(value.replace(',', '')) for value in match.groups())
    require(charge > 0 and BLOCK // charge == per_block, lines[0])
    return charge, lines[0]


def check(label, expected, *constraints):
    solver = z3.Solver()
    solver.add(*constraints)
    result = solver.check()
    require(result == expected, f'{label}: expected {expected}, got {result}')
    return str(result)


def verify(ov, sq, fresh_charge):
    ov_key, ov_sig = ov
    sq_key, sq_sig = sq
    ov_field = ov_key + ov_sig
    sq_field = sq_key + sq_sig
    count = z3.Int('sqisign_inputs')
    domain = [count >= 0, count <= N]

    def raw_fields(k):
        return (N - k) * ov_field + k * sq_field

    def relay_fields(k):
        return FRAME + (N - k) * ov_sig + k * sq_sig

    def charged_fields(k, price):
        return (N - k) * ov_field + k * max(sq_field, price)

    counts = range(N + 1)
    min_sq = min(k for k in counts if raw_fields(k) <= BLOCK)
    max_cached_sq = max(k for k in counts if relay_fields(k) <= RELAY)
    # Each candidate uses only signature relay, full raw key disclosure and the SQ charge.
    # OV receives zero additional CPU debit. All omitted transaction fields cost >= 0 WU.
    thresholds = [((BLOCK - (N - k) * ov_field) // k, k) for k in counts if k > 0
                  and raw_fields(k) <= BLOCK and relay_fields(k) <= RELAY]
    limit, witness = max(thresholds)
    require((min_sq, max_cached_sq, limit, witness) == (172, 237, 13131, 237), 'fixture drift')
    proofs = {
        'fewer_disclosures_of_sq_cannot_fit': check('raw disclosure lower bound', z3.unsat, *domain,
            raw_fields(count) <= BLOCK, count < min_sq),
        'minimum_sq_raw_fields_fit': check('raw endpoint', z3.sat, *domain, count == min_sq,
            raw_fields(count) <= BLOCK),
        'more_sq_signatures_exceed_relay': check('cached relay upper bound', z3.unsat, *domain,
            relay_fields(count) <= RELAY, count > max_cached_sq),
        'historical_independent_caps': check('even separate caps exclude the batch', z3.unsat, *domain,
            raw_fields(count) <= BLOCK, count * ARCHIVED_CHARGE <= BLOCK),
        'best_price_witness': check('price endpoint', z3.sat, *domain, count == witness,
            relay_fields(count) <= RELAY, charged_fields(count, limit) <= BLOCK),
        'one_more_wu_excludes_all_allocations': check('next price', z3.unsat, *domain,
            relay_fields(count) <= RELAY, charged_fields(count, limit + 1) <= BLOCK),
    }
    fresh_expected = z3.sat if fresh_charge <= limit else z3.unsat
    proofs['fresh_q2_joint_budgets'] = check('fresh paired calibration', fresh_expected, *domain,
        relay_fields(count) <= RELAY, charged_fields(count, fresh_charge) <= BLOCK)
    require(relay_fields(0) == 34564 and raw_fields(min_sq - 1) == 4020103, 'byte control drift')
    return {'proofs': proofs, 'minimum_sq_for_raw_disclosures': min_sq,
            'raw_WU_one_fewer': raw_fields(min_sq - 1), 'raw_WU_at_minimum': raw_fields(min_sq),
            'historical_sq_cpu_only_cap': BLOCK // ARCHIVED_CHARGE, 'fresh_sq_cpu_only_cap': BLOCK // fresh_charge,
            'largest_sq_charge_in_reduced_model_WU': limit, 'witness_sq': witness, 'witness_ov': N - witness,
            'witness_relay_B': relay_fields(witness), 'witness_charged_WU': charged_fields(witness, limit),
            'same_mix_next_price_WU': charged_fields(witness, limit + 1)}


def archive(result, fresh_charge):
    text = (BEGIN + '== ' + TITLE + '\n\n'
        'Turn 2265 measured 34,564 bytes for a cached relay frame carrying 256 OV signatures. '
        'For independent committed-key spends, assume each funding output commits to one key, '
        'each spend discloses that key in its witness, and each witness byte costs at least one weight unit. '
        'The tested OV encoding uses a 46,591-byte key and a 135-byte signature. SQIsign-p324-3 uses '
        'an 83-byte key and a 200-byte signature. At least 172 of the 256 inputs must use SQIsign '
        'for the raw keys and signatures alone to fit in 4,000,000 WU. With 171, they cost 4,020,103 WU. '
        'Turn 2261 priced a SQIsign check at 147,422 WU, allowing at most 27 even with the entire block available.\n\n'
        f'The fresh Q2 paired replay priced SQIsign at {fresh_charge:,} WU. '
        f'The joint feasibility query at that price returned {result["proofs"]["fresh_q2_joint_budgets"]}. '
        'With all relay keys cached, a four-byte frame header, and OV charged only for its raw fields, '
        'the largest feasible SQIsign price is 13,131 WU. The arithmetic witness uses 19 OV and 237 SQIsign '
        'inputs, occupies 49,969 relay bytes, and costs 3,999,841 WU. At 13,132 WU every allocation exceeds '
        'a budget. Transaction framing, scripts, block overhead, cache repair and any additional OV verification '
        'debit consume further resources. This is a necessary re-entry bound for the specified disclosure model. '
        'Q1 and Q2 retain their published dispositions. Neither candidate has a tapleaf slot.\n' + END)
    source = DRAFT.read_bytes()
    original = source.decode('utf-8')
    newline = '\r\n' if '\r\n' in original else '\n'
    old = original.replace('\r\n', '\n')
    if BEGIN in old or END in old:
        require(old.count(BEGIN) == old.count(END) == 1, 'ambiguous archive markers')
        first = old.index(BEGIN)
        last = old.index(END, first) + len(END)
        updated = old[:first] + text + old[last:]
    else:
        updated = old + '\n\n' + text
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        candidate = Path(tmp) / 'archive.typ'
        candidate.write_bytes(updated.replace('\n', newline).encode('utf-8'))
        # Compile with the candidate in the actual source directory to preserve relative imports.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
            staged.write(candidate.read_bytes())
            stage = Path(staged.name)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(Path(tmp) / 'preview.pdf')],
                           cwd=ROOT, check=True, timeout=300)
            require(DRAFT.read_bytes() == source, 'draft changed during compilation')
            if updated == old:
                return 'already current'
            os.chmod(stage, DRAFT.stat().st_mode & 0o777)
            os.replace(stage, DRAFT)
            return 'updated'
        finally:
            stage.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_HASH, 'v1.3 hash mismatch')
    ov = native_widths('OV-Ip-pkc-skc')
    sq = native_widths('SQIsign-p324-3')
    require((ov, sq) == ((46591, 135), (83, 200)), 'installed native widths differ from the receipts')
    price, q2_pass = replay_q2()
    result = verify(ov, sq, price)
    receipt = {'z3': z3.get_version_string(), 'native_key_and_signature_B': {'OV': ov, 'SQIsign': sq},
               'Q2_replay': q2_pass, 'historical_charge_WU': ARCHIVED_CHARGE, 'fresh_charge_WU': price,
               'public_v1.3_sha256': PUBLIC_HASH, 'joint_bounds': result}
    receipt['draft'] = archive(result, price) if args.archive else 'check only'
    receipt['status'] = 'PASS'
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
