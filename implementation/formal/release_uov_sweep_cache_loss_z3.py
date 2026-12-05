"""Check raw public-key redelivery against the two Turn 1122 sweep receipts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
OWNERS = 256
UOV = 'OV-Is-pkc'
# (UOV cold excess, UOV warm saving), in bytes of complete delivery per sweep.
RECEIPTS = {'MAYO-2': (16257283, 36605), 'Falcon-padded-512': (16667896, 145928)}
FORMAL = ('release_slh128s_complete_fors_floor_z3.py', 'release_fe1_reference_prefix_induction_z3.py')
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def require(condition, detail):
    if not condition:
        raise RuntimeError(str(detail))


def unsat(*constraints):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    answer = solver.check()
    require(answer == z3.unsat, ('expected unsat', str(answer), str(solver.model()) if answer == z3.sat else solver.reason_unknown()))


def sample_keys(name):
    keys = []
    for index in range(3):
        message = f'Sitoshi raw key delivery fixture {index}'.encode()
        with oqs.Signature(name) as signer:
            key = bytes(signer.generate_keypair())
            signature = signer.sign(message)
            require(len(key) == signer.details['length_public_key'], name)
            require(signer.verify(message, signature, key), (name, 'valid fixture'))
            require(not signer.verify(message + b'.', signature, key), (name, 'message binding'))
            keys.append(key)
    require(len(set(keys)) == 3 and len({len(key) for key in keys}) == 1, name)
    return keys


def audit_pair(name, uov_keys, other_keys):
    cold_excess, warm_saving = RECEIPTS[name]
    extra_key_bytes = len(uov_keys[0]) - len(other_keys[0])
    require(extra_key_bytes > 0, name)
    # Test the all-cold receipt independently from stock key lengths and the warm delta.
    require(OWNERS * extra_key_bytes - warm_saving == cold_excess, (name, 'cold receipt mismatch'))
    sweeps, deliveries = z3.Ints('sweeps deliveries')
    delta = extra_key_bytes * deliveries - warm_saving * sweeps
    max_deliveries = (warm_saving * sweeps - 1) / extra_key_bytes
    unsat(sweeps >= 1, deliveries >= OWNERS, deliveries <= OWNERS * sweeps,
          (delta < 0) != (deliveries <= max_deliveries))
    rows = []
    for misses in range(4):
        # Raw redelivery in a known owner order with authenticated bindings supplied by the caller.
        uov_payload = b''.join(uov_keys[:misses])
        other_payload = b''.join(other_keys[:misses])
        extra_payload = len(uov_payload) - len(other_payload)
        require(extra_payload == misses * extra_key_bytes, (name, misses))
        recurring_delta = extra_payload - warm_saving
        scheduled_deliveries = OWNERS + misses * (sweeps - 1)
        total = z3.substitute(delta, (deliveries, scheduled_deliveries))
        unsat(sweeps >= 1, total != cold_excess + recurring_delta * (sweeps - 1))
        first = None
        if recurring_delta >= 0:
            unsat(sweeps >= 1, total < 0)
        else:
            first = 2 + cold_excess // (-recurring_delta)
            unsat(sweeps >= 1, sweeps < first, total < 0)
            unsat(sweeps >= first, total >= 0)
            require(cold_excess + (first - 2) * recurring_delta >= 0, 'preceding sweep')
            require(cold_excess + (first - 1) * recurring_delta < 0, 'first saving')
        rows.append({'missing_keys_per_later_sweep': misses, 'uov_raw_redelivery_bytes': len(uov_payload), 'baseline_raw_redelivery_bytes': len(other_payload), 'later_sweep_uov_minus_baseline_bytes': recurring_delta, 'first_strict_saving_sweep': first})
    require(rows[0]['first_strict_saving_sweep'] == {'MAYO-2': 446, 'Falcon-padded-512': 116}[name], (name, 'T1122 crossover'))
    return {'cold_excess_bytes': cold_excess, 'warm_saving_bytes': warm_saving, 'extra_bytes_per_redelivered_key': extra_key_bytes, 'rows': rows}


def replay_formal():
    results = []
    with tempfile.TemporaryDirectory() as tmp:
        repo = Path(tmp) / 'repo'
        for folder in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / folder, repo / folder, ignore=shutil.ignore_patterns('__pycache__', 'target'))
        for name in FORMAL:
            script = repo / 'implementation/formal' / name
            run = subprocess.run([sys.executable, str(script)], cwd=repo, capture_output=True, text=True, timeout=120)
            require(run.returncode == 0, (name, run.stdout[-1500:], run.stderr[-1500:]))
            decoder = json.JSONDecoder()
            receipt = None
            for pos, char in enumerate(run.stdout):
                if char != '{':
                    continue
                try:
                    obj, _ = decoder.raw_decode(run.stdout, pos)
                except ValueError:
                    continue
                if isinstance(obj, dict) and obj.get('status') == 'PASS':
                    receipt = obj
                    break
            require(receipt is not None, (name, 'missing PASS receipt', run.stdout[-1500:]))
            results.append({'script': name, 'sha256': hashlib.sha256(script.read_bytes()).hexdigest(), 'exit': run.returncode, 'status': receipt['status']})
    return results


def archive(pairs, key_lengths, original):
    lines = ['// BEGIN release-uov-cache-loss-z3', '== Public-key redelivery across coordinated sweeps', '',
             'Turn 1122 measured two signed sweeps from 256 independent owners. The following projection repeats the measured warm packet-size differences and starts each recipient with an empty cache. On each later sweep the same owner keys are missing under both algorithms. Each missing key is delivered once in raw liboqs form. The recipient already knows the owner order and has authenticated key bindings. The accounting includes the unsigned transaction and detached approvals. It excludes Bitcoin spending witnesses, enrollment authentication and transport framing for key redelivery.', '',
             f'A single raw compact-key UOV public key occupies {key_lengths[UOV]:,} bytes. A recipient that needs even one complete inline key crosses the 50,000-byte target before receiving the transaction or signatures.', '']
    for name, pair in pairs.items():
        lines.append(f"Against {name}, UOV saves {pair['warm_saving_bytes']:,} bytes on each fully warm sweep. Each raw key that both recipients must fetch adds {pair['extra_bytes_per_redelivered_key']:,} more bytes to UOV delivery. With an initially empty cache, the first sweep costs UOV an extra {pair['cold_excess_bytes']:,} bytes.")
        lines.append('')
        for row in pair['rows']:
            count = row['missing_keys_per_later_sweep']
            first = row['first_strict_saving_sweep']
            finding = f'UOV first saves total bytes on sweep {first:,}.' if first is not None else 'Cumulative UOV delivery stays larger at every sweep count in this model.'
            lines.append(f'- Missing keys per later sweep = {count}. {finding}')
        lines.append('')
    lines.extend(['Z3 checked both sides of each strict crossover for every positive integer sweep count. The variable-loss calculation also covers uneven losses across sweeps when both schemes redeliver the same total number of keys. Turn 1122 supplies the warm packet differences. The redelivery test independently checked both cold differences against generated liboqs public keys.', '', 'Turn 1123 measured 888 WU for the header, transaction count and coinbase in its Bitcoin Core witness fixture. That envelope leaves room for at most 2,765 charges of 1,446 WU before other transaction costs. Turn 1120 restored the FE-1 R3 table rule. Independent differential verification of the native FE-1.2 opening remains outstanding at this checkpoint.', '// END release-uov-cache-loss-z3'])
    section = ('\n'.join(lines) + '\n').encode()
    require(DRAFT.read_bytes() == original, 'archival draft changed during replay')
    if lines[0].encode() in original:
        require(original.count(lines[0].encode()) == 1 and section in original, 'existing archival section differs')
        return 'already current'
    candidate = original.rstrip(b'\r\n') + b'\n\n' + section
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        preview = Path(tmp) / 'preview.pdf'
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            staged = Path(handle.name)
        try:
            staged.write_bytes(candidate)
            shutil.copymode(DRAFT, staged)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(preview)], cwd=ROOT, check=True, timeout=120)
            require(preview.is_file() and preview.stat().st_size > 0, 'missing draft preview')
            require(DRAFT.read_bytes() == original, 'archival draft changed during typesetting')
            os.replace(staged, DRAFT)
        finally:
            staged.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    original = DRAFT.read_bytes()
    public = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    require(hashlib.sha256(public.read_bytes()).hexdigest() == PUBLIC_HASH, 'public v0.7 SHA-256 mismatch')
    keys = {name: sample_keys(name) for name in (UOV, *RECEIPTS)}
    lengths = {name: len(material[0]) for name, material in keys.items()}
    require(lengths[UOV] > 50000, 'recheck the one-key inline boundary')
    pairs = {name: audit_pair(name, keys[UOV], keys[name]) for name in RECEIPTS}
    replays = replay_formal()
    result = archive(pairs, lengths, original) if args.update_draft else 'verification only'
    print(json.dumps({'status': 'PASS', 'source_turn_for_warm_differences': 1122, 'owners': OWNERS, 'public_key_bytes': lengths, 'comparisons': pairs, 'formal_replays': replays, 'public_v07_sha256': PUBLIC_HASH, 'draft': result, 'z3_version': z3.get_version_string()}, sort_keys=True))


if __name__ == '__main__':
    main()
