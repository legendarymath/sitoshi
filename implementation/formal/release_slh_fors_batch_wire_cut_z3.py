"""Check public FORS field budgets for a prospective SLH-DSA batch proof.

Run with --archive to install the verified results in the private Typst draft.
The serialized projections are fields of real signatures. They are not proofs.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
BATCHES = (16, 64, 256, 1024)
N, K, A = 16, 14, 12  # SHA2-128s element bytes, FORS trees, tree height
D, HP, WOTS_LEN = 7, 9, 35
CAP = 50_000  # Strict decimal-byte target
BLOCK_WU, SLH_FLOOR = 4_000_000, 6721
PDF_SHA = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def require(test, message):
    if not test:
        raise RuntimeError(message)


def expect(constraints, answer):
    solver = z3.Solver()
    solver.set(timeout=15000)
    solver.add(*constraints)
    result = solver.check()
    require(result == answer, f'Expected {answer}, got {result} for {constraints}')


def signed_layout():
    names = oqs.get_enabled_sig_mechanisms()
    accepted = {'slhdsasha2128s', 'slhdsapuresha2128s'}
    alg = next((s for s in names if re.sub('[^a-z0-9]', '', s.lower()) in accepted), None)
    require(alg is not None, 'A pure FIPS 205 SHA2-128s implementation is required')
    path_size = (1 + A) * N
    hypertree_bytes = D * (WOTS_LEN + HP) * N
    keys = set()
    for i in range(4):
        with oqs.Signature(alg) as signer:
            pk = signer.generate_keypair()
            msg = b'Sitoshi SLH wire projection v1' + i.to_bytes(4, 'big')
            sig = signer.sign(msg)
            require(signer.verify(msg, sig, pk), 'Fresh signature failed verification')
            require(pk not in keys and len(pk) == 2*N, 'Unexpected public key')
            keys.add(pk)
            r = sig[:N]
            paths = [sig[N+j*path_size:N+(j+1)*path_size] for j in range(K)]
            suffix = sig[N+K*path_size:]
            require(len(suffix) == hypertree_bytes and len(sig) == 7856, 'Signature layout drift')
            require(r + b''.join(paths) + suffix == sig, 'Partition failed to round-trip')
            secrets = [p[:N] for p in paths]
            require(len(r + b''.join(secrets)) == 240, 'Unexpected projected byte count')
            require(all(len(p[N:]) == A*N for p in paths), 'Incomplete FORS authentication path')
            for j in (0, K-1):
                altered = bytearray(sig)
                altered[N+j*path_size] ^= 1
                require(not signer.verify(msg, bytes(altered), pk), 'Changed FORS field accepted')
    return {'algorithm': alg, 'distinct_valid_keys': len(keys), 'signature_B': len(sig),
            'R_B': len(r), 'secret_B': len(secrets[0]), 'complete_tree_opening_B': len(paths[0]),
            'R_and_all_secrets_B': len(r + b''.join(secrets)), 'hypertree_B': len(suffix)}


def field_budget(batch, width):
    # R remains public for each input. Each retained field is serialized verbatim.
    # A root is an interface choice of the future prover, not a field in the signature.
    base = batch*N
    count, each, overhead = z3.Ints('count each overhead')
    feasible = [count >= 0, count <= batch*K, overhead >= 0,
                base + count*width + overhead < CAP]
    pooled = min(batch*K, (CAP-1-base)//width)
    uniform = min(K, pooled//batch)
    expect(feasible + [count == pooled, overhead == 0], z3.sat)
    expect(feasible + [count > pooled], z3.unsat)
    expect(feasible + [count == each*batch, each == uniform, overhead == 0], z3.sat)
    expect(feasible + [count == each*batch, each > uniform], z3.unsat)
    return {'all_14_per_input_B': base + batch*K*width,
            'max_fields_across_batch': pooled, 'max_equal_fields_per_input': uniform,
            'remaining_B_at_uniform_max': CAP-1-base-batch*uniform*width}


def replay_carrier():
    source = ROOT/'implementation/crypto/slh_honest_block_capacity.py'
    run = subprocess.run([sys.executable, '-B', str(source)], cwd=ROOT, capture_output=True,
                         text=True, timeout=180)
    require(run.returncode == 0, 'Capacity replay failed: ' + (run.stderr + run.stdout)[-1600:])
    report = None
    for start in re.finditer(r'(?m)^[ \t]*\{', run.stdout):
        try:
            candidate, _ = json.JSONDecoder().raw_decode(run.stdout[start.start():].lstrip())
        except ValueError:
            continue
        if isinstance(candidate, dict) and candidate.get('status') == 'PASS' and candidate.get('signature_B') == 7856:
            report = candidate
            break
    require(report is not None, 'Missing passing SLH capacity report')
    def collect(value):
        if isinstance(value, dict):
            if 'max_checks' in value:
                yield value['max_checks']
            for child in value.values():
                yield from collect(child)
        elif isinstance(value, list):
            for child in value:
                yield from collect(child)
    capacities = sorted(collect(report))
    require(capacities == [491, 492, 493, 494], f'Capacity replay changed: {capacities}')
    checks, charged = z3.Ints('checks charged')
    floor_only = [checks >= 0, charged >= checks*SLH_FLOOR, charged <= BLOCK_WU]
    maximum = BLOCK_WU//SLH_FLOOR
    expect(floor_only + [checks == maximum], z3.sat)
    expect(floor_only + [checks > maximum], z3.unsat)
    expect(floor_only + [checks == 1024], z3.unsat)
    return {'turn1357_source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
            'replayed_capacities_sorted': capacities, 'floor_only_upper_bound': maximum,
            'minimum_WU_if_1024_separate_charges': 1024*SLH_FLOOR}


def archive(rows, carrier):
    draft = ROOT/'specs/drafts/SIT-BIP-0001.typ'
    public = ROOT/'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
    manifest = (public.parent/'SHA256SUMS.txt').read_text(encoding='utf-8-sig')
    require(hashlib.sha256(public.read_bytes()).hexdigest() == PDF_SHA and
            any(public.name in line and PDF_SHA in line.lower() for line in manifest.splitlines()),
            'Public v0.7 digest or manifest mismatch')
    original = draft.read_bytes()
    begin, end = '// BEGIN SLH FORS batch wire cut v1', '// END SLH FORS batch wire cut v1'
    lines = [begin, '== Public FORS fields in a block-level signature proof', '',
             'Four independently keyed SHA2-128s signatures passed native verification. Each 7,856-byte signature contains a 16-byte randomizer, 14 FORS openings of 208 bytes each, and a 4,928-byte hypertree signature. Each FORS opening carries one 16-byte secret and twelve 16-byte authentication nodes.', '',
             'Consider a batch that sends one randomizer per input and copies selected fields verbatim. A retained secret or a prover-supplied intermediate tree root costs 16 bytes. A complete tree opening costs 208 bytes. The following bounds give all other proof and framing fields an initial cost of zero. Remaining bytes must cover those fields in a complete protocol.', '']
    for b in BATCHES:
        small, full = rows[b]['secret_or_intermediate_root'], rows[b]['complete_tree_opening']
        lines.append(f'- {b} inputs. Keeping all secrets and randomizers costs {small["all_14_per_input_B"]:,} bytes. Under a strict 50,000-byte cap, each input can expose at most {small["max_equal_fields_per_input"]} equally allocated secrets or roots, leaving {small["remaining_B_at_uniform_max"]:,} bytes. With complete FORS openings the uniform maximum is {full["max_equal_fields_per_input"]} per input.')
    lines += ['', 'These bounds apply to fixed-width public fields. A circuit can keep randomizers or FORS values private and bind verification to the transaction and its authorized keys. Its serialized proof size, soundness and one-core verification time still require an integrated prover and verifier.', '',
              f'The ordinary carrier replay reproduced block capacities of 492 distinct-key and 494 shared-key checks in the specified sweep template, or 491 and 493 under the transaction weight cap. If a batch retains a separate 6,721 WU charge per input, 1,024 inputs require at least {carrier["minimum_WU_if_1024_separate_charges"]:,} WU before other costs. A candidate that replaces those checks with one aggregate verification needs an independently measured work charge.', end]
    section = '\n'.join(lines)
    old = original.decode('utf-8')
    require(old.count(begin) == old.count(end) and old.count(begin) <= 1, 'Ambiguous archival markers')
    if begin in old:
        left, tail = old.split(begin, 1)
        require(end in tail, 'Misordered archive markers')
        updated = left + section + tail.split(end, 1)[1]
    else:
        updated = old.rstrip('\r\n') + '\n\n' + section + '\n'
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as f:
        staged = Path(f.name)
    try:
        staged.write_bytes(updated.encode('utf-8'))
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(staged), str(Path(tmp)/'draft.pdf')], cwd=ROOT, check=True, timeout=180)
        require(draft.read_bytes() == original, 'Archive changed during compilation. Retry against the new draft.')
        if updated != old:
            os.chmod(staged, stat.S_IMODE(draft.stat().st_mode))
            os.replace(staged, draft)
    finally:
        staged.unlink(missing_ok=True)
    return 'private draft compiled; public v0.7 digest matched'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    layout = signed_layout()
    rows = {b: {'secret_or_intermediate_root': field_budget(b, layout['secret_B']),
                'complete_tree_opening': field_budget(b, layout['complete_tree_opening_B'])} for b in BATCHES}
    carrier = replay_carrier()
    outcome = archive(rows, carrier) if args.archive else 'skipped'
    print(json.dumps({'status': 'PASS', 'z3': z3.get_version_string(), 'layout': layout,
                      'strict_cap_B': CAP, 'batch_bounds': rows, 'carrier': carrier, 'archive': outcome,
                      'scope': 'Four real signature layouts. Batch bounds are exact in the stated raw-field model. Integrated aggregate proof bytes and CPU remain unmeasured.'}, sort_keys=True))


if __name__ == '__main__':
    main()
