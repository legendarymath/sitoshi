import argparse
import hashlib
import json
import os
import re
import shutil
import statistics
import subprocess
import tempfile
import time
from pathlib import Path

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
MARKER = '// release-editor: first-use-panel-work-r2'
LIMIT = 4_000_000
RESERVE = 4_000
PANEL = 64
PACKED_FALCON_KEY = 876  # Turns 1528 and 1533, triplet encoding
V07 = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + n.to_bytes(2, 'little')
    if n <= 0xffffffff:
        return b'\xfe' + n.to_bytes(4, 'little')
    return b'\xff' + n.to_bytes(8, 'little')


def vector(data):
    return compact(len(data)) + data


def stack_bytes(pk, sig):
    return len(compact(2) + vector(pk) + vector(sig))


def stripped_payment_bytes():
    txin = bytes(32) + bytes(4) + vector(b'') + bytes.fromhex('ffffffff')
    txout = (1000).to_bytes(8, 'little') + vector(b'\x51\x20' + bytes(32))
    return len((2).to_bytes(4, 'little') + compact(1) + txin + compact(1) + txout + bytes(4))


def fixtures(name, count):
    rows = []
    with oqs.Signature(name) as reader:
        for i in range(count):
            message = hashlib.sha256(f'Sitoshi release editor/payment/{i}'.encode()).digest()
            with oqs.Signature(name) as signer:
                pk = signer.generate_keypair()
                sig = signer.sign(message)
            require(reader.verify(message, sig, pk), f'{name} fixture {i} did not verify')
            require(not reader.verify(message + b'!', sig, pk), f'{name} message binding')
            rows.append((message, sig, pk))
    lengths = {stack_bytes(pk, sig) for _, sig, pk in rows}
    require(len(lengths) == 1, f'{name} is not fixed-width on this panel')
    return rows, lengths.pop()


def check_weight(sqi, falcon, slh):
    # One independent one-input, one-output payment per authorization. The two
    # items are the entire modeled witness. No tapleaf script or control path.
    fixed = 4 * stripped_payment_bytes() + 2  # marker and flag are witness bytes
    require(fixed == 378, 'payment envelope changed')
    count = z3.Int('sqisigners')
    wire = count * sqi + (PANEL - count) * falcon
    weight = wire + PANEL * fixed
    cutoff = 39 * sqi + 25 * falcon
    require((cutoff, 38 * sqi + 26 * falcon) == (49879, 51142), 'Turn 1528 size mismatch')
    slh_weight = fixed + slh
    slh_count = (LIMIT - RESERVE) // slh_weight
    require(slh_count == 483, 'SLH comparison count changed')
    queries = {}

    def prove(label, *contradiction):
        solver = z3.Solver()
        solver.add(count >= 0, count <= PANEL, *contradiction)
        answer = solver.check()
        require(answer == z3.unsat, f'{label}: {answer}')
        queries[label] = str(answer)

    prove('qualifying_mix_below_39', wire < 50000, count < 39)
    prove('mix_at_or_above_39_misses_cutoff', count >= 39, wire >= 50000)
    prove('53_qualifying_panels_exceed_budget', wire < 50000, RESERVE + 53 * weight > LIMIT)
    # Even the 80-byte header alone rules out 54 panels at this exact mix.
    prove('54_cutoff_panels_fit_with_header', count == 39, 4 * 80 + 54 * weight <= LIMIT)
    prove('higher_slh_count_fits_reserve', RESERVE + (slh_count + 1) * slh_weight <= LIMIT)
    return {'authorization_B': cutoff, 'panel_WU': cutoff + PANEL * fixed,
            'SLH_payment_WU': slh_weight, 'SLH_checks': slh_count,
            'SQI_checks': 53 * 39, 'reserve_WU': RESERVE, 'z3': queries}


def timed(reader, rows, checks, offset):
    start = time.thread_time_ns()
    for i in range(checks):
        message, sig, pk = rows[(offset + i) % len(rows)]
        if not reader.verify(message, sig, pk):
            raise RuntimeError('positive timing fixture rejected')
    return time.thread_time_ns() - start


def benchmark(names, rows, checks):
    raw = {'sqi': [], 'slh': []}
    with oqs.Signature(names['sqi']) as sqi, oqs.Signature(names['slh']) as slh:
        readers = {'sqi': sqi, 'slh': slh}
        for key in readers:
            timed(readers[key], rows[key], len(rows[key]), 0)
        for pair in range(5):
            for key in (('sqi', 'slh') if pair % 2 == 0 else ('slh', 'sqi')):
                raw[key].append(timed(readers[key], rows[key], checks[key], pair))
    ratios = [a / b for a, b in zip(raw['sqi'], raw['slh'])]
    return {'thread_ns': raw, 'median_sqi_ms': statistics.median(raw['sqi']) / 1e6,
            'median_slh_ms': statistics.median(raw['slh']) / 1e6,
            'median_paired_ratio': statistics.median(ratios)}


def verify_releases():
    manifest = (RELEASES / 'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines()
    result = {}
    for version in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{version}.pdf'
        entries = [line for line in manifest if name in line.split('/')[-1] or name in line]
        require(len(entries) == 1, f'missing or duplicate checksum entry for {name}')
        hashes = re.findall(r'\b[0-9a-fA-F]{64}\b', entries[0])
        digest = hashlib.sha256((RELEASES / name).read_bytes()).hexdigest()
        require([h.lower() for h in hashes] == [digest], f'{name} checksum mismatch')
        result[name] = digest
    require(result['Sitoshi-PQ-BTC-v0.7.pdf'] == V07, 'public v0.7 pin changed')
    return result


def archive(result):
    original = DRAFT.read_bytes()
    prior = original.decode('utf-8')
    cpu = result['timing']
    weight = result['weight']
    section = f'''{MARKER}
== First-use payment bytes and verification work

Turns 1528 and 1533 independently measured 49,879 authorization bytes for 39 SQIsign-p324-3 and 25 Falcon-padded-512 payments with triplet-packed Falcon keys. Each wallet supplies its own signature. The 50,000-byte cutoff counts the authorization stacks. With one input and one 34-byte output script per payment, the model adds 94 stripped bytes and two witness serialization bytes per transaction. This gives {weight['panel_WU']:,} WU for the panel before block overhead. The model excludes tapleaf scripts and control paths.

Z3 checked all 65 signer counts. Every qualifying mix has at least 39 SQIsign payments, and 53 copies fit with 4,000 WU reserved for block overhead. At exactly 39 SQIsign payments per panel, 54 copies exceed the ceiling once the block header is included. The same envelope accommodates {weight['SLH_checks']} stock SLH-DSA-SHA2-128s payments with the reserve.

On the archival RunPod run, 2,067 SQIsign checks took a median {cpu['median_sqi_ms']:.3f} ms of thread CPU time. The 483 SLH-DSA checks took {cpu['median_slh_ms']:.3f} ms. The median paired ratio was {cpu['median_paired_ratio']:.2f} across five rounds on one pinned core. Each algorithm cycled through eight independently generated, preverified fixtures. The SQIsign time covers only that part of the mixed panel. Falcon decoding and verification, block parsing and script execution are additional work.

Turn 1530 measured a candidate SQIsign row of 77,870 WU under R6.27. Turn 1537 tested eight signatures per algorithm across four keys under R6.28. ML-DSA-44, Falcon-padded-512 and SLH-DSA rejected all 154,880, 42,624 and 502,784 single-bit mutations respectively. SQIsign accepted 30 of 12,800. All four rejected the structural controls on that panel. SQIsign remains unregistered.

For SIT-BIP-0501, R7.19.5 selects solo recovery by default and makes batch recovery an explicit opt-in. Its source check requires both a passing self-test and a TRNG or VM generation ID. The modeled VM generation ID that stayed fixed across restores exposed 12 of 12 owners in the reported test. At Turn 1538 the independent Red-Team recheck was still open. Public v0.7 remained the signed-off archive.
'''
    require(prior.count(MARKER) <= 1, 'duplicate archival section')
    present = MARKER in prior
    proposed = original if present else original + b'\n\n' + section.encode('utf-8')
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='.panel-work-', suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
    try:
        candidate.write_bytes(proposed)
        with tempfile.TemporaryDirectory() as tmp:
            pdf = Path(tmp) / 'draft-check.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(pdf)], cwd=ROOT, check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compilation failed')
        require(DRAFT.read_bytes() == original, 'archival draft changed during verification')
        if not present:
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'existing section compiled' if present else 'new section compiled and recorded'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--record', action='store_true')
    args = parser.parse_args()
    enabled = set(oqs.get_enabled_sig_mechanisms())
    slh = next((name for name in ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s') if name in enabled), None)
    require(slh is not None, 'pure SHA2-128s missing; available SLH mechanisms: ' + str(sorted(n for n in enabled if 'SLH' in n)))
    names = {'sqi': 'SQIsign-p324-3', 'slh': slh}
    require({*names.values(), 'Falcon-padded-512'} <= enabled, 'required signature mechanism unavailable')
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    rows, sizes = {}, {}
    for key, name in names.items():
        rows[key], sizes[key] = fixtures(name, 8)
    falcon, stock = fixtures('Falcon-padded-512', 1)
    _, sig, pk = falcon[0]
    require((len(pk), len(sig), stock) == (897, 666, 1570), 'padded Falcon framing changed')
    packed = stack_bytes(bytes(PACKED_FALCON_KEY), sig)
    weight = check_weight(sizes['sqi'], packed, sizes['slh'])
    result = {'algorithms': names, 'cpu': cpu, 'z3_version': z3.get_version_string(),
              'weight': weight, 'warm_keys_per_timed_algorithm': 8,
              'timing': benchmark(names, rows, {'sqi': weight['SQI_checks'], 'slh': weight['SLH_checks']}),
              'release_sha256': verify_releases()}
    if args.record:
        result['archive'] = archive(result)
    print(json.dumps({'status': 'PASS', **result}, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
