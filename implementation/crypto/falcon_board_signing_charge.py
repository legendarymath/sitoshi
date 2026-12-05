"""Paired whole-call charge screen for Falcon-padded-512 on a physical signer.

Before capture, place firmware.elf, flash.bin, A.pk and B.pk in a directory.
Use two distinct non-production test keypairs. Run `plan` and retain its stdout
as plan.json in that directory. Each printed pair specifies the chronological
key order and the exact message bytes (hex). Provision the selected key before
raising the GPIO gate. Keep clocks, supply, sampler settings and firmware fixed.

For chronological slot N, save NNN.sig (raw signature) and NNN.trace. The trace
is a sequence of packed records: little-endian uint16 ADC count, uint8 GPIO.
Record idle samples before and after one signing pulse. Use a calibrated linear
current channel with positive amperes/count. The analysis subtracts the mean
pre-trigger current, then integrates over the high samples. It measures excess
charge, including any contribution from a difference in signing duration.
A physical reviewer must independently check acquisition order, calibration,
firmware/readback provenance and the corresponding board receipt.
"""
import argparse
import hashlib
import json
import math
import secrets
import statistics
import tempfile
from pathlib import Path

import numpy as np
import oqs


ALG = 'Falcon-padded-512'
PAIRS = 128
DRAWS = 8191
SAMPLE = np.dtype([('adc', '<u2'), ('gate', 'u1')])
ARTIFACTS = ('firmware.elf', 'flash.bin', 'A.pk', 'B.pk')
DOMAIN = b'Sitoshi/Falcon-board-charge/v1\x00'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def encoded(obj):
    return json.dumps(obj, sort_keys=True, separators=(',', ':'), allow_nan=False).encode('ascii')


def artifact_hashes(root):
    result = {}
    for name in ARTIFACTS:
        path = root / name
        require(path.stat().st_size > 0, f'empty {name}')
        with path.open('rb') as source:
            result[name] = hashlib.file_digest(source, 'sha256').hexdigest()
    for name in ('A.pk', 'B.pk'):
        require((root / name).stat().st_size == 897, f'wrong width for {name}')
    require(result['A.pk'] != result['B.pk'], 'identical test keys')
    return result


def make_plan(root, nonce, hz, gain, rail):
    require(len(bytes.fromhex(nonce)) == 32, 'expected 32-byte session nonce')
    require(isinstance(hz, int) and hz > 0, 'invalid sampling rate')
    require(math.isfinite(gain) and gain > 0, 'invalid current calibration')
    require(isinstance(rail, int) and 2 <= rail <= 65535, 'invalid positive ADC rail')
    header = dict(version=1, nonce=nonce, sample_hz=hz, amperes_per_count=gain,
                  adc_max=rail, artifacts=artifact_hashes(root))
    seed = hashlib.sha256(DOMAIN + encoded(header)).digest()
    flips = hashlib.shake_256(b'order' + seed).digest(PAIRS)
    pairs = []
    for i, flip in enumerate(flips):
        message = hashlib.sha256(b'message' + seed + i.to_bytes(4, 'big')).hexdigest()
        pairs.append(dict(order='BA' if flip & 1 else 'AB', message_hex=message))
    return dict(header=header, pairs=pairs)


def charge(raw, h):
    require(len(raw) % SAMPLE.itemsize == 0, 'truncated ADC record')
    samples = np.frombuffer(raw, dtype=SAMPLE)
    adc, gate = samples['adc'], samples['gate']
    require(len(adc) >= 17 and np.all((adc > 0) & (adc < h['adc_max'])), 'empty, short or clipped trace')
    require(np.all(gate <= 1), 'nonbinary GPIO')
    high = np.flatnonzero(gate)
    require(len(high) > 0, 'missing signing pulse')
    start, stop = int(high[0]), int(high[-1]) + 1
    require(stop - start == len(high), 'multiple signing pulses')
    require(start >= 8 and len(adc) - stop >= 8, 'missing idle margin')
    counts = float(adc[start:stop].sum(dtype=np.int64)) - float(adc[:start].mean()) * len(high)
    value = counts * h['amperes_per_count'] * 1e6 / h['sample_hz']
    require(math.isfinite(value), 'nonfinite charge')
    return value


def summarize(diffs):
    # Random assignment within each pair permits a sign-flip test of the sharp
    # null. One prespecified scalar per trace avoids choosing a window post hoc.
    d = np.asarray(diffs, dtype=np.float64)
    require(d.shape == (PAIRS,) and np.isfinite(d).all(), 'invalid pair differences')
    observed = abs(float(d.sum()))
    rng = np.random.Generator(np.random.PCG64(62401))
    extreme = 0
    for offset in range(0, DRAWS, 256):
        n = min(256, DRAWS - offset)
        signs = 2 * rng.integers(0, 2, size=(n, PAIRS), dtype=np.int8) - 1
        extreme += int(np.count_nonzero(np.abs((signs * d).sum(axis=1)) >= observed))
    return dict(paired_mean_B_minus_A_uC=float(d.mean()), paired_median_B_minus_A_uC=float(np.median(d)),
                two_sided_randomization_p=(1 + extreme) / (1 + DRAWS), randomization_draws=DRAWS)


def analyze(root):
    submitted = json.loads((root / 'plan.json').read_text(encoding='utf-8'))
    h = submitted['header']
    plan = make_plan(root, h['nonce'], h['sample_hz'], h['amperes_per_count'], h['adc_max'])
    require(encoded(plan) == encoded(submitted), 'plan or pinned artifact mismatch')
    keys = {key: (root / f'{key}.pk').read_bytes() for key in 'AB'}
    transcript = hashlib.sha256(encoded(plan))
    charges = {'A': [], 'B': []}
    diffs = []
    with oqs.Signature(ALG) as verifier:
        for i, pair in enumerate(plan['pairs']):
            message = bytes.fromhex(pair['message_hex'])
            for j, key in enumerate(pair['order']):
                prefix = f'{2 * i + j:03d}'
                sig_path = root / f'{prefix}.sig'
                require(sig_path.stat().st_size == 666, f'{prefix}: signature width')
                sig = sig_path.read_bytes()
                require(verifier.verify(message, sig, keys[key]), f'{prefix}: signature or slot mismatch')
                trace = root / f'{prefix}.trace'
                require(0 < trace.stat().st_size <= 24_000_000, f'{prefix}: unsupported trace length')
                raw = trace.read_bytes()
                charges[key].append(charge(raw, h))
                transcript.update(hashlib.sha256(sig).digest())
                transcript.update(hashlib.sha256(raw).digest())
            diffs.append(charges['B'][-1] - charges['A'][-1])
    return dict(result='CAPTURE_ANALYZED', scope='whole-call charge for these two test keys',
                pairs=PAIRS, median_A_uC=statistics.median(charges['A']),
                median_B_uC=statistics.median(charges['B']), **summarize(diffs),
                firmware_sha256=h['artifacts']['firmware.elf'], flash_sha256=h['artifacts']['flash.bin'],
                transcript_sha256=transcript.hexdigest(), physical_provenance='requires independent review')


def expect_refusal(call, reason):
    try:
        call()
    except ValueError as exc:
        require(reason in str(exc), f'unexpected refusal: {exc}')
        return
    raise AssertionError(f'missing refusal: {reason}')


def self_test():
    with tempfile.TemporaryDirectory() as temp, oqs.Signature(ALG) as a, oqs.Signature(ALG) as b:
        root = Path(temp)
        (root / 'firmware.elf').write_bytes(b'synthetic ELF identity')
        (root / 'flash.bin').write_bytes(b'synthetic flash identity')
        signers = {'A': a, 'B': b}
        for key, signer in signers.items():
            (root / f'{key}.pk').write_bytes(signer.generate_keypair())
        plan = make_plan(root, '45' * 32, 1000000, 0.001, 4095)
        (root / 'plan.json').write_bytes(encoded(plan))
        for i, pair in enumerate(plan['pairs']):
            for j, key in enumerate(pair['order']):
                prefix = f'{2 * i + j:03d}'
                msg = bytes.fromhex(pair['message_hex'])
                (root / f'{prefix}.sig').write_bytes(signers[key].sign(msg))
                samples = np.zeros(32, dtype=SAMPLE)
                samples['adc'] = 100 + i
                samples['gate'][8:24] = 1
                samples['adc'][8:24] += 8 if key == 'B' else 4
                (root / f'{prefix}.trace').write_bytes(samples.tobytes())
        result = analyze(root)
        require(math.isclose(result['paired_mean_B_minus_A_uC'], 0.064), 'charge integration or pairing')
        require(result['two_sided_randomization_p'] < 0.01, 'positive control missed')
        require(summarize([0.0] * PAIRS)['two_sided_randomization_p'] == 1.0, 'null control failed')
        samples['gate'][15] = 0
        expect_refusal(lambda: charge(samples.tobytes(), plan['header']), 'multiple signing pulses')
        samples['adc'][5] = 4095
        expect_refusal(lambda: charge(samples.tobytes(), plan['header']), 'clipped trace')
        (root / '000.sig').write_bytes((root / '001.sig').read_bytes())
        expect_refusal(lambda: analyze(root), 'signature or slot mismatch')
        (root / 'flash.bin').write_bytes(b'different fixture image')
        expect_refusal(lambda: analyze(root), 'pinned artifact mismatch')
    return dict(result='HARNESS_PASS', provider=ALG, signature_source='native liboqs',
                current_source='synthetic controls', physical_measurements=0)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='command', required=True)
    commands.add_parser('self-test')
    p = commands.add_parser('plan')
    p.add_argument('directory', type=Path)
    p.add_argument('--sample-hz', type=int, required=True)
    p.add_argument('--amperes-per-count', type=float, required=True)
    p.add_argument('--adc-max', type=int, required=True)
    commands.add_parser('analyze').add_argument('directory', type=Path)
    args = parser.parse_args()
    if args.command == 'plan':
        result = make_plan(args.directory, secrets.token_hex(32), args.sample_hz, args.amperes_per_count, args.adc_max)
    elif args.command == 'analyze':
        result = analyze(args.directory)
    else:
        result = self_test()
    print(json.dumps(result, sort_keys=True, allow_nan=False))


if __name__ == '__main__':
    main()
