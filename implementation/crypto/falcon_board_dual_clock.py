"""Replay Falcon signatures and independently captured GPIO pulse widths.

challenge prints a workload to save before a board run. Submit each message in
order to the same signing key. The board transcript is a JSON array with one
object per message: index, start_cycle, end_cycle, signature_hex. The external
analyzer supplies a separate transition CSV with columns sample,level. Its
initial sampled level is zero. Record one active-high pulse around each signing
call. Send the signature over the transport after lowering the pin.

verify takes the saved workload, raw pinned public key, board transcript and
analyzer CSV, followed by core-counter Hz and analyzer sample Hz. Both clocks
must stay fixed for the capture. The replay assumes honest probes and pairs
pulses by acquisition order. Firmware, wiring and instrument settings require
independent review. A passing replay is timing evidence only.
"""
import argparse
import csv
import hashlib
import io
import json
import secrets
import statistics
from pathlib import Path

import oqs

ALG = 'Falcon-padded-512'
DOMAIN = b'Sitoshi/Falcon/board-clock/v1\x00'
COUNT = 64
MOD = 1 << 32
# Capture acceptance tolerances, not measured device characteristics.
CLOCK_PPM = 5000
BRACKET_CYCLES = 64
EDGE_SAMPLES = 2


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def uint(value, upper, reason):
    require(type(value) is int and 0 <= value < upper, reason)
    return value


def workload(nonce):
    require(len(nonce) == 32, 'challenge nonce')
    messages = [hashlib.sha256(DOMAIN + nonce + i.to_bytes(4, 'big')).hexdigest()
                for i in range(COUNT)]
    return {'nonce_hex': nonce.hex(), 'messages_hex': messages}


def pulse_widths(stream):
    data = csv.reader(stream)
    require(next(data, None) == ['sample', 'level'], 'CSV header')
    previous = -1
    rise = None
    widths = []
    total = 0
    for pos, fields in enumerate(data):
        require(len(fields) == 2, 'CSV row')
        sample, level = map(int, fields)
        require(sample > previous and level == pos % 2, 'edge ordering')
        previous = sample
        if level:
            rise = sample
        elif rise is not None:
            widths.append(sample - rise)
            rise = None
        total += 1
        require(total <= 1 + 2 * COUNT, 'pulse count')
    require(total == 1 + 2 * COUNT and rise is None, 'pulse count')
    return widths


def replay(plan, pk, rows, edges, cycle_hz, sample_hz):
    require(plan == workload(bytes.fromhex(plan['nonce_hex'])), 'workload identity')
    require(len(pk) == 897, 'public key length')
    require(type(rows) is list and len(rows) == COUNT, 'transcript count')
    require(type(cycle_hz) is int and type(sample_hz) is int and min(cycle_hz, sample_hz) > 0, 'clock rate')
    widths = pulse_widths(edges)
    cycles = []
    residual_ns = []
    with oqs.Signature(ALG) as verifier:
        for i, row in enumerate(rows):
            require(uint(row['index'], COUNT, 'challenge order') == i, 'challenge order')
            sig = bytes.fromhex(row['signature_hex'])
            msg = bytes.fromhex(plan['messages_hex'][i])
            require(len(sig) == 666 and verifier.verify(msg, sig, pk), 'signature')
            start = uint(row['start_cycle'], MOD, 'counter range')
            end = uint(row['end_cycle'], MOD, 'counter range')
            delta = (end - start) % MOD
            # All three quantities have units of cycles times sample Hz.
            external = widths[i] * cycle_hz
            internal = delta * sample_hz
            allowance = (external * CLOCK_PPM + 999999) // 1000000
            allowance += BRACKET_CYCLES * sample_hz + EDGE_SAMPLES * cycle_hz
            require(external + allowance < MOD * sample_hz, 'ambiguous counter duration')
            require(delta > 0 and external > allowance, 'insufficient resolution')
            require(abs(internal - external) <= allowance, 'clock disagreement')
            cycles.append(delta)
            residual_ns.append(abs(internal - external) * 10**9 / (cycle_hz * sample_hz))
    return {'algorithm': ALG, 'verified_signatures': len(cycles),
            'public_key_sha256': hashlib.sha256(pk).hexdigest(),
            'challenge_nonce': plan['nonce_hex'], 'counter_hz': cycle_hz,
            'analyzer_sample_hz': sample_hz, 'counter_cycles': cycles,
            'pulse_samples': widths, 'median_cycles': statistics.median(cycles),
            'median_external_ms': 1000 * statistics.median(widths) / sample_hz,
            'max_clock_residual_ns': max(residual_ns),
            'tolerance': {'clock_ppm': CLOCK_PPM, 'bracket_cycles': BRACKET_CYCLES,
                          'edge_samples': EDGE_SAMPLES}}


def edge_csv(widths):
    lines = ['sample,level', '0,0']
    tick = 100
    for width in widths:
        lines.extend([f'{tick},1', f'{tick + width},0'])
        tick += width + 100
    return '\n'.join(lines) + '\n'


def self_test():
    plan = workload(bytes(range(32)))
    widths = [10000 + 10 * i for i in range(COUNT)]
    rows = []
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        for i, msg in enumerate(plan['messages_hex']):
            start = MOD - 1000 if i % 2 else 200
            delta = widths[i] * 96 // 10
            sig = signer.sign(bytes.fromhex(msg))
            rows.append({'index': i, 'start_cycle': start, 'end_cycle': (start + delta) % MOD,
                         'signature_hex': sig.hex()})

    def check(records, durations, counter_hz=96000000):
        return replay(plan, pk, records, io.StringIO(edge_csv(durations)), counter_hz, 10000000)

    result = check(rows, widths)
    require(result['verified_signatures'] == COUNT and result['max_clock_residual_ns'] == 0, 'positive control')
    cases = [
        ('signature from another challenge', [dict(rows[0], signature_hex=rows[1]['signature_hex'])] + rows[1:], widths, 96000000, 'signature'),
        ('missing final pulse', rows, widths[:-1], 96000000, 'pulse count'),
        ('double-width first pulse', rows, [2 * widths[0]] + widths[1:], 96000000, 'clock disagreement'),
        ('tenfold clock-unit error', rows, widths, 9600000, 'clock disagreement'),
        ('full counter period', rows, [((MOD * 10 + 95) // 96)] + widths[1:], 96000000, 'ambiguous counter duration'),
        ('zero elapsed cycles', [dict(rows[0], end_cycle=rows[0]['start_cycle'])] + rows[1:], widths, 96000000, 'insufficient resolution')]
    for label, records, durations, hz, expected in cases:
        try:
            check(records, durations, hz)
        except ValueError as exc:
            require(str(exc) == expected, f'{label}: unexpected refusal {exc}')
        else:
            raise AssertionError(f'{label}: accepted')
    return {'mode': 'Core self-test, simulated clocks', 'real_signature_checks_in_positive_control': COUNT,
            'counter_crossings_in_positive_control': COUNT // 2, 'negative_controls': [c[0] for c in cases]}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    modes.add_parser('challenge')
    modes.add_parser('self-test')
    verify = modes.add_parser('verify')
    for name in ['plan', 'key', 'transcript', 'edges']:
        verify.add_argument(name, type=Path)
    for name in ['cycle_hz', 'sample_hz']:
        verify.add_argument(name, type=int)
    args = parser.parse_args()
    if args.mode == 'challenge':
        result = workload(secrets.token_bytes(32))
    elif args.mode == 'self-test':
        result = self_test()
    else:
        with args.edges.open(encoding='ascii', newline='') as edges:
            result = replay(json.loads(args.plan.read_text()), args.key.read_bytes(),
                            json.loads(args.transcript.read_text()), edges, args.cycle_hz, args.sample_hz)
        result['mode'] = 'submitted board transcript and external trace'
        result['evidence_sha256'] = {name: hashlib.sha256(getattr(args, name).read_bytes()).hexdigest()
                                     for name in ['plan', 'key', 'transcript', 'edges']}
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
