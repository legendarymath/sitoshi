"""Read paired signing traces from a Cortex-M target using PSP in Thread mode and MSP in Handler mode.

Run --self-test for the RunPod provider check. For a device run the reviewer supplies a plan JSON with board, firmware_sha256, algorithm, public_key_hex, nonce_hex, pairs, timer_hz, irq_name, psp_range and msp_range. Ranges are [low, high) byte addresses from the reviewed linker map. Use a fresh 32-byte reviewer nonce and an independently enrolled public test key. --messages PLAN prints the ordered challenges. --check PLAN TRACE reads a JSON array in that order. Each row has pair, mode, signature_hex, start_tick, end_tick, irq_ticks, min_psp and min_msp.

The board harness uses the same build, clock, probes and signer in both modes. Prime the signer before acquisition. Reset both stack observers for each call and bracket the signing call with one monotonic, wrap-extended hardware timer. Record entries of the selected interrupt in that bracket. Submit the raw capture and linker map separately so a reviewer can check tick conversion, stack observations, ordering, and board identity. Signature verification binds challenge, build label and trial identity. Physical provenance and telemetry require independent review.
"""
import argparse
import hashlib
import json
import secrets
import statistics
from pathlib import Path

import oqs


ALGORITHMS = {
    'Falcon-padded-512': (897, 666),
    'ML-DSA-44': (1312, 2420),
    'SLH_DSA_PURE_SHA2_128S': (32, 7856),
}
MODES = ('quiet', 'interrupt')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def integer(value, low, high, label):
    require(type(value) is int and low <= value <= high, label)
    return value


def hex_field(value, length, label):
    require(isinstance(value, str) and len(value) == 2 * length, label)
    raw = bytes.fromhex(value)
    require(raw.hex() == value, label + ' must use lowercase hex')
    return raw


def validate_plan(plan):
    require(plan['algorithm'] in ALGORITHMS, 'unsupported algorithm')
    for field in ('board', 'irq_name'):
        require(isinstance(plan[field], str) and bool(plan[field].strip()), field)
    hex_field(plan['nonce_hex'], 32, 'reviewer nonce')
    hex_field(plan['firmware_sha256'], 32, 'firmware digest')
    hex_field(plan['public_key_hex'], ALGORITHMS[plan['algorithm']][0], 'enrolled key')
    integer(plan['timer_hz'], 1, 2**32, 'timer frequency')
    integer(plan['pairs'], 2, 256, 'pair count')
    require(plan['pairs'] % 2 == 0, 'use an even pair count for balanced order')
    for field in ('psp_range', 'msp_range'):
        low, high = plan[field]
        integer(low, 0, 2**32 - 1, field)
        integer(high, low + 1, 2**32, field)
        require(low % 8 == high % 8 == 0, 'stack alignment')
    p_low, p_high = plan['psp_range']
    m_low, m_high = plan['msp_range']
    require(p_high <= m_low or m_high <= p_low, 'overlapping stack reservations')


def messages(plan):
    validate_plan(plan)
    encoded = json.dumps(plan, sort_keys=True, separators=(',', ':'), ensure_ascii=True, allow_nan=False).encode('ascii')
    domain = hashlib.sha256(b'Sitoshi board stack pair v1\x00' + encoded).digest()
    schedule = []
    for pair in range(plan['pairs']):
        order = MODES if (pair + domain[0]) % 2 == 0 else MODES[::-1]
        for mode in order:
            message = hashlib.sha256(domain + pair.to_bytes(2, 'big') + mode.encode('ascii')).digest()
            schedule.append({'pair': pair, 'mode': mode, 'message_hex': message.hex()})
    return schedule


def check(plan, rows):
    schedule = messages(plan)
    require(isinstance(rows, list) and len(rows) == len(schedule), 'incomplete trace')
    algorithm = plan['algorithm']
    key = bytes.fromhex(plan['public_key_hex'])
    ticks = {mode: [] for mode in MODES}
    stacks = {mode: {'psp': [], 'msp': []} for mode in MODES}
    previous_end = -1
    with oqs.Signature(algorithm) as verifier:
        for trial, row in zip(schedule, rows):
            mode = trial['mode']
            pair = integer(row['pair'], 0, plan['pairs'] - 1, 'pair index')
            require((pair, row['mode']) == (trial['pair'], mode), 'unexpected trial order')
            start = integer(row['start_tick'], previous_end + 1, 2**64 - 2, 'start tick')
            end = integer(row['end_tick'], start + 1, 2**64 - 1, 'end tick')
            previous_end = end
            events = row['irq_ticks']
            require(isinstance(events, list) and bool(events) == (mode == 'interrupt'), 'interrupt condition')
            last_event = start
            for event in events:
                last_event = integer(event, last_event + 1, end - 1, 'interrupt timestamp')
            for stack in ('psp', 'msp'):
                low, high = plan[stack + '_range']
                pointer = integer(row['min_' + stack], low + 1, high, stack + ' outside reservation or exhausted')
                require(pointer % 4 == 0, 'unaligned stack pointer')
                stacks[mode][stack].append(high - pointer)
            signature = hex_field(row['signature_hex'], ALGORITHMS[algorithm][1], 'signature')
            require(verifier.verify(bytes.fromhex(trial['message_hex']), signature, key), 'challenge signature')
            ticks[mode].append(end - start)
    deltas = [active - quiet for active, quiet in zip(ticks['interrupt'], ticks['quiet'])]
    return {
        'result': 'TRACE_VALID_PENDING_PHYSICAL_REVIEW', 'board': plan['board'],
        'firmware_sha256': plan['firmware_sha256'], 'algorithm': algorithm,
        'selected_interrupt': plan['irq_name'], 'pairs': plan['pairs'], 'timer_hz': plan['timer_hz'],
        'elapsed_ticks_by_pair': ticks, 'paired_interrupt_minus_quiet_ticks': deltas,
        'median_paired_delta_us': statistics.median(deltas) * 1_000_000 / plan['timer_hz'],
        'max_observed_stack_bytes': {mode: {stack: max(values) for stack, values in samples.items()} for mode, samples in stacks.items()},
        'scope': 'Observed per-stack use and elapsed signing time. Total live RAM, worst-case stack and leakage remain open.'}


def self_test():
    from copy import deepcopy
    passed = []
    for algorithm in ALGORITHMS:
        with oqs.Signature(algorithm) as signer:
            plan = {'board': 'synthetic', 'algorithm': algorithm, 'public_key_hex': signer.generate_keypair().hex(),
                    'nonce_hex': secrets.token_hex(32), 'firmware_sha256': 'ab' * 32, 'timer_hz': 1_000_000,
                    'pairs': 2, 'irq_name': 'fixture', 'psp_range': [4096, 8192], 'msp_range': [8192, 12288]}
            rows = []
            for i, trial in enumerate(messages(plan)):
                active = trial['mode'] == 'interrupt'
                start = 100 * i
                rows.append({'pair': trial['pair'], 'mode': trial['mode'], 'start_tick': start,
                             'end_tick': start + (25 if active else 20), 'irq_ticks': [start + 8] if active else [],
                             'min_psp': 8000, 'min_msp': 12000 if active else 12288,
                             'signature_hex': signer.sign(bytes.fromhex(trial['message_hex'])).hex()})
        report = check(plan, rows)
        require(report['paired_interrupt_minus_quiet_ticks'] == [5, 5], 'paired arithmetic')
        require(report['max_observed_stack_bytes'] == {'quiet': {'psp': 192, 'msp': 0}, 'interrupt': {'psp': 192, 'msp': 288}}, 'stack arithmetic')
        active = next(i for i, row in enumerate(rows) if row['mode'] == 'interrupt')
        bad = [(dict(plan, nonce_hex=hashlib.sha256(bytes.fromhex(plan['nonce_hex'])).hexdigest()), rows),
               (dict(plan, msp_range=[8000, 12288]), rows), (plan, rows[:-1]), (plan, rows[::-1])]
        for field, value in [('irq_ticks', []), ('irq_ticks', [rows[active]['end_tick']]), ('min_psp', 4096),
                             ('min_msp', 12292), ('signature_hex', rows[1 - active]['signature_hex'])]:
            altered = deepcopy(rows)
            altered[active][field] = value
            bad.append((plan, altered))
        for bad_plan, bad_rows in bad:
            try:
                check(bad_plan, bad_rows)
            except ValueError:
                continue
            raise RuntimeError('invalid fixture accepted')
        passed.append({'algorithm': algorithm, 'verified_test_signatures': len(rows), 'negative_controls': len(bad)})
    return {'result': 'PASS', 'providers': passed, 'physical_measurements': 0, 'timers_and_stack_samples': 'synthetic'}


def load_json(path):
    return json.loads(Path(path).read_text(encoding='utf-8'))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument('--self-test', action='store_true')
    action.add_argument('--messages', metavar='PLAN')
    action.add_argument('--check', nargs=2, metavar=('PLAN', 'TRACE'))
    args = parser.parse_args()
    if args.self_test:
        result = self_test()
    elif args.messages:
        result = messages(load_json(args.messages))
    else:
        result = check(*(load_json(path) for path in args.check))
    print(json.dumps(result, indent=2))
