"""Collect and independently replay a historical Falcon-padded-512 board trial.

Commands: selftest | capture ADAPTER RECEIPT | replay RECEIPT
ADAPTER is an executable taking one JSON request on stdin per invocation and
returning one JSON object on stdout. Each invocation must reopen the same rig.
Use a dedicated test slot. The adapter owns the transport and power controller.

info -> board, firmware_sha256, stack_method, heap_method, clock_method.
enroll -> public_key (hex). Create or select the dedicated persistent test key.
power_cycle -> evidence (hex of the rig's raw power-controller event record).
sign(message hex) -> signature (hex), sign_ns, stack_capacity_bytes,
stack_peak_bytes, heap_peak_bytes. Reset both watermarks before each measured
operation. Time the firmware signing call through production of the signature.
Measure stack use on its signing task and live heap allocated for that call.
A zero heap peak needs allocation instrumentation or a linker-enforced heapless
build. Static buffers, other tasks and transport are outside these RAM metrics.
Archive the firmware, instrumentation description and rig log with the receipt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

import oqs

ALG = 'Falcon-padded-512'
SCHEMA = 'sitoshi/falcon-board-reboot/1'
PHASES = ('before-power-cycle', 'after-power-cycle', 'warm-repeat')
INFO = ('board', 'firmware_sha256', 'stack_method', 'heap_method', 'clock_method')
MEASURES = ('sign_ns', 'stack_capacity_bytes', 'stack_peak_bytes', 'heap_peak_bytes')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def binary(value, size=None):
    require(isinstance(value, str), 'expected hex text')
    raw = bytes.fromhex(value)
    require(raw and raw.hex() == value, 'expected nonempty canonical hex')
    require(size is None or len(raw) == size, 'wrong byte length')
    return raw


def message(run, key, phase, challenge):
    # Fixed-width hashes and nonces, with a single phase byte.
    domain = b'Sitoshi/Falcon-padded-512/board-reboot/v1\x00'
    return hashlib.sha256(domain + run + hashlib.sha256(key).digest()
                          + bytes([PHASES.index(phase)]) + challenge).digest()


def capture(call, source):
    info = call({'op': 'info'})
    key = binary(call({'op': 'enroll'})['public_key'], 897)
    run = os.urandom(32)
    trial = {'schema': SCHEMA, 'algorithm': ALG, 'source': source,
             'info': {k: info[k] for k in INFO}, 'run': run.hex(),
             'public_key': key.hex(), 'rows': []}
    for phase in PHASES:
        if phase == 'after-power-cycle':
            trial['power_record'] = call({'op': 'power_cycle'})['evidence']
        challenge = os.urandom(32)
        msg = message(run, key, phase, challenge)
        start = time.perf_counter_ns()
        response = call({'op': 'sign', 'message': msg.hex()})
        elapsed = time.perf_counter_ns() - start
        row = {'phase': phase, 'challenge': challenge.hex(),
               'signature': response['signature'], 'adapter_round_trip_ns': elapsed}
        if source == 'board-adapter':
            row.update({k: response[k] for k in MEASURES})
        trial['rows'].append(row)
    return trial


def replay(trial):
    require(trial['schema'] == SCHEMA and trial['algorithm'] == ALG, 'wrong profile')
    source = trial['source']
    require(source in ('board-adapter', 'host-selftest'), 'unknown source')
    info = trial['info']
    require(all(isinstance(info[k], str) and info[k].strip() for k in INFO), 'missing provenance')
    if source == 'board-adapter':
        binary(info['firmware_sha256'], 32)
    power_record = binary(trial['power_record'])
    key = binary(trial['public_key'], 897)
    run = binary(trial['run'], 32)
    rows = trial['rows']
    require([r['phase'] for r in rows] == list(PHASES), 'wrong phase order')
    require(len({r['challenge'] for r in rows}) == len(PHASES), 'repeated challenge')
    metrics = []
    with oqs.Signature(ALG) as verifier:
        for row in rows:
            msg = message(run, key, row['phase'], binary(row['challenge'], 32))
            sig = binary(row['signature'], 666)
            require(verifier.verify(msg, sig, key), 'signature mismatch')
            elapsed = row['adapter_round_trip_ns']
            require(type(elapsed) is int and elapsed > 0, 'invalid round-trip time')
            if source == 'board-adapter':
                require(all(type(row[k]) is int for k in MEASURES), 'noninteger board measurement')
                require(0 < row['stack_peak_bytes'] <= row['stack_capacity_bytes'], 'invalid stack watermark')
                require(row['heap_peak_bytes'] >= 0 and row['sign_ns'] > 0, 'invalid heap or time')
                metrics.append({k: row[k] for k in ('phase', *MEASURES, 'adapter_round_trip_ns')})
    return {'source': source, 'algorithm': ALG, 'verified_signatures': len(rows),
            'public_key_sha256': hashlib.sha256(key).hexdigest(),
            'power_record_sha256': hashlib.sha256(power_record).hexdigest(),
            'adapter_reported_measurements': metrics}


def selftest():
    # A reopened host provider exercises key continuity and transcript parsing.
    # Device measurements are deliberately absent from this path.
    with oqs.Signature(ALG) as generator:
        public = generator.generate_keypair()
        secret = generator.export_secret_key()
    def host(req):
        if req['op'] == 'info':
            return dict.fromkeys(INFO, 'host-selftest')
        if req['op'] == 'enroll':
            return {'public_key': public.hex()}
        if req['op'] == 'power_cycle':
            return {'evidence': b'host provider reopened'.hex()}
        require(req['op'] == 'sign', 'unsupported operation')
        with oqs.Signature(ALG, secret_key=secret) as signer:
            return {'signature': signer.sign(binary(req['message'], 32)).hex()}
    trial = capture(host, 'host-selftest')
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / 'trial.json'
        path.write_text(json.dumps(trial), encoding='utf-8')
        result = replay(json.loads(path.read_text(encoding='utf-8')))
    require(not result['adapter_reported_measurements'], 'host classified as hardware')
    trial['rows'][1]['signature'] = trial['rows'][0]['signature']
    try:
        replay(trial)
    except ValueError as error:
        require(str(error) == 'signature mismatch', 'wrong replay refusal')
    else:
        raise ValueError('accepted a signature from a different phase')
    result['cross_phase_receipt_refused'] = True
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest='cmd', required=True)
    commands.add_parser('selftest')
    collect = commands.add_parser('capture')
    collect.add_argument('adapter')
    collect.add_argument('receipt', type=Path)
    check = commands.add_parser('replay')
    check.add_argument('receipt', type=Path)
    args = parser.parse_args()
    if args.cmd == 'selftest':
        result = selftest()
    elif args.cmd == 'replay':
        result = replay(json.loads(args.receipt.read_text(encoding='utf-8')))
    else:
        require(not args.receipt.exists(), 'choose a new receipt path')
        def call(request):
            reply = subprocess.run([args.adapter], input=json.dumps(request), text=True,
                                   capture_output=True, timeout=180, check=True)
            return json.loads(reply.stdout)
        trial = capture(call, 'board-adapter')
        result = replay(trial)
        with args.receipt.open('x', encoding='utf-8') as output:
            json.dump(trial, output, sort_keys=True)
            output.write('\n')
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
