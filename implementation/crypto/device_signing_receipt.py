"""Collect and replay PQ signing measurements made with a disposable benchmark key.

Run `selftest` on the Core pod. For a device trial, the reviewer first supplies
an independent 32-byte challenge in hex. `capture ALG CHALLENGE OUT ADAPTER ...`
invokes the local adapter once per request. Each invocation reads one JSON object
on stdin and writes one JSON object on stdout. The adapter uses the same resident
test key throughout. `replay CHALLENGE OUT` needs only the receipt and liboqs.

The `key` response is {public_key: hex, device: {board, firmware_sha256,
image_sha256, clock_hz, timer_hz, instrumentation}}. firmware_sha256 identifies
the source archive and image_sha256 the flashed binary. The instrumentation text
must describe the timer brackets, stack watermark, heap high-water counter and
which buffers/tasks are counted. The `sign` request contains a 32-byte `message`
in hex. Sign those bytes with the named pure algorithm and empty context. Return
{signature: hex, sign_ticks, stack_peak_bytes, heap_peak_bytes}. Reset or re-arm
memory tracking for each call. Zero heap is a valid measured value. Report an
unsupported trial separately if the instrumentation is unavailable.

Host round trips include adapter startup and transport. Device counters and board
identity are adapter reports. Signature replay establishes the key, algorithm and
signed challenge. Physical provenance requires separate review of the device run.
"""
import argparse
import hashlib
import json
import os
import platform
import statistics
import subprocess
import time
from pathlib import Path

import oqs


ALGORITHMS = {
    'ML-DSA-44': (1312, 2420, ('ML-DSA-44',)),
    'SLH-DSA-SHA2-128s': (32, 7856, ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s')),
    'Falcon-padded-512': (897, 666, ('Falcon-padded-512',)),
}
FORMAT = 'sitoshi-device-signing-v1'
ROUNDS = 5


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def raw(value, size):
    require(isinstance(value, str) and len(value) == 2 * size, 'wrong encoded length')
    result = bytes.fromhex(value)
    require(len(result) == size, 'wrong decoded length')
    return result


def count(value, minimum=0):
    require(type(value) is int and minimum <= value < 2**64, 'invalid counter')
    return value


def provider(algorithm):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    for name in ALGORITHMS[algorithm][2]:
        if name in enabled:
            return name
    raise RuntimeError('missing liboqs mechanism for ' + algorithm)


def message(algorithm, challenge, pk, index):
    fields = [FORMAT.encode(), algorithm.encode(), challenge, pk, index.to_bytes(4, 'big')]
    return hashlib.sha256(b''.join(len(x).to_bytes(4, 'big') + x for x in fields)).digest()


def device_info(info):
    require(isinstance(info, dict), 'missing device description')
    for field in ('board', 'instrumentation'):
        require(isinstance(info.get(field), str) and info[field].strip(), 'missing ' + field)
    for field in ('firmware_sha256', 'image_sha256'):
        raw(info[field], 32)
    for field in ('clock_hz', 'timer_hz'):
        count(info[field], 1)


def replay(receipt, expected_challenge):
    require(receipt['format'] == FORMAT, 'unknown receipt format')
    challenge = raw(receipt['challenge'], 32)
    require(challenge == expected_challenge, 'reviewer challenge mismatch')
    algorithm = receipt['algorithm']
    pk_size, sig_size, _ = ALGORITHMS[algorithm]
    pk = raw(receipt['public_key'], pk_size)
    scope = receipt['scope']
    require(scope in ('device-adapter', 'core-software-selftest'), 'unknown measurement scope')
    if scope == 'device-adapter':
        device_info(receipt['device'])
    else:
        require(receipt['device'] is None, 'software selftest cannot carry device metadata')
    require(isinstance(receipt['rows'], list) and len(receipt['rows']) == ROUNDS, 'incomplete trial')
    host_ns, ticks, stack, heap = [], [], [], []
    mechanism = provider(algorithm)
    with oqs.Signature(mechanism) as verifier:
        for i, row in enumerate(receipt['rows']):
            digest = message(algorithm, challenge, pk, i)
            sig = raw(row['signature'], sig_size)
            require(verifier.verify(digest, sig, pk), 'signature failed at sample ' + str(i))
            host_ns.append(count(row['host_ns'], 1))
            if scope == 'device-adapter':
                ticks.append(count(row['sign_ticks'], 1))
                stack.append(count(row['stack_peak_bytes'], 1))
                heap.append(count(row['heap_peak_bytes']))
    result = {'algorithm': algorithm, 'scope': scope, 'replay_provider': mechanism,
              'verified_signatures': len(host_ns), 'public_key_bytes': len(pk),
              'signature_bytes': sig_size, 'median_host_call_us': statistics.median(host_ns) / 1000}
    if ticks:
        result.update(board=receipt['device']['board'], image_sha256=receipt['device']['image_sha256'],
                      reported_median_device_sign_us=statistics.median(ticks) * 1e6 / receipt['device']['timer_hz'],
                      reported_max_stack_bytes=max(stack), reported_max_heap_bytes=max(heap))
    return result


def capture(algorithm, challenge, exchange, scope):
    def ask(op, **fields):
        return exchange(dict(op=op, algorithm=algorithm, **fields))

    key = ask('key')
    pk = raw(key['public_key'], ALGORITHMS[algorithm][0])
    info = key.get('device')
    if scope == 'device-adapter':
        device_info(info)
    receipt = dict(format=FORMAT, algorithm=algorithm, scope=scope, device=info,
                   challenge=challenge.hex(), public_key=pk.hex(), rows=[])
    for i in range(ROUNDS):
        digest = message(algorithm, challenge, pk, i).hex()
        start = time.perf_counter_ns()
        answer = ask('sign', message=digest)
        elapsed = time.perf_counter_ns() - start
        row = {'signature': answer['signature'], 'host_ns': elapsed}
        if scope == 'device-adapter':
            for field in ('sign_ticks', 'stack_peak_bytes', 'heap_peak_bytes'):
                row[field] = answer[field]
        receipt['rows'].append(row)
    return receipt


def adapter(command):
    def exchange(request):
        proc = subprocess.run(command, input=json.dumps(request), text=True, stdout=subprocess.PIPE,
                              check=True, timeout=180)
        return json.loads(proc.stdout)
    return exchange


def rejected(receipt, challenge):
    try:
        replay(receipt, challenge)
    except ValueError:
        return
    raise RuntimeError('negative control unexpectedly passed')


def selftest():
    results = []
    for algorithm in ALGORITHMS:
        challenge = os.urandom(32)
        with oqs.Signature(provider(algorithm)) as signer:
            pk = signer.generate_keypair()

            def software(request):
                if request['op'] == 'key':
                    return {'public_key': pk.hex()}
                return {'signature': signer.sign(bytes.fromhex(request['message'])).hex()}

            receipt = capture(algorithm, challenge, software, 'core-software-selftest')
        receipt = json.loads(json.dumps(receipt))
        result = replay(receipt, challenge)
        other = bytes([challenge[0] ^ 1]) + challenge[1:]
        rejected(receipt, other)
        rejected(dict(receipt, challenge=other.hex()), other)
        rejected(dict(receipt, rows=receipt['rows'][::-1]), challenge)
        rejected(dict(receipt, rows=receipt['rows'][:-1]), challenge)
        # Exercise device-counter conversion with a marked synthetic record. Its
        # counters are test inputs and must never appear in benchmark output.
        fake = dict(board='synthetic', instrumentation='synthetic unit test', clock_hz=48000000,
                    timer_hz=1000000, firmware_sha256='00' * 32, image_sha256='11' * 32)
        rows = [dict(row, sign_ticks=i + 1, stack_peak_bytes=32 + i, heap_peak_bytes=0)
                for i, row in enumerate(receipt['rows'])]
        simulated = dict(receipt, scope='device-adapter', device=fake, rows=rows)
        checked = replay(simulated, challenge)
        require(checked['reported_median_device_sign_us'] == 3 and checked['reported_max_stack_bytes'] == 36
                and checked['reported_max_heap_bytes'] == 0, 'counter conversion failed')
        rows[0]['sign_ticks'] = 0
        rejected(simulated, challenge)
        results.append(result)
    return {'selftest': results, 'host_arch': platform.machine(), 'physical_trials': 0,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    modes.add_parser('selftest')
    cap = modes.add_parser('capture')
    cap.add_argument('algorithm', choices=ALGORITHMS)
    cap.add_argument('challenge')
    cap.add_argument('output', type=Path)
    cap.add_argument('adapter', nargs='+')
    check = modes.add_parser('replay')
    check.add_argument('challenge')
    check.add_argument('input', type=Path)
    args = parser.parse_args()
    if args.mode == 'selftest':
        result = selftest()
    else:
        challenge = raw(args.challenge, 32)
        if args.mode == 'capture':
            receipt = capture(args.algorithm, challenge, adapter(args.adapter), 'device-adapter')
            payload = (json.dumps(receipt, sort_keys=True, separators=(',', ':')) + '\n').encode()
            result = replay(json.loads(payload), challenge)
            with args.output.open('xb') as output:
                output.write(payload)
        else:
            with args.input.open('rb') as source:
                payload = source.read(262145)
            require(len(payload) <= 262144, 'receipt exceeds size limit')
            result = replay(json.loads(payload), challenge)
        result['receipt_sha256'] = hashlib.sha256(payload).hexdigest()
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
