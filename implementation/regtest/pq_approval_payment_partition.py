"""Measure the cost of splitting a fixed payment workload across transactions."""
import argparse
from contextlib import ExitStack, contextmanager
import hashlib
import json
import os
from pathlib import Path
import platform
import random
import socket
import statistics
import struct
import subprocess
import tempfile
import time

import oqs


FALCON = 'Falcon-padded-512'
PROFILES = {'falcon': None, 'falcon_mldsa': 'ML-DSA-44', 'falcon_sqisign': 'SQIsign-p324-3'}
WIDTHS = (64, 8, 1)
PAYMENTS = 64
ROUNDS = 7
INPUT_SAT = 100_000
OUTPUT_SAT = 99_000


def sha(data):
    return hashlib.sha256(data).digest()


def txid(data):
    return sha(sha(data))[::-1].hex()


def u32(value):
    return struct.pack('<I', value)


def u64(value):
    return struct.pack('<Q', value)


def compact(value):
    if value < 253:
        return bytes([value])
    if value <= 65535:
        return b'\xfd' + struct.pack('<H', value)
    if value <= 0xffffffff:
        return b'\xfe' + u32(value)
    return b'\xff' + u64(value)


def field(data):
    return compact(len(data)) + data


def vector(items):
    return compact(len(items)) + b''.join(field(item) for item in items)


@contextmanager
def regtest():
    with tempfile.TemporaryDirectory(prefix='sitoshi-partition-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        node = subprocess.Popen(['bitcoind', *flags, '-listen=0', '-connect=0', '-disablewallet=1', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        try:
            def rpc(method, argument=None):
                command = ['bitcoin-cli', *flags, '-rpcwait', '-rpcwaittimeout=45']
                if argument is not None:
                    command.append('-stdin')
                command.append(method)
                result = subprocess.run(command, input=None if argument is None else argument + '\n', capture_output=True, text=True, timeout=60)
                if result.returncode:
                    raise RuntimeError(method + ' failed: ' + result.stderr.strip())
                return json.loads(result.stdout)
            assert rpc('getblockchaininfo')['chain'] == 'regtest'
            yield rpc
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def recipient(index, amount=OUTPUT_SAT):
    script = b'\x00\x14' + sha(b'partition/recipient/' + u32(index))[:20]
    return u64(amount) + field(script)


def funding(profile, index, local_key, group_key):
    # Each input commits to its own local key and the profile's shared key.
    policy = vector([profile.encode(), local_key, group_key])
    script = b'\x52\x20' + sha(policy)
    prevout = u64(INPUT_SAT) + field(script)
    outpoint = sha(b'partition/fixture/' + u32(index) + prevout) + u32(0)
    return outpoint, prevout


def digest(base, prevouts):
    return sha(b'Sitoshi/payment-partition/v1\x00' + field(base) + vector(prevouts))


def local_digest(root, position):
    return sha(b'local\x00' + root + u32(position))


def shared_digest(root):
    return sha(b'group\x00' + root)


def make_transaction(indices, funding_rows, local_signers, shared_signer, rpc):
    version, locktime = u32(2), u32(0)
    prevouts = [funding_rows[i][1] for i in indices]
    inputs = [funding_rows[i][0] + b'\x00' + u32(0xfffffffd) for i in indices]
    outputs = [recipient(i) for i in indices]
    prefix = compact(len(inputs)) + b''.join(inputs) + compact(len(outputs))
    body = prefix + b''.join(outputs)
    base = version + body + locktime
    root = digest(base, prevouts)
    changed_base = version + prefix + recipient(indices[0], OUTPUT_SAT - 1) + b''.join(outputs[1:]) + locktime
    changed_root = digest(changed_base, prevouts)
    witnesses = []
    for pos, index in enumerate(indices):
        signer, public_key = local_signers[index]
        witnesses.append([public_key, signer.sign(local_digest(root, pos))])
    if shared_signer:
        signer, public_key = shared_signer
        witnesses[0].extend([public_key, signer.sign(shared_digest(root))])
    raw = version + b'\x00\x01' + body + b''.join(vector(items) for items in witnesses) + locktime
    decoded = rpc('decoderawtransaction', raw.hex())
    assert decoded['txid'] == txid(base) and decoded['hash'] == txid(raw)
    assert decoded['size'] == len(raw) and decoded['weight'] == 3 * len(base) + len(raw)
    assert len(decoded['vin']) == len(indices) == len(decoded['vout'])
    received = [[bytes.fromhex(item) for item in vin['txinwitness']] for vin in decoded['vin']]
    assert received == witnesses
    checks = []
    for pos, index in enumerate(indices):
        key, signature = received[pos][:2]
        assert key == local_signers[index][1]
        checks.append((FALCON, local_digest(root, pos), signature, key))
    if shared_signer:
        key, signature = received[0][2:]
        assert key == shared_signer[1]
        checks.append((PROFILES[funding_rows.profile], shared_digest(root), signature, key))
    controls = [(checks[0], local_digest(changed_root, 0))]
    if shared_signer:
        controls.append((checks[-1], shared_digest(changed_root)))
    return decoded['weight'], len(raw), checks, controls


class FundingRows(list):
    def __init__(self, profile, local_signers, group_key):
        self.profile = profile
        super().__init__(funding(profile, i, key, group_key) for i, (_, key) in enumerate(local_signers))


def enroll(resources, algorithm):
    signer = resources.enter_context(oqs.Signature(algorithm))
    return signer, signer.generate_keypair()


def verify(checks, verifiers):
    for algorithm, message, signature, key in checks:
        if not verifiers[algorithm].verify(message, signature, key):
            raise ValueError('valid payment rejected by ' + algorithm)


def benchmark():
    if not __debug__:
        raise RuntimeError('verification requires enabled assertions')
    with regtest() as rpc, ExitStack() as resources:
        core = rpc('getnetworkinfo')['subversion']
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        assert os.sched_getaffinity(0) == {cpu}
        local = [enroll(resources, FALCON) for _ in range(PAYMENTS)]
        groups = {alg: enroll(resources, alg) for alg in PROFILES.values() if alg}
        verifiers = {alg: resources.enter_context(oqs.Signature(alg)) for alg in [FALCON, *groups]}
        cases, rows = {}, {}
        for profile, algorithm in PROFILES.items():
            group = groups.get(algorithm)
            funding_rows = FundingRows(profile, local, group[1] if group else b'')
            for width in WIDTHS:
                case = profile, width
                checks = []
                weight = wire = transactions = controls_checked = 0
                for start in range(0, PAYMENTS, width):
                    indices = range(start, start + width)
                    wu, size, batch, controls = make_transaction(indices, funding_rows, local, group, rpc)
                    transactions += 1
                    weight += wu
                    wire += size
                    checks.extend(batch)
                    if start == 0:
                        for (alg, _, sig, pk), changed in controls:
                            assert not verifiers[alg].verify(changed, sig, pk)
                            controls_checked += 1
                assert transactions * width == PAYMENTS
                assert len(checks) == PAYMENTS + (transactions if group else 0)
                verify(checks, verifiers)
                cases[case] = checks
                rows[case] = dict(profile=profile, inputs_per_tx=width, transactions=transactions, payout_sat=PAYMENTS * OUTPUT_SAT, fee_sat=PAYMENTS * (INPUT_SAT - OUTPUT_SAT), serialized_B=wire, serialized_WU=weight, local_checks=PAYMENTS, shared_checks=len(checks) - PAYMENTS, changed_payment_controls=controls_checked, cpu_ns=[])
        order_rng = random.Random(0x51032064)
        for _ in range(ROUNDS):
            order = list(cases)
            order_rng.shuffle(order)
            for case in order:
                start_ns = time.thread_time_ns()
                verify(cases[case], verifiers)
                rows[case]['cpu_ns'].append(time.thread_time_ns() - start_ns)
        for (profile, width), row in rows.items():
            solo = rows['falcon', width]
            unsplit = rows[profile, PAYMENTS]
            samples = row['cpu_ns']
            assert len(samples) == ROUNDS and min(samples) > 0
            row['median_verify_ms'] = statistics.median(samples) / 1e6
            row['delta_WU_vs_solo_same_width'] = row['serialized_WU'] - solo['serialized_WU']
            row['delta_WU_vs_unsplit_same_policy'] = row['serialized_WU'] - unsplit['serialized_WU']
            row['paired_median_delta_ms_vs_solo_same_width'] = statistics.median(a - b for a, b in zip(samples, solo['cpu_ns'])) / 1e6
        return dict(schema='sitoshi/payment-partition/1', status='passed', bitcoin_core=core, liboqs=oqs.oqs_version(), architecture=platform.machine(), pinned_cpu=cpu, source_sha256=sha(Path(__file__).read_bytes()).hex(), rounds=ROUNDS, rows=list(rows.values()), scope='Synthetic prevouts and experimental witness records. Within each policy, every partition spends the same outpoints to the same recipients. The three policies use different funding commitments. Each partition uses fresh signatures. Core decodes bytes and reports BIP141 weight. CPU covers warm Python calls and stock liboqs signature checks over prepared digests. Signing, serialization, digest generation, script execution, mempool acceptance and consensus pricing are outside the timing.')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path, required=True)
    output = parser.parse_args().output
    report = benchmark()
    encoded = json.dumps(report, indent=2, allow_nan=False) + '\n'
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=output.parent, delete=False) as tmp:
        temp_path = Path(tmp.name)
        try:
            tmp.write(encoded)
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            temp_path.unlink(missing_ok=True)
            raise
    try:
        assert json.loads(temp_path.read_text(encoding='utf-8')) == report
        os.replace(temp_path, output)
    finally:
        temp_path.unlink(missing_ok=True)
    print(json.dumps({'status': report['status'], 'bitcoin_core': report['bitcoin_core'], 'dataset': str(output), 'cells': [{k: row[k] for k in ('profile', 'transactions', 'serialized_WU', 'median_verify_ms', 'delta_WU_vs_solo_same_width')} for row in report['rows']]}))


if __name__ == '__main__':
    main()
