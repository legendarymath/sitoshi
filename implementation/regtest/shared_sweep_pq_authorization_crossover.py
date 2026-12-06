"""Measure shared PQ authorization on signed regtest sweeps. Run from any directory."""
import base64
import hashlib
import io
import json
import os
import platform
import random
import shutil
import socket
import statistics
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

import oqs

SCHEMES = ('MAYO-2', 'Falcon-padded-512', 'ML-DSA-44')
WIDTHS = (1, 4, 5, 16, 64)
MODES = ('per_input', 'shared')
DOMAIN = b'Sitoshi/shared-sweep/bench/v1\x00'
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks/shared_sweep_pq_authorization_crossover.json'


def check(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    for prefix, size in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * size):
            return bytes([prefix]) + n.to_bytes(size, 'little')
    raise ValueError('CompactSize overflow')


def field(data):
    return compact(len(data)) + data


def take(reader, n):
    data = reader.read(n)
    check(len(data) == n, 'short transaction')
    return data


def count(reader):
    n = take(reader, 1)[0]
    if n < 253:
        return n
    raw = take(reader, {253: 2, 254: 4, 255: 8}[n])
    value = int.from_bytes(raw, 'little')
    check(compact(value) == bytes([n]) + raw, 'noncanonical CompactSize')
    return value


def split_tx(raw):
    r = io.BytesIO(raw)
    take(r, 4)
    check(take(r, 2) == b'\x00\x01', 'expected witness transaction')
    n = count(r)
    check(1 <= n <= max(WIDTHS), 'fixture input count')
    for _ in range(n):
        take(r, 36)
        take(r, count(r))
        take(r, 4)
    for _ in range(count(r)):
        take(r, 8)
        take(r, count(r))
    prefix = raw[:r.tell()]
    stacks = [[take(r, count(r)) for _ in range(count(r))] for _ in range(n)]
    locktime = take(r, 4)
    check(not r.read(1), 'trailing transaction bytes')
    return prefix, stacks, locktime


def join_tx(prefix, stacks, locktime):
    return prefix + b''.join(compact(len(s)) + b''.join(map(field, s)) for s in stacks) + locktime


@contextmanager
def core():
    binary = shutil.which('bitcoind')
    check(binary, 'bitcoind missing on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-shared-sweep-') as temp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(temp) / 'regtest/.cookie'
        proc = subprocess.Popen([binary, '-regtest', '-datadir=' + temp, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-fallbackfee=0.0001', '-rpcbind=127.0.0.1', '-rpcport=' + str(port), '-printtoconsole=0'], stdout=subprocess.DEVNULL)

        def rpc(method, *params, wallet=False):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            url = 'http://127.0.0.1:' + str(port) + ('/wallet/sweep' if wallet else '/')
            body = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
            request = Request(url, data=body, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(request, timeout=30) as response:
                    reply = json.load(response)
            except HTTPError as exc:
                raise RuntimeError(method + ': ' + exc.read().decode()[:800]) from exc
            check(reply.get('error') is None, str(reply.get('error')))
            return reply['result']

        try:
            deadline = time.monotonic() + 40
            while True:
                check(proc.poll() is None, 'private bitcoind exited during startup')
                try:
                    rpc('getblockchaininfo')
                    break
                except (FileNotFoundError, URLError, RuntimeError, OSError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                    proc.wait(timeout=10)
                except Exception:
                    proc.terminate()
                    try:
                        proc.wait(timeout=5)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def controls(rpc):
    rpc('createwallet', 'sweep')
    def wallet(method, *args):
        return rpc(method, *args, wallet=True)
    def address():
        return wallet('getnewaddress', '', 'bech32m')
    miner = address()
    rpc('generatetoaddress', 101, miner)
    deposits = [address() for _ in range(max(WIDTHS))]
    check(len(set(deposits)) == len(deposits), 'duplicate deposit address')
    txid = wallet('sendmany', '', dict.fromkeys(deposits, 0.01))
    rpc('generatetoaddress', 1, miner)
    funding = rpc('decoderawtransaction', wallet('gettransaction', txid)['hex'])
    outputs = {o['scriptPubKey'].get('address'): o for o in funding['vout']}
    dest = address()
    for n in WIDTHS:
        selected = [outputs[a] for a in deposits[:n]]
        inputs = [{'txid': txid, 'vout': o['n']} for o in selected]
        prevouts = bytearray()
        for o in selected:
            script = bytes.fromhex(o['scriptPubKey']['hex'])
            sats = int(Decimal(str(o['value'])) * 100000000)
            check(sats == 1000000 and len(script) == 34 and script[:2] == b'\x51\x20', 'deposit fixture')
            prevouts.extend(struct.pack('<Q', sats) + field(script))
        send_sats = n * 1000000 - (200 + 110 * n)
        unsigned = rpc('createrawtransaction', inputs, [{dest: format(Decimal(send_sats).scaleb(-8), '.8f')}])
        signed = wallet('signrawtransactionwithwallet', unsigned)
        check(signed['complete'], 'wallet failed to sign control')
        check(rpc('testmempoolaccept', [signed['hex']])[0]['allowed'], 'control payment policy failure')
        raw = bytes.fromhex(signed['hex'])
        decoded = rpc('decoderawtransaction', signed['hex'])
        check([(i['txid'], i['vout']) for i in decoded['vin']] == [(txid, o['n']) for o in selected], 'spent-output order')
        prefix, stacks, locktime = split_tx(raw)
        check(all(len(s) == 1 and len(s[0]) == 64 for s in stacks), 'expected default-sighash key-path controls')
        check(join_tx(prefix, stacks, locktime) == raw, 'control round trip')
        yield n, raw, bytes(prevouts), decoded


def profile(scheme, mode):
    return bytes([SCHEMES.index(scheme) + 1, MODES.index(mode) + 1])


def digests(base, prevouts, commitment, tag, n, mode):
    root = sha(DOMAIN + tag + commitment + field(base) + field(prevouts))
    if mode == 'shared':
        return [root]
    return [sha(root + struct.pack('<I', i)) for i in range(n)]


def encode(base, prevouts, pk, alg, scheme, mode):
    prefix, stacks, locktime = split_tx(base)
    tag = profile(scheme, mode)
    msgs = digests(base, prevouts, sha(pk), tag, len(stacks), mode)
    stacks[0].extend([tag, pk])
    for i, msg in enumerate(msgs):
        stacks[i].append(alg.sign(msg))
    return join_tx(prefix, stacks, locktime)


def verify(wire, prevouts, commitment, alg, scheme, mode):
    prefix, stacks, locktime = split_tx(wire)
    tag = profile(scheme, mode)
    if len(stacks[0]) != 4 or stacks[0][1] != tag:
        return False
    if any(len(s) != (2 if mode == 'per_input' else 1) for s in stacks[1:]):
        return False
    if any(len(s[0]) != 64 for s in stacks):
        return False
    pk = stacks[0][2]
    if sha(pk) != commitment:
        return False
    base = join_tx(prefix, [[s[0]] for s in stacks], locktime)
    msgs = digests(base, prevouts, commitment, tag, len(stacks), mode)
    return all(alg.verify(msg, stacks[i][-1], pk) for i, msg in enumerate(msgs))


def measure(rpc, control, scheme, key_id, alg, pk, rng):
    n, base, prevouts, decoded = control
    commit = sha(pk)
    frames = {}
    rows = {}
    bad_prevouts = bytes([prevouts[0] ^ 1]) + prevouts[1:]
    for mode in MODES:
        wire = encode(base, prevouts, pk, alg, scheme, mode)
        frames[mode] = wire
        check(verify(wire, prevouts, commit, alg, scheme, mode), 'positive PQ replay')
        check(not verify(wire, bad_prevouts, commit, alg, scheme, mode), 'spent amount binding')
        other = 'shared' if mode == 'per_input' else 'per_input'
        check(not verify(wire, prevouts, commit, alg, scheme, other), 'layout selector binding')
        info = rpc('decoderawtransaction', wire.hex())
        extra = len(wire) - len(base)
        check(info['txid'] == decoded['txid'] and info['hash'] != decoded['hash'], 'witness-only serialization')
        check(info['weight'] == decoded['weight'] + extra and info['size'] == len(wire), 'independent Core weight')
        rows[mode] = {'inputs': n, 'scheme': scheme, 'key_trial': key_id, 'mode': mode, 'pq_checks': n if mode == 'per_input' else 1, 'control_txid': info['txid'], 'fixture_wtxid': info['hash'], 'control_wu': decoded['weight'], 'serialized_bytes': len(wire), 'wire_wu': info['weight'], 'added_witness_bytes': extra, 'pq_replay_thread_ns': []}
    for _ in range(9):
        order = list(MODES)
        rng.shuffle(order)
        for mode in order:
            start = time.thread_time_ns()
            ok = verify(frames[mode], prevouts, commit, alg, scheme, mode)
            elapsed = time.thread_time_ns() - start
            check(ok, 'timed replay failed')
            rows[mode]['pq_replay_thread_ns'].append(elapsed)
    for row in rows.values():
        row['median_pq_replay_thread_ns'] = statistics.median(row['pq_replay_thread_ns'])
    return list(rows.values())


def main():
    rows = []
    rng = random.Random(1031421)
    with core() as rpc:
        version = rpc('getnetworkinfo')['subversion']
        payments = list(controls(rpc))
        cpu = min(os.sched_getaffinity(0))
        os.sched_setaffinity(0, {cpu})
        for key_id in range(3):
            order = list(SCHEMES)
            rng.shuffle(order)
            for scheme in order:
                with oqs.Signature(scheme) as alg:
                    pk = alg.generate_keypair()
                    for payment in payments:
                        rows.extend(measure(rpc, payment, scheme, key_id, alg, pk, rng))
    panel = []
    for mode in MODES:
        for n in WIDTHS:
            group = {s: [r for r in rows if (r['mode'], r['inputs'], r['scheme']) == (mode, n, s)] for s in SCHEMES}
            check(all(len(v) == 3 for v in group.values()), 'missing measurement')
            wu = {}
            for scheme, trials in group.items():
                weights = {r['wire_wu'] for r in trials}
                check(len(weights) == 1, 'fixed-size scheme varied on identical payment')
                wu[scheme] = weights.pop()
            panel.append({'mode': mode, 'inputs': n, 'wire_wu': wu, 'mayo_minus_falcon_wu': wu[SCHEMES[0]] - wu[SCHEMES[1]], 'median_pq_replay_us': {s: statistics.median(r['median_pq_replay_thread_ns'] for r in trials) / 1000 for s, trials in group.items()}})
    scope = 'The unmodified node policy-checked the signed Taproot controls and decoded each augmented serialization. One research key is disclosed per transaction. Its digest is supplied independently to the replay verifier. The control deposits contain ordinary P2TR keys. Replay timing includes parsing, transcript hashing and liboqs PQ checks. Core script execution, Schnorr checks, IBD, consensus charges and hardware signing are outside that timer. The two-byte profile and transcript are benchmark conventions, not the R8 specification.'
    data = {'status': 'PASS', 'scope': scope, 'core': version, 'liboqs': oqs.oqs_version(), 'machine': platform.machine(), 'logical_cpu': cpu, 'timing_clock': 'thread_time_ns', 'timing_order_seed': 1031421, 'panel': panel, 'rows': rows}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        pending = Path(out.name)
        try:
            json.dump(data, out, indent=2, allow_nan=False)
            out.write('\n')
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    os.replace(pending, DATASET)
    print(json.dumps({'status': 'PASS', 'dataset': DATASET.name, 'panel': panel}, allow_nan=False))


if __name__ == '__main__':
    main()
