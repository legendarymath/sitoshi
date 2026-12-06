"""Measure the joint first-disclosure block and one-erasure relay budgets.

Run from the repo root. The receiver knows the ordered funding outputs, suite
IDs, payment templates and a parity record before receiving signatures. Only
one public key is absent. Every full public key still goes into the block.
The OP_3 carriers are research fixtures. Core validates the block and its
witness commitment. The separately implemented payment check uses liboqs.
"""
import argparse
import base64
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from contextlib import contextmanager, ExitStack
from decimal import Decimal
from pathlib import Path

N = 256
LIMIT = 50_000
BLOCK = 4_000_000
VALUE = 100_000
DATA = Path('benchmarks/pq_one_missing_key_first_spend_block.json')
MAYO = 'MAYO-2'
CONTROLS = ('Falcon-padded-512', 'ML-DSA-44')


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(data):
    return hashlib.sha256(data).digest()


def txid(raw):
    return sha(sha(raw))[::-1].hex()


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + struct.pack('<I', n)


def field(data):
    return cs(len(data)) + data


def script_for(commitment):
    return b'\x53\x20' + commitment


def key_id(suite, pk):
    return sha(b'Sitoshi/first-spend-key/v1\0' + field(suite.encode()) + field(pk))


PAYOUT = b'\x00\x20' + sha(b'\x51')
HEADER = b'P' + cs(N)


def transaction(parent, index, outputs, items):
    version = struct.pack('<I', 2)
    lock = bytes(4)
    prevout = bytes.fromhex(parent)[::-1] + struct.pack('<I', index)
    vin = b'\x01' + prevout + b'\x00' + bytes.fromhex('ffffffff')
    vout = cs(len(outputs)) + b''.join(struct.pack('<Q', amount) + field(script) for amount, script in outputs)
    base = version + vin + vout + lock
    witness = cs(len(items)) + b''.join(map(field, items))
    full = version + b'\x00\x01' + vin + vout + witness + lock
    return base, full


def payment(parent, index, items):
    return transaction(parent, index, [(VALUE - 1000, PAYOUT)], items)


def digest(base, commitment):
    return sha(b'Sitoshi/first-spend-payment/v1\0' + struct.pack('<Q', VALUE) + field(script_for(commitment)) + base)


def weight(base, full):
    return 3 * len(base) + len(full)


@contextmanager
def node(directory):
    exe = shutil.which('bitcoind')
    check(exe, 'bitcoind is required on PATH')
    with socket.socket() as probe:
        probe.bind(('127.0.0.1', 0))
        port = probe.getsockname()[1]
    cookie = Path(directory) / 'regtest' / '.cookie'
    url = f'http://127.0.0.1:{port}/'
    def rpc(method, *args):
        auth = base64.b64encode(cookie.read_bytes().strip()).decode()
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': args}).encode()
        req = urllib.request.Request(url, body, {'Content-Type': 'application/json', 'Authorization': 'Basic ' + auth})
        try:
            with urllib.request.urlopen(req, timeout=180) as response:
                answer = json.load(response, parse_float=Decimal)
        except urllib.error.HTTPError as error:
            raise RuntimeError(f'{method}: {error.read(2048).decode()}') from error
        check(answer['error'] is None, (method, answer['error']))
        return answer['result']
    proc = subprocess.Popen([exe, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-listenonion=0', '-discover=0', '-printtoconsole=0', '-daemon=0', f'-datadir={directory}', f'-rpcport={port}'])
    try:
        deadline = time.monotonic() + 45
        while True:
            check(proc.poll() is None, 'isolated bitcoind exited during startup')
            try:
                if rpc('getblockchaininfo')['chain'] == 'regtest':
                    break
            except (OSError, RuntimeError):
                pass
            check(time.monotonic() < deadline, 'regtest startup timed out')
            time.sleep(0.2)
        yield rpc
    finally:
        if proc.poll() is None:
            try:
                rpc('stop')
            except (OSError, RuntimeError):
                proc.terminate()
            try:
                proc.wait(timeout=30)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def sign_new(oqs, suite, message_for_key):
    with oqs.Signature(suite) as signer:
        pk = signer.generate_keypair()
        msg = message_for_key(pk)
        sig = signer.sign(msg)
        check(signer.verify(msg, sig, pk), f'{suite} fresh authorization')
        return pk, sig


def profiles(oqs):
    enabled = oqs.get_enabled_sig_mechanisms()
    matches = []
    for name in sorted(enabled):
        if 'qruov' in name.lower():
            with oqs.Signature(name) as verifier:
                info = verifier.details
                if (info['length_public_key'], info['length_signature']) == (23641, 157):
                    matches.append(name)
    check(matches, 'Turn 2278 QRUOV encoding unavailable')
    qr = 'QRUOV-1q127L3' if 'QRUOV-1q127L3' in matches else matches[0]
    measured = {}
    for suite in (qr, MAYO, *CONTROLS):
        pk, sig = sign_new(oqs, suite, lambda key: sha(b'sizing control' + key))
        base, full = payment('00' * 32, 0, [pk, sig])
        measured[suite] = {'pk_B': len(pk), 'sig_B': len(sig), 'payment_WU': weight(base, full), 'stripped_B': len(base), 'full_B': len(full)}
    return qr, measured


def row(q, a, b, overhead):
    counts = [(q, a), (N - q, b)]
    used = [profile for count, profile in counts if count]
    frame = len(HEADER) + sum(count * p['sig_B'] for count, p in counts)
    longest = max(p['pk_B'] for p in used)
    block = overhead + sum(count * p['payment_WU'] for count, p in counts)
    # One broadcast prefix XOR. With all other keys, the receiver can
    # reconstruct min(prefix, missing_key_length) bytes of whichever key is lost.
    p = min(longest, max(0, frame + 64 + longest - LIMIT))
    online = frame + 64 + longest - p
    return {'q': q, 'block_WU': block, 'frame_B': frame, 'prefix_B': p, 'one_miss_without_parity_B': frame + 64 + longest, 'worst_online_B': online, 'prior_record_B': p + 32 if p else 0, 'all_key_payload_B': sum(count * profile['pk_B'] for count, profile in counts), 'joint_fit': block <= BLOCK and online <= LIMIT}


def select(rows):
    fits = [r for r in rows if r['joint_fit']]
    if fits:
        return min(fits, key=lambda r: (r['prior_record_B'], r['worst_online_B'], r['block_WU'], r['q']))
    legal = [r for r in rows if r['block_WU'] <= BLOCK]
    check(legal, 'no allocation can be mined in the measured fixture')
    return min(legal, key=lambda r: (r['worst_online_B'], r['prior_record_B'], r['block_WU'], r['q']))


def mature_output(rpc, height):
    block = rpc('getblock', rpc('getblockhash', height), 2)
    cb = block['tx'][0]
    out = next(x for x in cb['vout'] if x['scriptPubKey']['hex'] == PAYOUT.hex())
    return cb['txid'], out['n'], int(out['value'] * 100_000_000)


def recover_all(oqs, suites, keys, signatures, ids, messages, funding, chosen):
    p = chosen['prefix_B']
    # The cohort binds the order and keys to this funding transaction.
    cohort = sha(b'Sitoshi/prefix-cohort/v1\0' + bytes.fromhex(funding)[::-1] + cs(N) + b''.join(ids))
    words = [int.from_bytes(k[:p], 'little') for k in keys]
    left, right = [0], [0] * (N + 1)
    for w in words:
        left.append(left[-1] ^ w)
    for i in reversed(range(N)):
        right[i] = right[i + 1] ^ words[i]
    record = cohort + left[-1].to_bytes(p, 'little') if p else b''
    wire = HEADER + b''.join(signatures)
    check(len(wire) == chosen['frame_B'] and len(record) == chosen['prior_record_B'], 'frame or parity sizing')
    if p:
        check(record[:32] == cohort, 'parity cohort mismatch')
    parity = int.from_bytes(record[32:], 'little')
    cursor = len(HEADER)
    groups = {}
    with ExitStack() as resources:
        verifiers = {s: resources.enter_context(oqs.Signature(s)) for s in sorted(set(suites))}
        for i, suite in enumerate(suites):
            verifier = verifiers[suite]
            size = verifier.details['length_public_key']
            end = cursor + verifier.details['length_signature']
            sig = wire[cursor:end]
            cursor = end
            request = cohort + ids[i]
            # Only the sender reads the missing key here to form its reply.
            reply = keys[i][p:]
            known_xor = left[i] ^ right[i + 1]
            prefix = (parity ^ known_xor).to_bytes(p, 'little')[:size]
            recovered = prefix + reply
            check(key_id(suite, recovered) == request[32:], f'key commitment at {i}')
            check(verifier.verify(messages[i], sig, recovered), f'recovered authorization at {i}')
            online = len(wire) + len(request) + len(reply)
            stats = groups.setdefault(suite, {'recoveries': 0, 'online_B': online, 'reply_B': len(reply), 'other_cached_keys_B': chosen['all_key_payload_B'] - size})
            check(online == stats['online_B'], 'fixed-width inconsistency')
            stats['recoveries'] += 1
    check(cursor == len(wire), 'relay decoder did not exhaust packet')
    return {'groups': groups, 'cohort_id': cohort.hex(), 'frame_sha256': sha(wire).hex(), 'prior_record_sha256': sha(record).hex(), 'prior_record_B': len(record)}


def run():
    import oqs
    qr, measured = profiles(oqs)
    with tempfile.TemporaryDirectory(prefix='sitoshi-parity-core-') as temp, node(temp) as rpc:
        address = rpc('decodescript', PAYOUT.hex())['address']
        rpc('generatetoaddress', 101, address)
        parent, vout, amount = mature_output(rpc, 1)
        _, pilot = transaction(parent, vout, [(amount - 1000, PAYOUT)], [b'\x51'])
        pilot_hash = rpc('generateblock', address, [pilot.hex()])['hash']
        cb_wu = rpc('getblock', pilot_hash, 2)['tx'][0]['weight']
        overhead = 4 * (80 + len(cs(N + 1))) + cb_wu
        rows = [row(q, measured[qr], measured[MAYO], overhead) for q in range(N + 1)]
        chosen = select(rows)
        suites = [qr] * chosen['q'] + [MAYO] * (N - chosen['q'])
        keys, secrets, ids = [], [], []
        # Funding commits to the public keys before the payment outpoints exist.
        with ExitStack() as resources:
            signers = {s: resources.enter_context(oqs.Signature(s)) for s in set(suites)}
            for s in suites:
                signer = signers[s]
                key = signer.generate_keypair()
                keys.append(key)
                secrets.append(signer.export_secret_key())
                ids.append(key_id(s, key))
        check(len(set(ids)) == N and len(set(keys)) == N, 'expected independent keys')
        parent, vout, amount = mature_output(rpc, 2)
        outputs = [(VALUE, script_for(c)) for c in ids] + [(amount - N * VALUE - 1000, PAYOUT)]
        base, full = transaction(parent, vout, outputs, [b'\x51'])
        funding = txid(base)
        funding_block = rpc('generateblock', address, [full.hex()])['hash']
        check(rpc('getblock', funding_block, 1)['tx'][1:] == [funding], 'funding transaction identity')
        signatures, messages, raw, txids = [], [], [], []
        for i, s in enumerate(suites):
            base, _ = payment(funding, i, [])
            msg = digest(base, ids[i])
            with oqs.Signature(s, secret_key=secrets[i]) as signer:
                sig = signer.sign(msg)
            stripped, signed = payment(funding, i, [keys[i], sig])
            check(stripped == base and weight(stripped, signed) == measured[s]['payment_WU'], 'live payment weight')
            signatures.append(sig)
            messages.append(msg)
            raw.append(signed.hex())
            txids.append(txid(stripped))
        secrets.clear()
        erasures = recover_all(oqs, suites, keys, signatures, ids, messages, funding, chosen)
        mined = rpc('generateblock', address, raw)['hash']
        block = rpc('getblock', mined, 1)
        check(block['tx'][1:] == txids and block['weight'] == chosen['block_WU'], 'Core payment identities or block weight')
        controls = {s: row(0, measured[s], measured[s], overhead) for s in (qr, MAYO, *CONTROLS)}
        return {'schema': 1, 'scope': 'One funding transaction and 256 one-input/one-output spends. Receiver already knows cohort, suite order, amounts, destinations and transaction templates. Online bytes are application payload. Prior parity, cached public keys and the separate funding block are reported separately. Stock Core treats OP_3 as a future witness version. PQ authorization uses a fixture-specific digest. Serialized WU excludes any proposed algorithm CPU charge.', 'qr_suite': qr, 'liboqs': str(oqs.oqs_version()), 'core_version': rpc('getnetworkinfo')['version'], 'profiles': measured, 'coinbase_WU': cb_wu, 'rows': rows, 'homogeneous_controls': controls, 'chosen': chosen, 'receipt': erasures, 'funding_txid': funding, 'funding_block_WU': rpc('getblock', funding_block, 1)['weight'], 'mined_block': mined, 'mined_transactions': block['nTx'], 'mined_weight_WU': block['weight']}


def replay(data):
    qr = data['qr_suite']
    profiles = data['profiles']
    overhead = 4 * (80 + len(cs(N + 1))) + data['coinbase_WU']
    for name, profile in profiles.items():
        base, full = payment('00' * 32, 0, [bytes(profile['pk_B']), bytes(profile['sig_B'])])
        check((len(base), len(full), weight(base, full)) == (profile['stripped_B'], profile['full_B'], profile['payment_WU']), f'{name} witness framing')
        check(data['homogeneous_controls'][name] == row(0, profile, profile, overhead), f'{name} homogeneous control')
    rows = [row(q, profiles[qr], profiles[MAYO], overhead) for q in range(N + 1)]
    check(rows == data['rows'], 'allocation replay')
    best = select(rows)
    check(data['chosen'] == best, 'selection replay')
    for r in rows:
        if r['joint_fit'] and r['prefix_B']:
            check(r['one_miss_without_parity_B'] - (r['prefix_B'] - 1) > LIMIT, 'a shorter prefix fits')
    check(data['mined_transactions'] == N + 1 and data['mined_weight_WU'] == best['block_WU'] <= BLOCK, 'mined block receipt')
    rec = data['receipt']
    counts = {qr: best['q'], MAYO: N - best['q']}
    check(set(rec['groups']) == {s for s, n in counts.items() if n}, 'recovery suite set')
    for s, g in rec['groups'].items():
        size = profiles[s]['pk_B']
        suffix = max(0, size - best['prefix_B'])
        check(g == {'recoveries': counts[s], 'online_B': best['frame_B'] + 64 + suffix, 'reply_B': suffix, 'other_cached_keys_B': best['all_key_payload_B'] - size}, f'{s} erasure receipt')
    check(rec['prior_record_B'] == best['prior_record_B'] and max(g['online_B'] for g in rec['groups'].values()) == best['worst_online_B'], 'transfer totals')
    return {'jointly_fitting_allocations': sum(r['joint_fit'] for r in rows), 'chosen': best, 'recovered': sum(g['recoveries'] for g in rec['groups'].values()), 'mined_block': data['mined_block']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        result = replay(json.loads(DATA.read_text()))
    else:
        data = run()
        result = replay(data)
        DATA.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False, encoding='utf-8') as dest:
            path = Path(dest.name)
            try:
                json.dump(data, dest, indent=2, sort_keys=True)
                dest.write('\n')
                dest.flush()
                os.fsync(dest.fileno())
            except BaseException:
                path.unlink(missing_ok=True)
                raise
        try:
            check(replay(json.loads(path.read_text())) == result, 'persisted receipt')
            os.replace(path, DATA)
        finally:
            path.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'mode': 'arithmetic_replay' if args.replay else 'live_core_and_liboqs', 'dataset': str(DATA), **result}, sort_keys=True))


if __name__ == '__main__':
    main()
