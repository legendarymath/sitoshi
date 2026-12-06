"""Measure transaction-local key redisclosure in weight-limited, single-wallet sweeps.

Each transaction pays the same destination the full value of its synthetic inputs.
Witness item 0 is a stock signature. Item 1 is 00 || public key on first use or
01 || CompactSize(first input index) on reuse. The signed research digest binds
all outpoints, their amounts and key commitments, the output, and the input index.
This is a serialization experiment modeling SIT-BIP-0002 transaction-local scope.
Core decodes the bytes offline. It does not enforce this experimental spend rule.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import socket
import struct
import subprocess
import tempfile
import time
import urllib.request
from contextlib import ExitStack, contextmanager

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/pq_sweep_key_order_disclosure_weight.json'
SCHEMES = ('Falcon-padded-512', 'ML-DSA-44', 'OV-Ip-pkc', 'OV-Is-pkc')
CAP = 400_000
N = 512
KEYS = 8
AMOUNT = 10_000
DEST = b'\x51\x20' + hashlib.sha256(b'Sitoshi sweep recipient').digest()
VERSION = struct.pack('<I', 2)
LOCK = bytes(4)
DOMAIN = b'Sitoshi/sweep-order/fixture/v1\x00'


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def core_id(raw):
    return sha(sha(raw))[::-1].hex()


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    for prefix, fmt, limit in ((253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)):
        if 0 <= n < limit:
            return bytes([prefix]) + struct.pack(fmt, n)
    raise ValueError('CompactSize out of range')


def item(data):
    return compact(len(data)) + data


def item_size(n):
    return len(compact(n)) + n


def tx_input(i):
    txhash = sha(DOMAIN + b'prevout' + struct.pack('<I', i))
    return txhash + bytes(4) + b'\x00' + b'\xff' * 4


def output(n):
    return b'\x01' + struct.pack('<Q', n * AMOUNT) + item(DEST)


def stripped_size(n):
    return len(VERSION) + len(compact(n)) + 41 * n + len(output(n)) + len(LOCK)


def partition(order, owners, pk_len, sig_len, cap):
    groups = []
    pos = 0
    while pos < len(order):
        first = {}
        witness_size = 2
        count = 0
        while pos + count < len(order):
            owner = owners[order[pos + count]]
            token_len = 1 + (len(compact(first[owner])) if owner in first else pk_len)
            row_size = 1 + item_size(sig_len) + item_size(token_len)
            weight = 4 * stripped_size(count + 1) + witness_size + row_size
            if weight > cap:
                break
            first.setdefault(owner, count)
            witness_size += row_size
            count += 1
        check(count > 0, 'a single input exceeds the panel cap')
        groups.append((order[pos:pos + count], 4 * stripped_size(count) + witness_size))
        pos += count
    return groups


@contextmanager
def core():
    exe = shutil.which('bitcoind')
    check(exe, 'bitcoind must be on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-key-order-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [exe, '-regtest', '-datadir=' + datadir, '-server=1', '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-listenonion=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-rpcport=' + str(port)]
        log = Path(datadir) / 'console.log'
        cookie = Path(datadir) / 'regtest' / '.cookie'
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        def rpc(method, params=()):
            payload = json.dumps({'jsonrpc': '1.0', 'id': 'sweep', 'method': method, 'params': params}).encode()
            token = base64.b64encode(cookie.read_bytes().strip()).decode()
            request = urllib.request.Request('http://127.0.0.1:' + str(port), data=payload, headers={'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
            with opener.open(request, timeout=45) as response:
                body = json.load(response)
            check(body['error'] is None, str(body['error']))
            return body['result']
        with log.open('wb') as stream:
            process = subprocess.Popen(args, stdout=stream, stderr=subprocess.STDOUT)
            try:
                deadline = time.monotonic() + 45
                while True:
                    if process.poll() is not None:
                        raise RuntimeError(log.read_text(errors='replace')[-2000:])
                    try:
                        chain = rpc('getblockchaininfo')['chain']
                        break
                    except OSError:
                        if time.monotonic() >= deadline:
                            raise
                        time.sleep(0.1)
                check(chain == 'regtest', 'unexpected chain')
                yield rpc
            finally:
                if process.poll() is None:
                    process.terminate()
                try:
                    process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def payment_digest(context, index):
    return sha(DOMAIN + b'input' + context + struct.pack('<I', index))


def signed_tx(ids, owners, keys, scheme):
    inputs = b''.join(tx_input(i) for i in ids)
    body = compact(len(ids)) + inputs + output(len(ids))
    stripped = VERSION + body + LOCK
    prevouts = b''.join(struct.pack('<Q', AMOUNT) + keys[owners[i]][2] for i in ids)
    context = sha(DOMAIN + item(scheme.encode()) + stripped + prevouts)
    first = {}
    witnesses = bytearray()
    for index, i in enumerate(ids):
        owner = owners[i]
        signer, pk, _ = keys[owner]
        sig = signer.sign(payment_digest(context, index))
        token = b'\x01' + compact(first[owner]) if owner in first else b'\x00' + pk
        first.setdefault(owner, index)
        witnesses.extend(b'\x02' + item(sig) + item(token))
    return stripped, VERSION + b'\x00\x01' + body + witnesses + LOCK, context


def check_decoded(rpc, verifier, ids, owners, keys, stripped, raw, context, planned, negative):
    tx = rpc('decoderawtransaction', [raw.hex(), True])
    weight = 3 * len(stripped) + len(raw)
    check(weight == planned == tx['weight'] and weight <= CAP, 'weight disagreement')
    check(tx['size'] == len(raw) and tx['vsize'] == (weight + 3) // 4, 'size disagreement')
    check(tx['txid'] == core_id(stripped) and tx['hash'] == core_id(raw), 'transaction ID disagreement')
    check(len(tx['vin']) == len(ids) and len(tx['vout']) == 1, 'input or output count')
    out = tx['vout'][0]
    check(out['scriptPubKey']['hex'] == DEST.hex() and round(out['value'] * 100_000_000) == AMOUNT * len(ids), 'destination or amount')
    disclosures = {}
    expected_keys = {}
    ref_tokens = {}
    disclosed_bytes = 0
    for j, (i, vin) in enumerate(zip(ids, tx['vin'], strict=True)):
        check(vin['txid'] == tx_input(i)[:32][::-1].hex() and vin['vout'] == 0, 'outpoint mismatch')
        sig, token = (bytes.fromhex(x) for x in vin['txinwitness'])
        expected = keys[owners[i]][2]
        if token[:1] == b'\x00':
            pk = token[1:]
            check(expected not in expected_keys and sha(pk) == expected, 'invalid disclosure')
            disclosures[j] = pk
            expected_keys[expected] = j
            ref_tokens[b'\x01' + compact(j)] = j
            disclosed_bytes += len(pk)
        else:
            target = ref_tokens.get(token)
            check(target is not None and expected_keys.get(expected) == target, 'invalid local reference')
            pk = disclosures[target]
        digest = payment_digest(context, j)
        check(verifier.verify(digest, sig, pk), 'stock verification failed')
        if negative and j == 0:
            check(not verifier.verify(sha(digest), sig, pk), 'changed digest accepted')
    return {'inputs': len(ids), 'wire_bytes': len(raw), 'weight_wu': weight, 'key_disclosures': len(disclosures), 'public_key_bytes': disclosed_bytes, 'txid': tx['txid'], 'wtxid': tx['hash']}


def panel(rpc, verifier, keys, scheme, owners, order, sig_len):
    check(sorted(order) == list(range(N)), 'workload changed')
    groups = partition(order, owners, len(keys[0][1]), sig_len, CAP)
    rows = []
    for number, (ids, weight) in enumerate(groups):
        stripped, raw, context = signed_tx(ids, owners, keys, scheme)
        rows.append(check_decoded(rpc, verifier, ids, owners, keys, stripped, raw, context, weight, number == 0))
    totals = {key: sum(row[key] for row in rows) for key in ('inputs', 'wire_bytes', 'weight_wu', 'key_disclosures', 'public_key_bytes')}
    distinct = len(set(owners))
    check(totals['inputs'] == N and totals['key_disclosures'] >= distinct, 'accounting mismatch')
    totals.update(transactions=len(rows), distinct_keys=distinct, repeated_disclosures=totals['key_disclosures'] - distinct, key_references=N - totals['key_disclosures'], destination_sat=N * AMOUNT)
    return {'totals': totals, 'transactions': rows}


def run_scheme(rpc, scheme):
    order = list(range(N))
    mixed = [i % KEYS for i in order]
    with ExitStack() as stack:
        verifier = stack.enter_context(oqs.Signature(scheme))
        keys = []
        for _ in range(KEYS):
            signer = stack.enter_context(oqs.Signature(scheme))
            pk = signer.generate_keypair()
            keys.append((signer, pk, sha(pk)))
        check(len({k[2] for k in keys}) == KEYS and len({len(k[1]) for k in keys}) == 1, 'key fixture invalid')
        sig_len = len(keys[0][0].sign(DOMAIN))
        panels = {}
        for name, owners, sequence in [('single_key', [0] * N, order), ('interleaved', mixed, order), ('grouped', mixed, sorted(order, key=mixed.__getitem__))]:
            panels[name] = panel(rpc, verifier, keys, scheme, owners, sequence, sig_len)
    left, right = (panels[name]['totals'] for name in ('interleaved', 'grouped'))
    delta = {k: left[k] - right[k] for k in ('transactions', 'wire_bytes', 'weight_wu', 'repeated_disclosures', 'public_key_bytes')}
    return {'public_key_bytes': len(keys[0][1]), 'signature_bytes': sig_len, 'key_commitments': [k[2].hex() for k in keys], 'panels': panels, 'interleaved_minus_grouped': delta}


def main():
    check(compact(252) == b'\xfc' and compact(253) == b'\xfd\xfd\x00', 'CompactSize boundary')
    two = [0, 1]
    together = partition(two, [0, 0], 32, 64, CAP)[0][1]
    check(len(partition(two, [0, 0], 32, 64, together)) == 1 and len(partition(two, [0, 0], 32, 64, together - 1)) == 2, 'exact partition boundary')
    with core() as rpc:
        version = rpc('getnetworkinfo')['subversion']
        results = {scheme: run_scheme(rpc, scheme) for scheme in SCHEMES}
    baseline = results[SCHEMES[0]]['panels']
    for result in results.values():
        result['wire_bytes_minus_falcon'] = {name: p['totals']['wire_bytes'] - baseline[name]['totals']['wire_bytes'] for name, p in result['panels'].items()}
    record = {'status': 'PASS', 'bitcoin_core': version, 'liboqs': oqs.oqs_version(), 'platform': platform.platform(), 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'transaction_weight_cap_wu': CAP, 'inputs_per_panel': N, 'input_value_sat': AMOUNT, 'scope': 'Synthetic zero-fee sweeps into one destination. Each panel greedily fills consecutive inputs in its prescribed order. Byte totals include every complete transaction. The cap applies to BIP141 serialized weight. Consensus work floors, script execution, mempool admission, network headers, wallet privacy and signing latency are outside the measurement.', 'schemes': results}
    payload = (json.dumps(record, sort_keys=True, indent=2) + '\n').encode()
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as tmp:
        tmp.write(payload)
        name = tmp.name
    try:
        os.replace(name, DATASET)
    finally:
        Path(name).unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': sha(payload).hex(), 'by_scheme': {s: {'interleaved_minus_grouped': r['interleaved_minus_grouped'], 'wire_bytes_minus_falcon': r['wire_bytes_minus_falcon']} for s, r in results.items()}}, sort_keys=True))


if __name__ == '__main__':
    main()
