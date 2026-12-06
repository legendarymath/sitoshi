"""Measure literal SLH signature capacity on a disposable Bitcoin Core regtest chain.

The private fixture funds witness-v2 outputs containing 32-byte SLH public keys.
Stock Core treats these programs as opaque. liboqs checks the fixture signatures.
One sweep input carries one signature and the sweep has one ordinary wallet output.
"""
import argparse
import base64
import hashlib
import json
import os
import platform
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from urllib import error, request

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'slh128s_distinct_witness_block_capacity.json'
ALG = 'SLH_DSA_PURE_SHA2_128S'
N = 496
LIMIT = 4_000_000
OLD, NEW = 6721, 7859
DEPOSIT, FEE = 80_000, 10_000
DOMAIN = b'Sitoshi/private-regtest/SLH-capacity/v1\x00'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def field(data):
    return compact(len(data)) + data


def tx(prevouts, outputs, witnesses=None):
    ins = b''.join(bytes.fromhex(h)[::-1] + struct.pack('<I', v) + b'\x00' + b'\xff'*4 for h, v in prevouts)
    outs = b''.join(struct.pack('<Q', amount) + field(script) for amount, script in outputs)
    body = compact(len(prevouts)) + ins + compact(len(outputs)) + outs
    if witnesses is not None:
        require(len(witnesses) == len(prevouts), 'witness count')
        body = b'\x00\x01' + body + b''.join(b'\x01' + field(sig) for sig in witnesses)
    return struct.pack('<I', 2) + body + bytes(4)


def make_key(_):
    import oqs
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        return pk, signer.export_secret_key()


def sign(job):
    import oqs
    sk, digest = job
    with oqs.Signature(ALG, secret_key=sk) as signer:
        return signer.sign(digest)


def check_signatures(keys, digests, signatures):
    import oqs
    for items in (keys, digests, signatures):
        require(len(items) == len(set(items)) == N, 'records must be distinct')
    with oqs.Signature(ALG) as verifier:
        for pk, digest, sig in zip(keys, digests, signatures, strict=True):
            require(len(pk) == 32 and len(sig) == 7856, 'signature profile')
            require(verifier.verify(digest, sig, pk), 'stock verification failed')
            other = bytes([digest[0] ^ 1]) + digest[1:]
            require(not verifier.verify(other, sig, pk), 'changed digest verified')


class Node:
    def __init__(self, directory):
        self.directory = Path(directory)
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            self.port = probe.getsockname()[1]
        binary = shutil.which('bitcoind')
        require(binary, 'bitcoind missing from PATH')
        self.proc = subprocess.Popen([binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-listenonion=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-rpcport=' + str(self.port), '-datadir=' + directory], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)

    def call(self, method, *params, wallet=False):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes().strip()
        auth = 'Basic ' + base64.b64encode(cookie).decode()
        url = 'http://127.0.0.1:' + str(self.port) + ('/wallet/capacity' if wallet else '/')
        data = json.dumps({'id': 1, 'method': method, 'params': list(params)}).encode()
        req = request.Request(url, data, {'Authorization': auth, 'Content-Type': 'application/json'})
        try:
            with request.urlopen(req, timeout=120) as response:
                reply = json.load(response)
        except error.HTTPError as exc:
            raise RuntimeError(method + ' ' + exc.read(2048).decode(errors='replace')) from exc
        require(reply.get('error') is None, str(reply.get('error')))
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            if self.proc.poll() is not None:
                raise RuntimeError('private bitcoind exited during startup')
            try:
                require(self.call('getblockchaininfo')['chain'] == 'regtest', 'wrong chain')
                return
            except (FileNotFoundError, error.URLError, RuntimeError):
                time.sleep(0.2)
        raise RuntimeError('private bitcoind startup timed out')

    def close(self):
        if self.proc.poll() is None:
            self.proc.terminate()
            try:
                self.proc.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.proc.kill()
                self.proc.wait()


def measure(node):
    import oqs
    require(ALG in oqs.get_enabled_sig_mechanisms(), ALG + ' unavailable')
    core = node.call('getnetworkinfo')['subversion']
    node.call('createwallet', 'capacity')
    address = node.call('getnewaddress', '', 'bech32', wallet=True)
    payout = bytes.fromhex(node.call('getaddressinfo', address, wallet=True)['scriptPubKey'])
    chain = node.call('generatetoaddress', 101, address)
    coinbase = node.call('getblock', chain[0], 2)['tx'][0]
    coin = next(v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == payout.hex())
    from decimal import Decimal
    balance = int(Decimal(str(coin['value'])) * 100_000_000)
    workers = min(8, len(os.sched_getaffinity(0)))
    with ProcessPoolExecutor(max_workers=workers) as pool:
        pairs = list(pool.map(make_key, range(N), chunksize=2))
        keys = [pk for pk, _ in pairs]
        deposits = [(DEPOSIT, b'\x52\x20' + pk) for pk in keys]
        change = balance - N * DEPOSIT - FEE
        require(change > 0, 'coinbase balance')
        funding = tx([(coinbase['txid'], coin['n'])], deposits + [(change, payout)])
        signed = node.call('signrawtransactionwithwallet', funding.hex(), wallet=True)
        require(signed['complete'], 'funding signature')
        funding_hash = node.call('generateblock', address, [signed['hex']])['hash']
        funding_ids = node.call('getblock', funding_hash, 1)['tx']
        require(len(funding_ids) == 2, 'unexpected funding block')
        funding_id = funding_ids[1]
        prevouts = [(funding_id, i) for i in range(N)]
        outputs = [(N * DEPOSIT - FEE, payout)]
        stripped = tx(prevouts, outputs)
        template_hash = sha(stripped)
        digests = [sha(DOMAIN + template_hash + struct.pack('<IQ', i, DEPOSIT) + pk) for i, pk in enumerate(keys)]
        signatures = list(pool.map(sign, [(sk, d) for (_, sk), d in zip(pairs, digests, strict=True)], chunksize=2))
    check_signatures(keys, digests, signatures)
    full = tx(prevouts, outputs, signatures)
    result_hash = node.call('generateblock', address, [full.hex()])['hash']
    block = node.call('getblock', result_hash, 1)
    require(len(block['tx']) == 2, 'unexpected sweep block')
    cbid, sweepid = block['tx']
    cb = node.call('getrawtransaction', cbid, True, result_hash)
    require(any(o['scriptPubKey']['hex'].startswith('6a24aa21a9ed') for o in cb['vout']), 'missing witness commitment')
    mined = bytes.fromhex(node.call('getrawtransaction', sweepid, False, result_hash))
    require(mined == full, 'mined witness differs from signed fixture')
    require(sha(sha(stripped))[::-1].hex() == sweepid, 'stripped transaction hash')
    overhead = 4 * (80 + len(compact(len(block['tx'])))) + cb['weight']
    siglen = len(signatures[0])

    def layout(count):
        # Boundary rows use length-equivalent placeholders and never enter the chain.
        refs = [(funding_id, i) for i in range(count)]
        out = [(count * DEPOSIT - FEE, payout)]
        base = tx(refs, out)
        size = len(base) + 2 + count * (1 + len(compact(siglen)) + siglen)
        return base, size, len(base) * 3 + size

    lo, hi = 0, LIMIT // (siglen + len(compact(siglen))) + 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if overhead + layout(mid)[2] <= LIMIT:
            lo = mid
        else:
            hi = mid
    rows = []
    for count in sorted({N, lo, hi, LIMIT // OLD, LIMIT // NEW}):
        base, size, weight = layout(count)
        raw = full if count == N else tx([(funding_id, i) for i in range(count)], [(count * DEPOSIT - FEE, payout)], [signatures[0]] * count)
        decoded = node.call('decoderawtransaction', raw.hex(), True)
        require(decoded['weight'] == weight and decoded['size'] == size == len(raw), 'Core sizing disagreement')
        rows.append({'count': count, 'source': 'confirmed' if count == N else 'size_control', 'stripped_tx_bytes': len(base), 'tx_bytes': size, 'core_tx_wu': decoded['weight'], 'block_wu_same_coinbase': overhead + weight, 'literal_signature_field_wu': count * len(field(signatures[0]))})
    return {'schema': 1, 'algorithm': ALG, 'core': core, 'liboqs': str(oqs.oqs_version()), 'machine': platform.machine(), 'signature_bytes': siglen, 'distinct_verified': N, 'changed_digest_rejections': N, 'funding_block': funding_hash, 'block': {k: block[k] for k in ('hash', 'height', 'size', 'strippedsize', 'weight')}, 'coinbase_wu': cb['weight'], 'header_count_coinbase_wu': overhead, 'sweep_txid': sweepid, 'sweep_wtxid': sha(sha(full))[::-1].hex(), 'ordered_public_keys_sha256': sha(b''.join(keys)).hex(), 'payout_script_bytes': len(payout), 'max_count_this_layout': lo, 'charge_only_counts': {str(c): LIMIT // c for c in (OLD, NEW)}, 'rows': rows, 'scope': 'Stock Core confirms an opaque witness-v2 carrier. liboqs separately verifies each signature on a private transaction-bound digest. Size controls copy the observed signature length. Boundary counts hold coinbase, payout script and sweep topology fixed. This run measures neither SIT-BIP tapleaf execution nor CPU qualification.'}


def check(d):
    require(d['schema'] == 1 and d['algorithm'] == ALG, 'dataset identity')
    require(d['distinct_verified'] == d['changed_digest_rejections'] == N, 'signature checks')
    sig = d['signature_bytes']
    require(sig == 7856 and d['payout_script_bytes'] == 22, 'fixture shape')
    overhead = d['header_count_coinbase_wu']
    require(overhead == 324 + d['coinbase_wu'], 'header and transaction count')
    block = d['block']
    require(block['weight'] == 3 * block['strippedsize'] + block['size'] <= LIMIT, 'confirmed weight')
    best = d['max_count_this_layout']
    rows = {r['count']: r for r in d['rows']}
    require(len(rows) == len(d['rows']) and set(rows) == {N, best, best + 1, LIMIT // OLD, LIMIT // NEW}, 'boundary coverage')
    require(d['charge_only_counts'] == {str(c): LIMIT // c for c in (OLD, NEW)}, 'charge counts')
    for n, row in rows.items():
        base = 4 + len(compact(n)) + 41*n + 1 + 8 + 1 + d['payout_script_bytes'] + 4
        fields = n * (len(compact(sig)) + sig)
        total = base + 2 + n + fields
        require(row['stripped_tx_bytes'] == base and row['tx_bytes'] == total, 'transaction sizes')
        require(row['literal_signature_field_wu'] == fields and row['core_tx_wu'] == 3*base + total, 'transaction weight')
        require(row['block_wu_same_coinbase'] == overhead + row['core_tx_wu'], 'block accounting')
        require(row['source'] == ('confirmed' if n == N else 'size_control'), 'row provenance')
    require(rows[N]['block_wu_same_coinbase'] == block['weight'], 'observed block reconciliation')
    require(rows[best]['block_wu_same_coinbase'] <= LIMIT < rows[best+1]['block_wu_same_coinbase'], 'capacity boundary')
    require(rows[LIMIT // OLD]['literal_signature_field_wu'] > LIMIT, 'old charge-only count should exceed wire limit on signatures alone')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['measure', 'check'])
    action = parser.parse_args().action
    if action == 'measure':
        with tempfile.TemporaryDirectory(prefix='slh-capacity-node-') as directory:
            node = Node(directory)
            try:
                node.ready()
                dataset = measure(node)
            finally:
                node.close()
        check(dataset)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
            json.dump(dataset, out, indent=2, sort_keys=True)
            out.write('\n')
        os.replace(out.name, DATA)
    dataset = json.loads(DATA.read_text(encoding='utf-8'))
    check(dataset)
    print(json.dumps({'status': 'PASS', 'action': action, 'dataset': str(DATA.relative_to(ROOT)), 'sha256': sha(DATA.read_bytes()).hex(), 'block': dataset['block'], 'max_count_this_layout': dataset['max_count_this_layout'], 'rows': dataset['rows']}))


if __name__ == '__main__':
    main()
