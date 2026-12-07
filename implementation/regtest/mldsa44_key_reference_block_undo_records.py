"""Measure ML-DSA repeated-key and key-reference storage on an isolated Core regtest.

The experimental 0xf0 leaf contains a push of SHA256(pk). The full witness is
[sig, pk, leaf, control]. A later input referencing the first disclosure has
[sig, leaf, control]. The fixture has one committed key and implicit references.
Core checks the Taproot commitment. This harness enforces the fixture's key and
signature rules. This measures logical flat-file records, including framing, on
stock Core. It does not measure allocated filesystem blocks or chainstate size.
"""
import argparse
import base64
import hashlib
import http.client
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'mldsa44_key_reference_block_undo_records.json'
GRID = (2, 8, 16)
AMOUNT = 1_000_000
FEE = 1_000
MAGIC = bytes.fromhex('fabfb5da')
LEAF_VERSION = 0xf0
P = 2**256 - 2**32 - 977
ORDER = 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141
G = (0x79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798, 0x483ada7726a3c4655da4fbfc0e1108a8fd17b448a68554199c47d08ffb10d4b8)
INTERNAL_X = bytes.fromhex('50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0')


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def double_sha(data):
    return sha(sha(data))


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + u32(n)


def field(data):
    return compact(len(data)) + data


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    z, w = b
    if x == z and (y + w) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if a == b else (w-y) * pow(z-x, -1, P)) % P
    h = (slope*slope - x - z) % P
    return h, (slope*(x-h) - y) % P


def taproot(pk):
    leaf = b'\x20' + sha(pk)
    leaf_hash = tagged('TapLeaf', bytes([LEAF_VERSION]) + field(leaf))
    x = int.from_bytes(INTERNAL_X, 'big')
    y = pow((x**3+7) % P, (P+1)//4, P)
    check(y*y % P == (x**3+7) % P, 'internal point')
    q = (x, y if y % 2 == 0 else P-y)
    tweak = int.from_bytes(tagged('TapTweak', INTERNAL_X + leaf_hash), 'big')
    check(tweak < ORDER, 'invalid tweak')
    point = G
    while tweak:
        if tweak & 1:
            q = add(q, point)
        point = add(point, point)
        tweak >>= 1
    check(q is not None, 'infinite output key')
    script = b'\x51\x20' + q[0].to_bytes(32, 'big')
    control = bytes([LEAF_VERSION | (q[1] & 1)]) + INTERNAL_X
    return script, leaf, leaf_hash, control


def spend_parts(coins, script, destination, leaf_hash):
    n = len(coins)
    prevouts = [bytes.fromhex(c['txid'])[::-1] + u32(c['vout']) for c in coins]
    sequence = u32(0xffffffff)
    ins = compact(n) + b''.join(out + b'\x00' + sequence for out in prevouts)
    out = u64(AMOUNT*n - FEE) + field(destination)
    body = ins + b'\x01' + out
    stripped = u32(2) + body + u32(0)
    common = (b'\x00\x00' + u32(2) + u32(0) + sha(b''.join(prevouts))
              + sha(u64(AMOUNT)*n) + sha(field(script)*n) + sha(sequence*n)
              + sha(out) + b'\x02')
    digests = [tagged('TapSighash', common + u32(i) + leaf_hash + b'\x00' + sequence) for i in range(n)]
    return body, stripped, digests


def witness_tx(body, sigs, pk, leaf, control, mode):
    check(mode in ('full', 'reference'), 'unknown mode')
    stacks = []
    for i, sig in enumerate(sigs):
        items = [sig, pk, leaf, control] if i == 0 or mode == 'full' else [sig, leaf, control]
        stacks.append(compact(len(items)) + b''.join(map(field, items)))
    return u32(2) + b'\x00\x01' + body + b''.join(stacks) + u32(0)


def core_varint(n):
    digits = [n & 127]
    while n > 127:
        n = (n >> 7) - 1
        digits.append(128 | (n & 127))
    return bytes(reversed(digits))


def compressed_amount(n):
    if n == 0:
        return 0
    exp = 0
    while n % 10 == 0 and exp < 9:
        n //= 10
        exp += 1
    if exp == 9:
        return 1 + (n-1)*10 + 9
    return 1 + (9*(n//10) + n%10-1)*10 + exp


def expected_undo(height, n, script):
    coin = (core_varint(2*height) + b'\x00' + core_varint(compressed_amount(AMOUNT))
            + core_varint(6+len(script)) + script)
    return compact(1) + compact(n) + coin*n


class Node:
    def __init__(self, datadir):
        self.datadir = datadir
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0))
            self.port = s.getsockname()[1]
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        check(binary, 'bitcoind missing from PATH and BITCOIND')
        self.log = (datadir / 'node.log').open('wb')
        args = [binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-dnsseed=0',
                '-listenonion=0', '-persistmempool=0', '-fallbackfee=0.00020000',
                '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={self.port}',
                f'-datadir={datadir}', '-printtoconsole=1']
        self.proc = subprocess.Popen(args, stdout=self.log, stderr=subprocess.STDOUT)

    def rpc(self, method, *params, wallet=False):
        cookie = (self.datadir / 'regtest' / '.cookie').read_bytes().strip()
        headers = {'Content-Type': 'application/json', 'Authorization': 'Basic ' + base64.b64encode(cookie).decode()}
        conn = http.client.HTTPConnection('127.0.0.1', self.port, timeout=90)
        try:
            conn.request('POST', '/wallet/storage' if wallet else '/', json.dumps({'id': 1, 'method': method, 'params': params}), headers)
            response = json.loads(conn.getresponse().read())
        finally:
            conn.close()
        if response.get('error'):
            raise RuntimeError(f'{method}: {response["error"]}')
        return response['result']

    def ready(self):
        deadline = time.monotonic() + 40
        while time.monotonic() < deadline and self.proc.poll() is None:
            try:
                return self.rpc('getblockchaininfo')
            except (OSError, RuntimeError, http.client.HTTPException):
                time.sleep(0.15)
        raise RuntimeError((self.datadir / 'node.log').read_text(errors='replace')[-3000:])

    def close(self):
        try:
            if self.proc.poll() is None:
                self.proc.terminate()
                try:
                    self.proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    self.proc.kill()
                    self.proc.wait()
        finally:
            self.log.close()


def records(directory, prefix):
    keyfile = directory / 'xor.dat'
    key = keyfile.read_bytes() if keyfile.exists() else bytes(8)
    check(len(key) == 8, 'unexpected flat-file XOR key')
    result = []
    for path in sorted(directory.glob(prefix + '[0-9][0-9][0-9][0-9][0-9].dat')):
        with path.open('rb') as f:
            def read_at(n):
                start = f.tell()
                data = f.read(n)
                return data, bytes(v ^ key[(start+i) % 8] for i, v in enumerate(data))
            while True:
                pos = f.tell()
                raw, header = read_at(8)
                if not raw or raw == bytes(len(raw)) or header == bytes(len(raw)):
                    break
                check(len(header) == 8 and header[:4] == MAGIC, f'invalid {path.name} frame at {pos}')
                length = int.from_bytes(header[4:], 'little')
                check(0 < length <= 4_000_000, 'implausible record length')
                _, payload = read_at(length)
                check(len(payload) == length, 'short payload')
                trailer = read_at(32)[1] if prefix == 'rev' else b''
                check(len(trailer) == (32 if prefix == 'rev' else 0), 'short trailer')
                result.append((path.name, pos, f.tell()-pos, payload, trailer))
    return result


def single_append(directory, prefix, previous):
    current = records(directory, prefix)
    check(current[:-1] == previous and len(current) == len(previous)+1, f'expected one new {prefix} record')
    return current[-1]


def coin_state(node, coins):
    return [node.rpc('gettxout', c['txid'], c['vout'], False) for c in coins]


def measure_variant(node, directory, parent, miner, coins, raw, mode, before_state):
    old_blk = records(directory, 'blk')
    old_rev = records(directory, 'rev')
    block_hash = node.rpc('generateblock', miner, [raw.hex()])['hash']
    block = node.rpc('getblock', block_hash, 2)
    check(block['previousblockhash'] == parent and len(block['tx']) == 2, 'unexpected block template')
    spend = block['tx'][1]
    check(spend['hash'] == double_sha(raw)[::-1].hex(), 'Core included a different witness')
    bf, bo, bn, block_bytes, _ = single_append(directory, 'blk', old_blk)
    uf, uo, un, undo_bytes, checksum = single_append(directory, 'rev', old_rev)
    check(block_bytes.hex() == node.rpc('getblock', block_hash, 0), 'RPC/disk block mismatch')
    connected = coin_state(node, coins)
    check(all(c is None for c in connected), 'funding output still available')
    node.rpc('invalidateblock', block_hash)
    check(node.rpc('getbestblockhash') == parent, 'disconnect returned a different tip')
    restored = coin_state(node, coins)
    check(restored == before_state, 'disconnect did not restore exact gettxout results')
    return {'mode': mode, 'hash': block_hash, 'core_txid': spend['txid'], 'core_wtxid': spend['hash'],
            'core_tx_bytes': spend['size'], 'core_tx_wu': spend['weight'], 'core_block_bytes': block['size'],
            'core_block_wu': block['weight'], 'core_stripped_block_bytes': block['strippedsize'],
            'block_file': bf, 'block_offset': bo, 'block_record_bytes': bn, 'block_hex': block_bytes.hex(),
            'undo_file': uf, 'undo_offset': uo, 'undo_record_bytes': un, 'undo_hex': undo_bytes.hex(),
            'undo_checksum': checksum.hex(), 'spent_outputs_checked': sum(c is None for c in connected),
            'restored_outputs_checked': sum(a == b for a, b in zip(restored, before_state))}


def run(node):
    check(node.ready()['chain'] == 'regtest', 'wrong chain')
    info = node.rpc('getnetworkinfo')
    node.rpc('createwallet', 'storage')
    miner = node.rpc('getnewaddress', '', 'bech32', wallet=True)
    destination = bytes.fromhex(node.rpc('getaddressinfo', miner, wallet=True)['scriptPubKey'])
    node.rpc('generatetoaddress', 101, miner)
    with oqs.Signature('ML-DSA-44') as signer:
        pk = signer.generate_keypair()
        script, leaf, leaf_hash, control = taproot(pk)
        address = node.rpc('decodescript', script.hex())['address']
        funding = [node.rpc('sendtoaddress', address, '0.01000000', wallet=True) for _ in range(max(GRID))]
        parent = node.rpc('generatetoaddress', 1, miner)[0]
        block = node.rpc('getblock', parent, 2)
        by_id = {tx['txid']: tx for tx in block['tx']}
        coins = []
        for txid in funding:
            matches = [v for v in by_id[txid]['vout'] if v['scriptPubKey']['hex'] == script.hex()]
            check(len(matches) == 1, 'funding output not unique')
            coins.append({'txid': txid, 'vout': matches[0]['n']})
        states = coin_state(node, coins)
        for c in states:
            check(c and c['bestblock'] == parent and c['confirmations'] == 1 and not c['coinbase']
                  and Decimal(str(c['value']))*100_000_000 == AMOUNT and c['scriptPubKey']['hex'] == script.hex(), 'invalid funding state')
        pairs = []
        directory = node.datadir / 'regtest' / 'blocks'
        for n in GRID:
            body, _, digests = spend_parts(coins[:n], script, destination, leaf_hash)
            sigs = [signer.sign(d) for d in digests]
            variants = []
            for mode in ('full', 'reference'):
                raw = witness_tx(body, sigs, pk, leaf, control, mode)
                variants.append(measure_variant(node, directory, parent, miner, coins[:n], raw, mode, states[:n]))
            pairs.append({'inputs': n, 'signatures': [s.hex() for s in sigs], 'variants': variants})
    return {'schema': 1, 'core_version': info['version'], 'core_subversion': info['subversion'],
            'liboqs_version': oqs.oqs_version(), 'parent': parent, 'height': block['height'],
            'public_key': pk.hex(), 'destination_script': destination.hex(), 'funding': coins,
            'sats_per_input': AMOUNT, 'explicit_spend_fee_sat': FEE, 'experimental_leaf_version': LEAF_VERSION,
            'scope': 'Logical blk and rev records on stock regtest. ML-DSA and implicit same-key references checked by the harness.', 'pairs': pairs}


def validate(report):
    pk = bytes.fromhex(report['public_key'])
    script, leaf, leaf_hash, control = taproot(pk)
    parent_wire = bytes.fromhex(report['parent'])[::-1]
    coins = report['funding']
    check(len(pk) == 1312 and len(coins) == max(GRID) and len({(c['txid'], c['vout']) for c in coins}) == len(coins), 'key or funding grid')
    check(report['schema'] == 1 and report['sats_per_input'] == AMOUNT and report['explicit_spend_fee_sat'] == FEE and report['experimental_leaf_version'] == LEAF_VERSION, 'fixture metadata')
    check([p['inputs'] for p in report['pairs']] == list(GRID), 'missing pair')
    summary = []
    with oqs.Signature('ML-DSA-44') as verifier:
        for pair in report['pairs']:
            n = pair['inputs']
            sigs = list(map(bytes.fromhex, pair['signatures']))
            body, stripped, digests = spend_parts(coins[:n], script, bytes.fromhex(report['destination_script']), leaf_hash)
            check(len(sigs) == n, 'signature count')
            for i, sig in enumerate(sigs):
                check(len(sig) == 2420 and verifier.verify(digests[i], sig, pk), 'signature rejected')
                check(not verifier.verify(digests[(i+1) % n], sig, pk), 'wrong input digest accepted')
            full, ref = pair['variants']
            check([full['mode'], ref['mode']] == ['full', 'reference'], 'variant order')
            for v in (full, ref):
                raw = witness_tx(body, sigs, pk, leaf, control, v['mode'])
                blk = bytes.fromhex(v['block_hex'])
                undo = bytes.fromhex(v['undo_hex'])
                check(blk[4:36] == parent_wire and double_sha(blk[:80])[::-1].hex() == v['hash'], 'block identity')
                check(blk[80] == 2 and blk.endswith(raw), 'serialized spending transaction')
                check(v['core_txid'] == double_sha(stripped)[::-1].hex() and v['core_wtxid'] == double_sha(raw)[::-1].hex(), 'transaction identity')
                check(v['core_tx_bytes'] == len(raw) and v['core_tx_wu'] == len(raw)+3*len(stripped), 'transaction accounting')
                check(v['core_block_bytes'] == len(blk) and v['block_record_bytes'] == 8+len(blk), 'block record size')
                check(v['core_block_wu'] == len(blk)+3*v['core_stripped_block_bytes'], 'block accounting')
                check(undo == expected_undo(report['height'], n, script), 'undo coins differ from funded coins')
                check(double_sha(parent_wire+undo).hex() == v['undo_checksum'] and v['undo_record_bytes'] == 40+len(undo), 'undo checksum or framing')
                check(v['spent_outputs_checked'] == v['restored_outputs_checked'] == n, 'rollback observations')
            check(full['hash'] != ref['hash'] and full['core_wtxid'] != ref['core_wtxid'], 'identical siblings')
            for kind in ('block', 'undo'):
                if full[kind+'_file'] == ref[kind+'_file']:
                    check(ref[kind+'_offset'] >= full[kind+'_offset'] + full[kind+'_record_bytes'], 'overlapping sibling records')
            tx_delta = full['core_tx_bytes']-ref['core_tx_bytes']
            check(tx_delta == (n-1)*len(field(pk)), 'unexpected witness delta')
            block_delta = full['block_record_bytes']-ref['block_record_bytes']
            summary.append({'inputs': n, 'tx_bytes_saved': tx_delta, 'block_record_bytes_saved': block_delta,
                            'other_block_bytes_delta': block_delta-tx_delta, 'full_undo_record_bytes': full['undo_record_bytes'],
                            'reference_undo_record_bytes': ref['undo_record_bytes'],
                            'undo_record_bytes_saved': full['undo_record_bytes']-ref['undo_record_bytes'],
                            'block_wu_saved': full['core_block_wu']-ref['core_block_wu'], 'restored_outputs_per_variant': n})
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true')
    args = parser.parse_args()
    if args.replay:
        report = json.loads(DATA.read_text())
        summary = validate(report)
        check(summary == report['summary'], 'stored summary mismatch')
    else:
        with tempfile.TemporaryDirectory(prefix='sitoshi-storage-') as tmp:
            node = Node(Path(tmp))
            try:
                report = run(node)
            finally:
                node.close()
        summary = validate(report)
        report['summary'] = summary
        DATA.parent.mkdir(exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
            temp = Path(out.name)
            json.dump(report, out, indent=2, sort_keys=True)
            out.write('\n')
        try:
            check(validate(json.loads(temp.read_text())) == summary, 'serialized dataset mismatch')
            os.replace(temp, DATA)
        finally:
            temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'replay': args.replay, 'core': report['core_subversion'],
                      'dataset': str(DATA.relative_to(ROOT)), 'summary': summary}, sort_keys=True))


if __name__ == '__main__':
    main()
