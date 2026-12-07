"""Compare stock Bitcoin Core PSBT combination with the exact union of two signer maps.

The funding transaction commits an ordered fixture manifest of ML-DSA key hashes.
Core enforces ordinary P2WPKH. ML-DSA signs the same BIP143 SIGHASH_ALL digest
and is authenticated by this harness. All keys and funds belong to this regtest.
"""
import base64
import hashlib
import io
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from collections import Counter
from contextlib import ExitStack, contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

import oqs


SIZES = (1, 2, 8, 16)
LAYOUTS = ('per_input', 'global_table', 'first_input')
PREFIX = b'\xfc\x07sitoshi'
SIG, KEY, TABLE, SLOT, PRIOR = (PREFIX + bytes([i]) for i in range(1, 6))
UNSIGNED = b'\x00'
UTXO = b'\x01'
MAGIC = b'psbt\xff'
RESULT = Path('benchmarks/mldsa44_psbt_merge_field_replay.json')
ALGORITHM = 'ML-DSA-44'
VALUE = 100000
MAXSEQ = b'\xff' * 4


def check(ok, detail):
    if not ok:
        raise ValueError(detail)


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def cs(n):
    if n < 253:
        return bytes([n])
    for lead, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([lead]) + n.to_bytes(width, 'little')
    raise ValueError('CompactSize overflow')


def field(data):
    return cs(len(data)) + data


def sha(data):
    return hashlib.sha256(data).digest()


def h256(data):
    return sha(sha(data))


def sats(amount):
    exact = Decimal(amount) * 100000000
    check(exact == int(exact), 'fractional satoshi')
    return int(exact)


def outpoint(txid, index):
    return bytes.fromhex(txid)[::-1] + u32(index)


def txout(value, script):
    return u64(value) + field(script)


def unsigned_tx(points, outputs):
    inputs = b''.join(p + b'\x00' + MAXSEQ for p in points)
    return u32(2) + cs(len(points)) + inputs + cs(len(outputs)) + b''.join(outputs) + u32(0)


def payment_digest(points, outputs, index, script):
    check(len(script) == 22 and script[:2] == b'\x00\x14', 'expected P2WPKH prevout')
    script_code = b'\x76\xa9\x14' + script[2:] + b'\x88\xac'
    return h256(u32(2) + h256(b''.join(points)) + h256(MAXSEQ * len(points))
                + points[index] + field(script_code) + u64(VALUE) + MAXSEQ
                + h256(b''.join(outputs)) + u32(0) + u32(1))


def pack(maps):
    records = [b''.join(field(k) + field(v) for k, v in sorted(m.items())) + b'\x00' for m in maps]
    return base64.b64encode(MAGIC + b''.join(records)).decode('ascii')


def unpack(encoded, n):
    stream = io.BytesIO(base64.b64decode(encoded, validate=True))

    def read(length):
        data = stream.read(length)
        check(len(data) == length, 'truncated PSBT')
        return data

    def length():
        lead = read(1)[0]
        if lead < 253:
            return lead
        tail = read({253: 2, 254: 4, 255: 8}[lead])
        size = int.from_bytes(tail, 'little')
        check(cs(size) == bytes([lead]) + tail, 'noncanonical CompactSize')
        return size

    check(read(len(MAGIC)) == MAGIC, 'PSBT magic')
    maps = []
    for _ in range(n + 2):
        entries = {}
        while (size := length()) != 0:
            key = read(size)
            check(key not in entries, 'duplicate key in one PSBT map')
            entries[key] = read(length())
        maps.append(entries)
    check(not stream.read(1), 'trailing PSBT data')
    return maps


def strict_union(a, b):
    check(len(a) == len(b) and a[0][UNSIGNED] == b[0][UNSIGNED], 'different unsigned transactions')
    joined = []
    for left, right in zip(a, b):
        for key in left.keys() & right.keys():
            check(left[key] == right[key], 'conflicting PSBT field ' + key.hex())
        joined.append(left | right)
    return joined


def differences(expected, actual):
    changes = []
    for j, (want, got) in enumerate(zip(expected, actual)):
        location = 'global' if j == 0 else ('output:0' if j == len(expected) - 1 else f'input:{j - 1}')
        for key in sorted(want.keys() | got.keys()):
            if key not in got:
                kind = 'missing'
            elif key not in want:
                kind = 'added'
            elif want[key] != got[key]:
                kind = 'changed'
            else:
                continue
            changes.append({'map': location, 'key_hex': key.hex(), 'kind': kind})
    return changes


def size(encoded):
    return {'binary_B': len(base64.b64decode(encoded, validate=True)), 'base64_B': len(encoded)}


@contextmanager
def regtest():
    binary = shutil.which('bitcoind')
    check(binary, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-psbt-fields-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-discover=0', '-dnsseed=0',
                '-printtoconsole=0', '-fallbackfee=0.0002', '-rpcbind=127.0.0.1',
                '-rpcallowip=127.0.0.1', f'-rpcport={port}', f'-datadir={directory}']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(directory, 'regtest', '.cookie')

        def rpc(method, params=(), wallet=None):
            endpoint = f'http://127.0.0.1:{port}/' + (f'wallet/{wallet}' if wallet else '')
            token = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            body = json.dumps({'jsonrpc': '1.0', 'id': 'bench', 'method': method, 'params': params}).encode()
            req = Request(endpoint, body, {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'})
            try:
                with urlopen(req, timeout=30) as response:
                    result = json.load(response, parse_float=Decimal)
            except HTTPError as err:
                raise RuntimeError(f'{method} HTTP {err.code}: {err.read(1024)!r}') from err
            check(result['error'] is None, [method, result['error']])
            return result['result']

        try:
            deadline = time.monotonic() + 45
            while True:
                check(proc.poll() is None, 'private bitcoind exited during startup')
                try:
                    rpc('getblockchaininfo')
                    break
                except (FileNotFoundError, URLError, RuntimeError, ConnectionError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except Exception:
                    proc.terminate()
                try:
                    proc.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def fund(rpc, hashes):
    scripts = []
    addresses = []
    for wallet in ('alice', 'bob'):
        rpc('createwallet', [wallet])
        addr = rpc('getnewaddress', ['', 'bech32'], wallet)
        addresses.append(addr)
        scripts.append(bytes.fromhex(rpc('getaddressinfo', [addr], wallet)['scriptPubKey']))
    rpc('generatetoaddress', [101, addresses[0]])
    coin = next(c for c in rpc('listunspent', [100], 'alice') if c['spendable'])
    deposit_scripts = [scripts[i % 2] for i in range(len(hashes))]
    outputs = [txout(VALUE, s) for s in deposit_scripts]
    manifest = sha(b'Sitoshi/PSBT/key-manifest/v1' + cs(len(hashes)) + b''.join(hashes))
    commitment_script = b'\x6a\x20' + manifest
    outputs.append(txout(0, commitment_script))
    outputs.append(txout(sats(coin['amount']) - len(hashes) * VALUE - 10000, scripts[0]))
    unsigned = unsigned_tx([outpoint(coin['txid'], coin['vout'])], outputs)
    signed = rpc('signrawtransactionwithwallet', [unsigned.hex()], 'alice')
    check(signed['complete'], 'funding signature')
    txid = rpc('sendrawtransaction', [signed['hex']])
    block = rpc('generatetoaddress', [1, addresses[0]])[0]
    mined = next(tx for tx in rpc('getblock', [block, 2])['tx'] if tx['txid'] == txid)
    check(mined['vout'][len(hashes)]['scriptPubKey']['hex'] == commitment_script.hex(), 'mined manifest')
    for i, script in enumerate(deposit_scripts):
        live = rpc('gettxout', [txid, i])
        check(live and live['scriptPubKey']['hex'] == script.hex() and sats(live['value']) == VALUE,
              f'funded prevout {i}')
    return txid, deposit_scripts, scripts[0], manifest.hex(), block


def validate_pq(maps, layout, hashes, digests, verifier):
    resolved = []
    for i, (wanted_hash, digest) in enumerate(zip(hashes, digests)):
        item = maps[i + 1]
        if layout == 'global_table':
            slot = item[SLOT]
            check(len(slot) == 1, 'table slot width')
            key = maps[0][TABLE + slot]
        elif layout == 'first_input' and PRIOR in item:
            ref = item[PRIOR]
            check(len(ref) == 1 and ref[0] < i and KEY in maps[1 + ref[0]], 'invalid earlier disclosure')
            key = maps[1 + ref[0]][KEY]
        else:
            key = item[KEY]
        check(sha(key) == wanted_hash, f'funding commitment mismatch at input {i}')
        check(verifier.verify(digest, item[SIG], key), f'ML-DSA signature at input {i}')
        resolved.append(key)
    return resolved


def native_spend(rpc, encoded):
    result = rpc('finalizepsbt', [encoded])
    check(result['complete'], 'Core could not finalize ordinary signatures')
    admission = rpc('testmempoolaccept', [[result['hex']]])[0]
    check(admission['allowed'], admission)
    return admission['txid']


def panel(rpc, keys, public, ids, hashes, scripts, offset, sink, funding, pattern):
    n = len(ids)
    points = [outpoint(funding, offset + i) for i in range(n)]
    outputs = [txout(VALUE * n - 1000 - 300 * n, sink)]
    tx = unsigned_tx(points, outputs)
    expected_txid = h256(tx)[::-1].hex()
    template = [{UNSIGNED: tx}] + [{UTXO: txout(VALUE, s)} for s in scripts] + [{}]
    basic = pack(template)
    check(unpack(basic, n) == template, 'PSBT codec round trip')
    owners = ('alice', 'bob')
    halves = [[m.copy() for m in template] for _ in owners]
    for owner, wallet in enumerate(owners):
        signed = rpc('walletprocesspsbt', [basic, True, 'ALL', False, False], wallet)
        wallet_maps = unpack(signed['psbt'], n)
        check(wallet_maps[0][UNSIGNED] == tx, 'wallet changed unsigned transaction')
        for i in range(n):
            partials = {k: v for k, v in wallet_maps[i + 1].items() if k[:1] == b'\x02'}
            check(len(partials) == int(i % 2 == owner), [wallet, i, 'partial signature ownership'])
            halves[owner][1 + i].update(partials)
    digests = [payment_digest(points, outputs, i, scripts[i]) for i in range(n)]
    signatures = [keys[k].sign(digests[i]) for i, k in enumerate(ids)]
    verifier = keys[0]
    changed = bytes([digests[0][0] ^ 1]) + digests[0][1:]
    check(not verifier.verify(changed, signatures[0], public[ids[0]]), 'changed payment accepted')
    rows = []
    for layout in LAYOUTS:
        left, right = ([m.copy() for m in half] for half in halves)
        first = {}
        for i, k in enumerate(ids):
            side = (left, right)[i % 2]
            item = side[i + 1]
            item[SIG] = signatures[i]
            if layout == 'global_table':
                if k not in first:
                    slot = bytes([len(first)])
                    first[k] = slot
                    side[0][TABLE + slot] = public[k]
                item[SLOT] = first[k]
            elif layout == 'first_input' and k in first:
                item[PRIOR] = bytes([first[k]])
            else:
                item[KEY] = public[k]
                first[k] = i
        a, b = pack(left), pack(right)
        # Reconstruct exclusively from the two serialized messages available to the combiner.
        expected = strict_union(unpack(a, n), unpack(b, n))
        reference = pack(expected)
        validate_pq(expected, layout, hashes, digests, verifier)
        check(native_spend(rpc, reference) == expected_txid, 'reference transaction identity')
        orders = {}
        for label, pair in (('alice_first', [a, b]), ('bob_first', [b, a])):
            encoded = rpc('combinepsbt', [pair])
            got = unpack(encoded, n)
            diff = differences(expected, got)
            required_intact = all(d['kind'] == 'added' for d in diff)
            if required_intact:
                validate_pq(got, layout, hashes, digests, verifier)
                check(native_spend(rpc, encoded) == expected_txid, 'native transaction identity')
            orders[label] = {'received': size(encoded), 'field_differences': diff,
                             'required_fields_intact_and_spend_verified': required_intact}
        rows.append({'pattern': pattern, 'inputs': n, 'distinct_keys': len(set(ids)), 'layout': layout,
                     'unsigned_txid': expected_txid, 'alice_partial': size(a), 'bob_partial': size(b),
                     'partials_total_B': size(a)['binary_B'] + size(b)['binary_B'],
                     'verified_union': size(reference), 'native': orders})
    for row in rows:
        row['partial_bytes_saved_vs_per_input'] = rows[0]['partials_total_B'] - row['partials_total_B']
        row['verified_union_bytes_saved_vs_per_input'] = rows[0]['verified_union']['binary_B'] - row['verified_union']['binary_B']
    return rows


def main():
    try:
        strict_union([{UNSIGNED: b'tx'}, {KEY: b'a'}], [{UNSIGNED: b'tx'}, {KEY: b'b'}])
    except ValueError as err:
        check('conflicting PSBT field' in str(err), 'conflict control')
    else:
        raise ValueError('conflicting disclosures merged')
    patterns = {'shared': [0] * 16, 'distinct': list(range(16)), 'mixed': [0, 1, 0, 2] * 4}
    rows = []
    with regtest() as rpc, ExitStack() as stack:
        keys = [stack.enter_context(oqs.Signature(ALGORITHM)) for _ in range(16)]
        public = [key.generate_keypair() for key in keys]
        check(len(set(public)) == len(public), 'independent keys')
        hashes = [sha(public[k]) for seq in patterns.values() for k in seq]
        funding, scripts, sink, manifest, block = fund(rpc, hashes)
        for j, (pattern, seq) in enumerate(patterns.items()):
            offset = 16 * j
            for n in SIZES:
                rows.extend(panel(rpc, keys, public, seq[:n], hashes[offset:offset+n],
                                  scripts[offset:offset+n], offset, sink, funding, pattern))
        version = rpc('getnetworkinfo')['subversion']
    check(len(rows) == len(patterns) * len(SIZES) * len(LAYOUTS), 'incomplete grid')
    usable = sum(order['required_fields_intact_and_spend_verified'] for row in rows for order in row['native'].values())
    diffs = Counter(d['kind'] for row in rows for order in row['native'].values() for d in order['field_differences'])
    receipt = {'schema': 'sitoshi-mldsa-psbt-merge/1', 'status': 'passed', 'core': version,
               'algorithm': ALGORITHM, 'liboqs': oqs.oqs_version(), 'funding_txid': funding,
               'funding_block': block, 'key_manifest_sha256': manifest, 'native_orders_tested': 2 * len(rows),
               'native_orders_usable': usable, 'field_difference_counts': dict(diffs), 'rows': rows,
               'scope': 'Regtest P2WPKH and fixture proprietary PSBTv0 fields. Each signer contributes the disclosures first assigned to it. The funding manifest binds ML-DSA keys by output index. Core verifies ECDSA and the harness verifies ML-DSA over BIP143. Partial traffic counts both returned partials; it excludes requests, initial provisioning, and RPC framing. A passing benchmark can report incomplete native merges. No R6.5 timing measurement.'}
    RESULT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=RESULT.parent, delete=False) as out:
        tmp = Path(out.name)
        try:
            json.dump(receipt, out, indent=2, sort_keys=True)
            out.write('\n')
        except BaseException:
            out.close()
            tmp.unlink(missing_ok=True)
            raise
    try:
        check(json.loads(tmp.read_text(encoding='utf-8')) == receipt, 'dataset round trip')
        os.replace(tmp, RESULT)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'passed', 'dataset': str(RESULT), 'cases': len(rows), 'native_orders_usable': usable,
                      'native_orders_tested': 2 * len(rows), 'field_difference_counts': dict(diffs),
                      'shared_16_binary_B': {r['layout']: {'both_partials': r['partials_total_B'],
                                                            'verified_union': r['verified_union']['binary_B']}
                                             for r in rows if r['inputs'] == 16 and r['pattern'] == 'shared'}}))


if __name__ == '__main__':
    main()
