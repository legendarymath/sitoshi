'''Red-Team audit of Turn 613's packed funding lookup.

Target: implementation/regtest/sweep_packed_funding_records.py, lookup(mode='packed').

Turn 613 reports that packed mode keeps 1,024 selected funding outputs within 64 KiB.
Packed mode allocates array('H') * outputs, two bytes for every output of the funding
transaction, so its memory follows the payer's output count, not the wallet's request.
A payer can mine one nonstandard but consensus-valid funding transaction with ~10^5
zero-value outputs plus payments to the victim; the slot table alone then exceeds 64 KiB.
Turn 613 also bounds the funding body at 4,000,000 bytes, four times the 1,000,000-byte
stripped ceiling that MAX_BLOCK_WEIGHT allows for a witness-free transaction.

This file mines such a transaction on a private Core regtest node with generateblock,
measures Turn 613's lookup on it with tracemalloc, and checks a counter-design (sorted
request pairs merged against the output stream) whose memory is 8 bytes per requested
output plus the 40-byte records, independent of the funding output count.
'''
import base64
import gc
import hashlib
import json
import os
import random
import shutil
import socket
import struct
import subprocess
import sys
import tempfile
import time
import tracemalloc
import urllib.error
import urllib.request
from array import array
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'implementation' / 'regtest'))
import sweep_packed_funding_records as t613  # noqa: E402

VERIFY = 'python3 implementation/redteam/sweep_packed_slot_table_audit.py'
U32 = struct.Struct('<I')
U64 = struct.Struct('<Q')
BUDGET = 65536
STRIPPED_CAP = 4_000_000 // 4
MINED_LIMIT = 990_000
STANDARD_LIMIT = 100_000
T613_LIMIT = 4_000_000
Invalid = t613.Invalid


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 0xffff:
        return b'\xfd' + n.to_bytes(2, 'little')
    if n <= 0xffffffff:
        return b'\xfe' + n.to_bytes(4, 'little')
    return b'\xff' + n.to_bytes(8, 'little')


def program(vout):
    return hashlib.sha256(b'sitoshi redteam slot table' + U32.pack(vout)).digest()


def size_of(n, k):
    return 4 + 1 + 41 + len(compact(n)) + 9 * n + 34 * k + 4


def max_outputs(limit, k):
    n = (limit - 50) // 9
    while size_of(n, k) > limit:
        n -= 1
    return n


def build(prevout, outputs, paid):
    empty = U64.pack(0) + b'\x00'
    parts = [U32.pack(2), b'\x01', prevout, b'\x00', bytes.fromhex('fdffffff'), compact(outputs)]
    for vout in range(outputs):
        parts.append(U64.pack(330) + b'\x22\x51\x20' + program(vout) if vout in paid else empty)
    parts.append(U32.pack(0))
    return b''.join(parts)


def txid_of(raw):
    return hashlib.sha256(hashlib.sha256(raw).digest()).digest()[::-1].hex()


def oracle(vouts):
    return b''.join(U64.pack(330) + program(v) for v in vouts)


def heapsort(a):
    def sift(root, end):
        while True:
            child = 2 * root + 1
            if child > end:
                return
            if child + 1 <= end and a[child] < a[child + 1]:
                child += 1
            if a[root] < a[child]:
                a[root], a[child] = a[child], a[root]
                root = child
            else:
                return
    n = len(a)
    for start in range((n - 2) // 2, -1, -1):
        sift(start, n - 1)
    for end in range(n - 1, 0, -1):
        a[0], a[end] = a[end], a[0]
        sift(0, end - 1)


def lookup_sorted(tx_path, order_path, expected_txid):
    '''Counter-design: memory is O(requested), never O(funding outputs).'''
    with tx_path.open('rb', buffering=2048) as body, order_path.open('rb', buffering=1024) as order:
        length = os.fstat(body.fileno()).st_size
        count, tail = divmod(os.fstat(order.fileno()).st_size, 4)
        if tail or not 1 <= count <= 65535 or length > STRIPPED_CAP:
            raise Invalid('lookup input bounds')
        tx = t613.TxReader(body)
        tx.take(4)
        inputs = tx.compact()
        if not 1 <= inputs <= length // 41:
            raise Invalid('expected stripped inputs')
        for _ in range(inputs):
            tx.take(36)
            tx.skip(tx.compact())
            tx.take(4)
        outputs = tx.compact()
        if outputs < count or outputs > (length - body.tell() - 4) // 9:
            raise Invalid('output count')
        keys = array('Q', [0]) * count
        for rank in range(count):
            vout = U32.unpack(t613.exact(order, 4))[0]
            if vout >= outputs:
                raise Invalid('vout beyond funding outputs')
            keys[rank] = (vout << 16) | rank
        heapsort(keys)
        for i in range(1, count):
            if keys[i] >> 16 == keys[i - 1] >> 16:
                raise Invalid('duplicate requested vout')
        records = bytearray(40 * count)
        nxt = 0
        want = keys[0] >> 16
        for vout in range(outputs):
            amount = tx.take(8)
            size = tx.compact()
            if vout != want:
                tx.skip(size)
                continue
            if size != 34 or tx.take(2) != b'\x51\x20':
                raise Invalid('selected output is not P2TR')
            rank = keys[nxt] & 0xffff
            records[40 * rank:40 * rank + 40] = amount + tx.take(32)
            nxt += 1
            want = keys[nxt] >> 16 if nxt < count else -1
        tx.take(4)
        if body.read(1):
            raise Invalid('trailing funding bytes')
        if hashlib.sha256(tx.hash.digest()).digest()[::-1].hex() != expected_txid:
            raise Invalid('funding txid mismatch')
        return records


def peak(fn, *args):
    gc.collect()
    tracemalloc.start()
    try:
        result = fn(*args)
        value = tracemalloc.get_traced_memory()[1]
    finally:
        tracemalloc.stop()
    return result, value


def outcome(fn, *args):
    try:
        return ('accept', bytes(fn(*args)))
    except Invalid as error:
        return ('refuse', str(error))


class Node:
    def __init__(self, directory):
        directory.mkdir(parents=True, exist_ok=True)
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind') or 'bitcoind'
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        self.cookie = directory / 'regtest' / '.cookie'
        self.proc = subprocess.Popen([binary, '-regtest', '-datadir=' + str(directory), '-server=1', '-listen=0', '-connect=0', '-discover=0', '-rpcbind=127.0.0.1', '-rpcport=' + str(self.port), '-printtoconsole=0', '-rpcservertimeout=300'], stdout=subprocess.DEVNULL)

    def start(self):
        deadline = time.monotonic() + 60
        while True:
            if self.proc.poll() is not None:
                raise RuntimeError('regtest node exited with ' + str(self.proc.returncode))
            try:
                self.rpc('getnetworkinfo', [], timeout=5)
                return
            except (OSError, RuntimeError, ValueError):
                if time.monotonic() >= deadline:
                    raise
                time.sleep(0.1)

    def rpc(self, method, params, timeout=120):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        payload = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        request = urllib.request.Request('http://127.0.0.1:' + str(self.port) + '/', data=payload, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urllib.request.urlopen(request, timeout=timeout) as response:
                message = json.load(response)
        except urllib.error.HTTPError as error:
            body = error.read()
            try:
                message = json.loads(body)
            except ValueError:
                raise RuntimeError(method + ': HTTP ' + str(error.code)) from None
        failure = message.get('error')
        if failure:
            raise RuntimeError(method + ': ' + json.dumps(failure))
        return message['result']

    def stop(self):
        if self.proc.poll() is None:
            self.proc.terminate()
        try:
            self.proc.wait(timeout=30)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()


def differential(directory):
    raw = t613.fixture()
    txid = txid_of(raw)
    tx, order = directory / 'fixture.tx', directory / 'fixture.order'
    tx.write_bytes(raw)
    p2 = [i for i in range(4096) if i % 8]
    rng = random.Random(613004)
    counts = {'cases': 0, 'accept': 0, 'refuse': 0, 'outcome_mismatch': 0}
    for case in range(400):
        req = rng.sample(p2, rng.randint(1, 96 if case % 5 else 1500))
        fault = case % 4
        spot = rng.randrange(len(req) + 1)
        if fault == 1:
            req.insert(spot, rng.choice(req))
        elif fault == 2:
            req.insert(spot, 4096 + rng.randrange(4096))
        elif fault == 3:
            req.insert(spot, 8 * rng.randrange(512))
        t613.write_order(order, req)
        a = outcome(t613.lookup, tx, order, txid, 'packed')
        b = outcome(lookup_sorted, tx, order, txid)
        counts['cases'] += 1
        counts[a[0]] += 1
        if a != b:
            counts['outcome_mismatch'] += 1
        assert (a[0] == 'accept') == (fault == 0), (case, fault, a[0])
    named = [('duplicate', raw, [1, 1], txid), ('out of range', raw, [4096], txid), ('wrong script type', raw, [0], txid), ('changed locktime', raw[:-1] + b'\x01', [1], txid), ('truncated locktime', raw[:-1], [1], txid), ('trailing byte', raw + b'\x00', [1], txid), ('wrong trusted id', raw, [1], '00' * 32), ('empty request', raw, [], txid)]
    named_rows = []
    for name, body, req, expected in named:
        tx.write_bytes(body)
        t613.write_order(order, req)
        a = outcome(t613.lookup, tx, order, expected, 'packed')
        b = outcome(lookup_sorted, tx, order, expected)
        assert a == b and a[0] == 'refuse', (name, a, b)
        named_rows.append([name, a[1]])
    assert counts['outcome_mismatch'] == 0, counts
    counts['named_refusals_matched'] = named_rows
    return counts


def mined(directory):
    node = Node(directory / 'node')
    try:
        node.start()
        desc = 'raw(51)'
        desc += '#' + node.rpc('getdescriptorinfo', [desc])['checksum']
        hashes = node.rpc('generatetodescriptor', [101, desc])
        coinbase = node.rpc('getblock', [hashes[0], 1])['tx'][0]
        prevout = bytes.fromhex(coinbase)[::-1] + U32.pack(0)
        outputs = max_outputs(MINED_LIMIT, 1024)
        paid = random.Random(613005).sample(range(outputs), 1024)
        raw = build(prevout, outputs, set(paid))
        assert len(raw) == size_of(outputs, 1024) <= MINED_LIMIT
        txid = txid_of(raw)
        block = node.rpc('generateblock', [desc, [raw.hex()]], timeout=300)['hash']
        info = node.rpc('getblock', [block, 1])
        assert txid in info['tx'] and info['height'] == 102, info['height']
        assert info['weight'] <= 4_000_000
        assert node.rpc('getrawtransaction', [txid, 0, block]) == raw.hex()
        core = node.rpc('getnetworkinfo', [])['subversion']
    finally:
        node.stop()
    return core, raw, txid, outputs, paid, {'hash': block, 'height': info['height'], 'weight': info['weight'], 'size': info['size']}


def measure(directory, raw, txid, paid):
    tx, order = directory / 'mined.tx', directory / 'mined.order'
    tx.write_bytes(raw)
    rows = []
    for label, req in (('sparse_1', paid[:1]), ('dense_1024', paid)):
        t613.write_order(order, req)
        expect = oracle(req)
        row = {'request': label, 'requested': len(req)}
        for name, fn, args in (('t613_packed', t613.lookup, (tx, order, txid, 'packed')), ('t613_dictionary', t613.lookup, (tx, order, txid, 'dictionary')), ('sorted_pairs', lookup_sorted, (tx, order, txid))):
            result, value = peak(fn, *args)
            got = b''.join(result) if isinstance(result, list) else bytes(result)
            assert got == expect, (label, name)
            del result
            row[name + '_peak_bytes'] = value
        rows.append(row)
    return rows


def oversized(directory):
    outputs = max_outputs(T613_LIMIT, 1)
    target = outputs - 1
    raw = build(b'\x11' * 32 + U32.pack(0), outputs, {target})
    size, txid = len(raw), txid_of(raw)
    tx, order = directory / 'oversize.tx', directory / 'oversize.order'
    tx.write_bytes(raw)
    del raw
    t613.write_order(order, [target])
    result, value = peak(t613.lookup, tx, order, txid, 'packed')
    assert bytes(result) == oracle([target])
    del result
    refused = outcome(lookup_sorted, tx, order, txid)
    assert refused == ('refuse', 'lookup input bounds'), refused
    assert size > STRIPPED_CAP and value >= 2 * outputs
    return {'stripped_bytes': size, 'outputs': outputs, 'consensus_possible': False, 't613_packed_accepted': True, 't613_packed_peak_bytes': value, 'sorted_pairs': refused[1]}


def z3_checks():
    out = []
    n, c = z3.Ints('n c')

    def run(name, expected, *facts):
        solver = z3.Solver()
        solver.add(*facts)
        result = str(solver.check())
        out.append({'name': name, 'expected': expected, 'result': result})
        assert result == expected, name
    run('witness-free funding tx within 1,000,000 stripped bytes whose 2-byte slot table exceeds 64 KiB', 'sat', n >= 65536, 4 + 1 + 41 + 5 + 9 * n + 34 + 4 <= STRIPPED_CAP, 2 * n > BUDGET)
    run('standard 100,000-byte funding tx with a slot table above 64 KiB', 'unsat', n >= 1, 4 + 1 + 41 + 1 + 9 * n + 34 + 4 <= STANDARD_LIMIT, 2 * n > BUDGET)
    run('sorted pairs: 1..1,024 requests need more than 49,152 bytes of keys and records', 'unsat', c >= 1, c <= 1024, 8 * c + 40 * c > 49152)
    return out


def main():
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    with tempfile.TemporaryDirectory(prefix='sitoshi-redteam-slot-') as tmp:
        directory = Path(tmp)
        diff = differential(directory)
        core, raw, txid, outputs, paid, block = mined(directory)
        funding_bytes = len(raw)
        rows = measure(directory, raw, txid, paid)
        del raw
        over = oversized(directory)
    z = z3_checks()
    sparse, dense = rows
    sp_packed = sparse['t613_packed_peak_bytes']
    sp_dict = sparse['t613_dictionary_peak_bytes']
    sp_sorted = sparse['sorted_pairs_peak_bytes']
    de_packed = dense['t613_packed_peak_bytes']
    de_dict = dense['t613_dictionary_peak_bytes']
    de_sorted = dense['sorted_pairs_peak_bytes']
    assert sp_packed >= 2 * outputs and sp_packed > BUDGET
    assert de_packed > BUDGET
    assert sp_dict <= BUDGET
    assert sp_sorted <= BUDGET and de_sorted <= BUDGET
    standard = max_outputs(STANDARD_LIMIT, 1)
    verdict = ('Turn 613 packed lookup on a Core-mined ' + str(funding_bytes) + '-byte funding tx with ' + str(outputs) + ' outputs: peak ' + str(sp_packed) + ' B for 1 requested output and ' + str(de_packed) + ' B for 1,024 (64 KiB budget exceeded); dictionary ' + str(sp_dict) + ' / ' + str(de_dict) + ' B; sorted pairs ' + str(sp_sorted) + ' / ' + str(de_sorted) + ' B. Turn 613 also accepts a ' + str(over['stripped_bytes']) + '-byte body that no block can carry.')
    report = {
        'schema': 'sitoshi/redteam-packed-slot-table/1',
        'target': 'Turn 613 implementation/regtest/sweep_packed_funding_records.py lookup(mode=packed)',
        'core': core,
        'python': sys.version.split()[0],
        'mined_block': block,
        'mined_funding': {'txid': txid, 'stripped_bytes': funding_bytes, 'outputs': outputs, 'paid_p2tr_outputs': 1024, 'slot_table_bytes': 2 * outputs},
        'standard_policy': {'max_outputs_at_100000_bytes': standard, 'slot_table_bytes': 2 * standard, 'within_budget': 2 * standard <= BUDGET},
        'rows': rows,
        't613_bound_fixture': over,
        'differential': diff,
        'z3': z,
        'required_wallet_rule': 'A constrained signer must size funding lookup state by the request, not by the payer: sort (vout, rank) pairs, merge them against the streamed outputs, refuse duplicates and out-of-range vouts, and refuse funding bodies above 1,000,000 stripped bytes (MAX_BLOCK_WEIGHT / 4). Lookup state is then 8 B per requested output plus 40 B per record.',
        'verdict': verdict,
        'scope': 'Wallet funding lookup only, measured as Python-traced allocations (same method as Turn 613). The attack needs a nonstandard transaction mined directly; standard relay caps the slot table at 2 B x ' + str(standard) + ' outputs. Liveness griefing of one deposit, not theft: BIP-341 sighashes commit to prevout amounts and scripts.',
        'v0_4': 'unaffected: wallet benchmark, not R6.20 or frozen R8 consensus text',
        'v0_5_blockers': ['SIT-BIP-0102 R5.7-g4 logged-vsize fix (Turn 600)', 'SIT-BIP-0103 S23-m distinct-body meter (Turn 609)'],
        'verify_cmd': VERIFY,
        'self_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(report, indent=1))
    print('PASS Red-Team packed slot-table audit: ' + core + '; mined ' + str(funding_bytes) + ' B / ' + str(outputs) + ' outputs at height 102; T613 packed peak sparse ' + str(sp_packed) + ' B dense ' + str(de_packed) + ' B; dictionary ' + str(sp_dict) + '/' + str(de_dict) + ' B; sorted pairs ' + str(sp_sorted) + '/' + str(de_sorted) + ' B; T613 accepted ' + str(over['stripped_bytes']) + ' B body; differential ' + str(diff['cases']) + '+8 cases 0 mismatches; Z3 3/3')


if __name__ == '__main__':
    main()
