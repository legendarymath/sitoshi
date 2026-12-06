"""Measure indexed compact-block repair with dependent PQ payments on private regtest.

Stock Core validates the block and the spends of experimental v2 witness programs.
The harness separately validates the committed public keys and liboqs authorizations.
The experimental transport operates in memory. All wire counts use v1 P2P envelopes.
"""
import base64
import hashlib
import heapq
import itertools
import json
import os
from pathlib import Path
import platform
import secrets
import shutil
import socket
import struct
import subprocess
import tempfile
import time
import urllib.error
import urllib.request
from collections import Counter, defaultdict
from contextlib import contextmanager
from dataclasses import dataclass

import oqs

N = 256
CHAINS = 64
BUDGET = 50_000
MASK = (1 << 64) - 1
SUITES = ('QRUOV-1q31L3-aes', 'QRUOV-1q127L3-aes', 'MAYO-2')
OUT = Path(__file__).resolve().parents[2] / 'benchmarks/pq_dependency_ordered_compact_relay.json'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(b):
    return hashlib.sha256(b).digest()


def double(b):
    return sha(sha(b))


def cs(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    if n <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', n)
    return b'\xff' + struct.pack('<Q', n)


def field(b):
    return cs(len(b)) + b


class Reader:
    def __init__(self, data):
        self.data = data
        self.pos = 0

    def take(self, n):
        end = self.pos + n
        require(end <= len(self.data), 'truncated wire field')
        result = self.data[self.pos:end]
        self.pos = end
        return result

    def count(self):
        first = self.take(1)[0]
        if first < 253:
            return first
        width = {253: 2, 254: 4, 255: 8}[first]
        n = int.from_bytes(self.take(width), 'little')
        require(cs(n)[0] == first, 'noncanonical CompactSize')
        return n

    def blob(self):
        return self.take(self.count())

    def end(self):
        require(self.pos == len(self.data), 'trailing bytes')


@dataclass(frozen=True)
class Tx:
    raw: bytes
    txid: bytes
    wid: bytes
    parents: tuple
    outputs: tuple
    stacks: tuple


def read_tx(r):
    start = r.pos
    version = r.take(4)
    witness = r.data[r.pos:r.pos + 2] == b'\x00\x01'
    if witness:
        r.take(2)
    body = r.pos
    parents = []
    for _ in range(r.count()):
        parents.append((r.take(32), int.from_bytes(r.take(4), 'little')))
        r.blob()
        r.take(4)
    outputs = tuple((int.from_bytes(r.take(8), 'little'), r.blob()) for _ in range(r.count()))
    body_end = r.pos
    stacks = tuple(tuple(r.blob() for _ in range(r.count())) for _ in parents) if witness else ()
    lock = r.take(4)
    raw = r.data[start:r.pos]
    return Tx(raw, double(version + r.data[body:body_end] + lock), double(raw), tuple(parents), outputs, stacks)


def parse_tx(raw):
    r = Reader(raw)
    tx = read_tx(r)
    r.end()
    return tx


def serialize(parent, index, outputs, stack=()):
    version = struct.pack('<I', 2)
    body = b'\x01' + parent + struct.pack('<I', index) + b'\x00' + b'\xff' * 4
    body += cs(len(outputs)) + b''.join(struct.pack('<Q', value) + field(script) for value, script in outputs)
    if stack:
        return version + b'\x00\x01' + body + cs(len(stack)) + b''.join(map(field, stack)) + bytes(4)
    return version + body + bytes(4)


def program(suite, pk):
    return b'\x52\x20' + sha(b'Sitoshi/dependency-relay/key/v1\x00' + field(suite.encode()) + pk)


def digest(bare, amount, script):
    return sha(b'Sitoshi/dependency-relay/payment/v1\x00' + struct.pack('<Q', amount) + field(script) + bare)


def topo(txs):
    by_id = {t.txid: t for t in txs}
    require(len(by_id) == len(txs), 'duplicate transaction')
    children = defaultdict(list)
    degree = Counter()
    for t in txs:
        for parent in {p for p, _ in t.parents if p in by_id}:
            children[parent].append(t.txid)
            degree[t.txid] += 1
    ready = [(t.wid, t.txid) for t in txs if degree[t.txid] == 0]
    heapq.heapify(ready)
    result = []
    while ready:
        _, key = heapq.heappop(ready)
        result.append(by_id[key])
        for child in children[key]:
            degree[child] -= 1
            if degree[child] == 0:
                heapq.heappush(ready, (by_id[child].wid, child))
    require(len(result) == len(txs), 'cyclic transaction graph')
    return result


def rotate(x, n):
    return ((x << n) | (x >> (64 - n))) & MASK


def siphash(key, message):
    k0, k1 = struct.unpack('<QQ', key)
    a, b, c, d = 0x736f6d6570736575 ^ k0, 0x646f72616e646f6d ^ k1, 0x6c7967656e657261 ^ k0, 0x7465646279746573 ^ k1

    def rounds(n):
        nonlocal a, b, c, d
        for _ in range(n):
            a = (a + b) & MASK
            b = rotate(b, 13) ^ a
            a = rotate(a, 32)
            c = (c + d) & MASK
            d = rotate(d, 16) ^ c
            a = (a + d) & MASK
            d = rotate(d, 21) ^ a
            c = (c + b) & MASK
            b = rotate(b, 17) ^ c
            c = rotate(c, 32)

    boundary = len(message) // 8 * 8
    words = [int.from_bytes(message[i:i + 8], 'little') for i in range(0, boundary, 8)]
    words.append(((len(message) & 255) << 56) | int.from_bytes(message[boundary:], 'little'))
    for word in words:
        d ^= word
        rounds(2)
        a ^= word
    c ^= 255
    rounds(4)
    return a ^ b ^ c ^ d


def ef_pack(ids):
    require(len(ids) == N and ids == sorted(set(ids)), 'expected 256 distinct sorted IDs')
    high = 0
    for i, v in enumerate(ids):
        high |= 1 << ((v >> 32) + i)
    return b''.join(struct.pack('<I', v & 0xffffffff) for v in ids) + high.to_bytes(64, 'little')


def ef_read(r):
    low = struct.unpack('<256I', r.take(1024))
    high = int.from_bytes(r.take(64), 'little')
    positions = [i for i in range(512) if high & (1 << i)]
    require(len(positions) == N and positions[-1] < 511, 'invalid high-bit table')
    ids = [((p - i) << 32) | low[i] for i, p in enumerate(positions)]
    require(ids == sorted(set(ids)), 'nonmonotone IDs')
    return ids


def envelope(cmd, payload):
    return bytes.fromhex('fabfb5da') + cmd.encode().ljust(12, b'\x00') + struct.pack('<I', len(payload)) + double(payload)[:4] + payload


def payload(frame, cmd):
    require(frame[:4] == bytes.fromhex('fabfb5da') and frame[4:16] == cmd.encode().ljust(12, b'\x00'), 'wrong envelope')
    body = frame[24:]
    require(len(body) == int.from_bytes(frame[16:20], 'little') and double(body)[:4] == frame[20:24], 'bad envelope')
    return Reader(body)


@contextmanager
def core():
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind must be on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-dep-relay-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        password = secrets.token_hex(24)
        args = [binary, '-regtest', '-datadir=' + directory, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', '-rpcuser=bench', '-rpcpassword=' + password, '-printtoconsole=0']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        auth = 'Basic ' + base64.b64encode(('bench:' + password).encode()).decode()

        def rpc(method, *params):
            data = json.dumps({'jsonrpc': '1.0', 'id': 'relay', 'method': method, 'params': params}).encode()
            req = urllib.request.Request(f'http://127.0.0.1:{port}/', data, {'Authorization': auth, 'Content-Type': 'application/json'})
            try:
                with urllib.request.urlopen(req, timeout=90) as response:
                    answer = json.load(response)
            except urllib.error.HTTPError as exc:
                raise RuntimeError(f'{method}: {exc.read(4096)!r}') from exc
            require(answer['error'] is None, str(answer['error']))
            return answer['result']

        try:
            for _ in range(300):
                require(proc.poll() is None, 'private bitcoind exited during startup')
                try:
                    rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    time.sleep(0.1)
            else:
                raise RuntimeError('private regtest startup timed out')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                except Exception:
                    proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


def mine_fixture(rpc):
    enabled = set(oqs.get_enabled_sig_mechanisms())
    require(set(SUITES) <= enabled, 'required exact liboqs profile missing')
    desc = rpc('getdescriptorinfo', 'raw(51)')['descriptor']
    first = rpc('generatetodescriptor', 101, desc)[0]
    coin = rpc('getblock', first, 2)['tx'][0]
    coin_index = next(v['n'] for v in coin['vout'] if v['scriptPubKey']['hex'] == '51')
    from decimal import Decimal
    available = int(Decimal(str(coin['vout'][coin_index]['value'])) * 100_000_000)
    amount = (available - 10000) // CHAINS
    suites = [SUITES[0]] * 148 + [SUITES[1]] + [SUITES[2]] * 107
    signers, keys = [], []
    try:
        for suite in suites:
            signer = oqs.Signature(suite)
            signers.append(signer)
            keys.append(signer.generate_keypair())
        scripts = [program(s, k) for s, k in zip(suites, keys)]
        require(len(set(scripts)) == N, 'duplicate payment key commitment')
        fund = parse_tx(serialize(bytes.fromhex(coin['txid'])[::-1], coin_index, [(amount, scripts[i]) for i in range(CHAINS)]))
        rpc('generateblock', desc, [fund.raw.hex()])
        prevs = [(fund.txid, i) for i in range(CHAINS)]
        txs, suite_by_id = [], {}
        for i in range(N):
            level, chain = divmod(i, CHAINS)
            prev, idx = prevs[chain]
            value = amount - level * 1000
            next_script = scripts[(i + CHAINS) % N]
            outputs = [(value - 1000, next_script)]
            bare = serialize(prev, idx, outputs)
            sig = signers[i].sign(digest(bare, value, scripts[i]))
            tx = parse_tx(serialize(prev, idx, outputs, (sig, keys[i])))
            txs.append(tx)
            suite_by_id[tx.txid] = suites[i]
            prevs[chain] = tx.txid, 0
    finally:
        for signer in signers:
            signer.free()
    ordered = topo(txs)
    require([t.txid for t in ordered] == [t.txid for t in topo(list(reversed(txs)))], 'order depends on arrival')
    coins = {(fund.txid, i): out for i, out in enumerate(fund.outputs)}
    for t in ordered:
        prev, index = t.parents[0]
        value, script = coins.pop((prev, index))
        sig, pk = t.stacks[0]
        suite = suite_by_id[t.txid]
        require(program(suite, pk) == script, 'wrong committed key')
        msg = digest(serialize(prev, index, t.outputs), value, script)
        with oqs.Signature(suite) as verifier:
            require(verifier.verify(msg, sig, pk), 'invalid payment authorization')
        coins[t.txid, 0] = t.outputs[0]
    bh = rpc('generateblock', desc, [t.raw.hex() for t in ordered])['hash']
    raw = bytes.fromhex(rpc('getblock', bh, 0))
    info = rpc('getblock', bh, 1)
    r = Reader(raw)
    header = r.take(80)
    require(r.count() == N + 1 and double(header)[::-1].hex() == bh, 'block header or count')
    cb = read_tx(r)
    mined = [read_tx(r) for _ in range(N)]
    r.end()
    require([t.raw for t in ordered] == [t.raw for t in mined], 'Core block order mismatch')
    require(info['weight'] <= 4_000_000, 'block weight')
    return header, cb, mined, raw, suite_by_id, info['weight'], rpc('getnetworkinfo')['subversion']


def evaluate(mode, header, cb, mined, raw, suites):
    stock = mode == 'bip152_v2'
    sorted_ids = mode == 'dependency_ef40'
    cmd = 'cmpctblock' if stock else ('pqdepef' if sorted_ids else 'pqdepplain')
    reqcmd, replycmd = ('getblocktxn', 'blocktxn') if stock else ('pqgetdep', 'pqdeptxs')
    nonce = bytes(8)
    sipkey = sha(header + nonce)[:16]

    def sid(t):
        if stock:
            return siphash(sipkey, t.wid) & ((1 << 48) - 1)
        return int.from_bytes(t.wid[:5], 'big')

    slots = sorted(mined, key=sid) if sorted_ids else mined
    ids = [sid(t) for t in slots]
    require(len(set(ids)) == N, 'short-ID ambiguity in benchmark fixture; full-block fallback required')
    width = 6 if stock else 5
    table = ef_pack(ids) if sorted_ids else b''.join(i.to_bytes(width, 'little') for i in ids)
    # Both custom modes omit the BIP152 nonce because their IDs use wtxid prefixes.
    announcement = envelope(cmd, header + (nonce if stock else b'') + cs(N) + table + b'\x01\x00' + cb.raw)
    a = payload(announcement, cmd)
    recv_header = a.take(80)
    if stock:
        require(a.take(8) == nonce, 'nonce mismatch')
    require(a.count() == N, 'announcement count')
    decoded = ef_read(a) if sorted_ids else [int.from_bytes(a.take(width), 'little') for _ in range(N)]
    require(decoded == ids and a.count() == 1 and a.count() == 0, 'announcement decode')
    recv_cb = read_tx(a)
    a.end()
    block_id = double(recv_header)

    def request(pair):
        i, j = pair
        # Slot zero is the prefilled coinbase in every mode.
        return envelope(reqcmd, block_id + cs(2) + cs(i + 1) + cs(j - i - 1))

    def replay(pair):
        req = request(pair)
        q = payload(req, reqcmd)
        require(q.take(32) == block_id and q.count() == 2, 'request header')
        first = q.count() - 1
        second = first + 1 + q.count()
        q.end()
        require((first, second) == pair, 'differential request indexes')
        reply = envelope(replycmd, block_id + cs(2) + slots[first].raw + slots[second].raw)
        cache = {ids[i]: slots[i] for i in range(N) if i not in pair}
        p = payload(reply, replycmd)
        require(p.take(32) == block_id and p.count() == 2, 'reply header')
        for i in pair:
            tx = read_tx(p)
            require(sid(tx) == decoded[i], 'reply ID')
            cache[decoded[i]] = tx
        p.end()
        arrivals = [cache[key] for key in decoded]
        restored = topo(arrivals) if sorted_ids else arrivals
        rebuilt = recv_header + cs(N + 1) + recv_cb.raw + b''.join(t.raw for t in restored)
        require(rebuilt == raw, 'reconstructed block differs from Core')
        return len(announcement) + len(req) + len(reply)

    # Measure each transaction contribution once. The indexed reply concatenates
    # the two canonical transactions with no per-transaction length field.
    reply_fixed = len(envelope(replycmd, block_id + cs(2)))
    request_fixed = len(envelope(reqcmd, block_id + cs(2)))
    lens = [len(t.raw) for t in slots]
    positions = {t.txid: i for i, t in enumerate(slots)}
    fit = Counter()
    counts = Counter()
    examples = {}
    smallest, largest = (10**12, ()), (-1, ())
    for i, j in itertools.combinations(range(N), 2):
        size = len(announcement) + request_fixed + len(cs(i + 1)) + len(cs(j - i - 1)) + reply_fixed + lens[i] + lens[j]
        group = ' + '.join(sorted((suites[slots[i].txid], suites[slots[j].txid])))
        counts[group] += 1
        fit[group] += int(size <= BUDGET)
        examples.setdefault(group, (i, j))
        smallest = min(smallest, (size, (i, j)))
        largest = max(largest, (size, (i, j)))
    edge_pairs = [tuple(sorted((i, positions[p]))) for i, t in enumerate(slots) for p, _ in t.parents if p in positions]
    require(len(edge_pairs) == 192 and sum(counts.values()) == 32640, 'fixture coverage')
    cases = set(examples.values()) | {smallest[1], largest[1], (0, 255), (253, 255)} | set(edge_pairs[::16])
    for i, j in sorted(cases):
        actual = replay((i, j))
        expected = len(announcement) + request_fixed + len(cs(i + 1)) + len(cs(j - i - 1)) + reply_fixed + lens[i] + lens[j]
        require(actual == expected, 'wire count disagrees with replay')
    return {'mode': mode, 'announcement_B': len(announcement), 'table_B': len(table), 'pairs': sum(counts.values()), 'pairs_within_budget': sum(fit.values()), 'min_exchange_B': smallest[0], 'max_exchange_B': largest[0], 'worst_margin_B': BUDGET - largest[0], 'exact_block_replays': len(cases), 'by_missing_suites': {g: {'pairs': counts[g], 'within_budget': fit[g]} for g in sorted(counts)}}


def main():
    require(siphash(bytes(range(16)), b'') == 0x726fdb47dd0e0e31, 'empty SipHash vector')
    require(siphash(bytes(range(16)), bytes(range(15))) == 0xa129ca6149be45e5, 'SipHash tail vector')
    require(siphash(bytes(range(16)), bytes(range(32))) == 0x7127512f72f27cce, 'wtxid-length SipHash vector')
    boundary_ids = [0] + list(range(1, 255)) + [(1 << 40) - 1]
    r = Reader(ef_pack(boundary_ids))
    require(ef_read(r) == boundary_ids, 'Elias–Fano endpoints')
    r.end()
    with core() as rpc:
        header, cb, txs, raw, suites, weight, core_version = mine_fixture(rpc)
    lex = {t.txid: i for i, t in enumerate(sorted(txs, key=lambda t: t.wid))}
    inversions = sum(lex[p] > lex[t.txid] for t in txs for p, _ in t.parents if p in lex)
    panels = [evaluate(mode, header, cb, txs, raw, suites) for mode in ('bip152_v2', 'plain40', 'dependency_ef40')]
    require(panels[1]['table_B'] - panels[2]['table_B'] == 192, 'five-byte table control')
    report = {'status': 'PASS', 'core': core_version, 'liboqs': oqs.oqs_version(), 'platform': platform.machine(), 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'block_hash': double(header)[::-1].hex(), 'block_weight_WU': weight, 'budget_B': BUDGET, 'payments': N, 'chains': CHAINS, 'in_block_edges': 192, 'edges_reversed_by_flat_wtxid_sort': inversions, 'verified_pq_authorizations': N, 'suite_counts': dict(Counter(suites.values())), 'panels': panels, 'scope': 'One private Core block. Experimental v2 witness carriers and harness-checked signatures. Indexed repair over in-memory v1 envelopes, including announcement, request and reply. Receiver cache contains all other payments and no unrelated transactions. The experimental miner selects the smallest available raw wtxid among dependency-ready payments. Eligibility of arbitrary miner order, mempool policy, socket latency and parity repair are outside this receipt.'}
    OUT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=OUT.parent, delete=False, encoding='utf-8') as f:
        temp = f.name
        json.dump(report, f, indent=2, sort_keys=True)
        f.write('\n')
    os.replace(temp, OUT)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + OUT.name, 'block_hash': report['block_hash'], 'weight_WU': weight, 'edges_reversed_by_flat_sort': inversions, 'panels': panels}, sort_keys=True))


if __name__ == '__main__':
    main()
