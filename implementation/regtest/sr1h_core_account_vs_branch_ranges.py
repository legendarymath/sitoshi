"""Measure Core descriptor range expansion from an account or a prederived branch.

Run from the repository root. Only deterministic synthetic public descriptors are
sent to an isolated, unfunded regtest node. BITCOIND may name a local binary.
"""
import base64
import ctypes
import hashlib
import hmac
import http.client
import json
import os
import platform
import random
import shutil
import socket
import statistics
import subprocess
import tempfile
import time
from pathlib import Path


P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
COUNTS = (1, 23, 255)
TRIALS = 8
DATASET = Path(__file__).resolve().parents[2] / 'benchmarks/sr1h_core_account_vs_branch_ranges.json'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def process_cpu_clock_id(pid):
    """Get the Linux process-wide CPU clock for a live child PID."""
    get_clock_id = ctypes.CDLL(None).clock_getcpuclockid
    get_clock_id.argtypes = (ctypes.c_int, ctypes.POINTER(ctypes.c_int))
    get_clock_id.restype = ctypes.c_int
    clock_id = ctypes.c_int()
    error = get_clock_id(pid, ctypes.byref(clock_id))
    if error != 0:
        raise OSError(error, f'clock_getcpuclockid({pid}): {os.strerror(error)}')
    return clock_id.value


def sha(data):
    return hashlib.sha256(data).digest()


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    slope = (3*x*x * pow(2*y, -1, P) if x == u else (v-y) * pow(u-x, -1, P)) % P
    z = (slope*slope - x - u) % P
    return z, (slope*(x-z) - y) % P


def point(k):
    require(0 < k < N, 'invalid fixture scalar')
    base, result = G, None
    while k:
        if k & 1:
            result = add(result, base)
        base = add(base, base)
        k >>= 1
    return result


def compressed(k):
    x, y = point(k)
    return bytes([2 + (y & 1)]) + x.to_bytes(32, 'big')


def child(k, chain, index):
    msg = compressed(k) + index.to_bytes(4, 'big')
    digest = hmac.digest(chain, msg, 'sha512')
    left = int.from_bytes(digest[:32], 'big')
    result = (k + left) % N
    require(index < 2**31 and left < N and result != 0, 'invalid fixture child')
    return result, digest[32:]


def tpub(k, chain, depth, fingerprint, index):
    payload = (bytes.fromhex('043587cf') + bytes([depth]) + fingerprint +
               index.to_bytes(4, 'big') + chain + compressed(k))
    require(len(payload) == 78, 'invalid extended key length')
    data = payload + sha(sha(payload))[:4]
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    value = int.from_bytes(data, 'big')
    digits = []
    while value:
        value, digit = divmod(value, 58)
        digits.append(alphabet[digit])
    return ''.join(reversed(digits))


def expected_script(k, chain, index):
    leaf, _ = child(k, chain, index)
    x, y = point(leaf)
    tag = sha(b'TapTweak')
    tweak = int.from_bytes(sha(tag + tag + x.to_bytes(32, 'big')), 'big')
    require(tweak < N, 'invalid fixture tweak')
    even_scalar = N-leaf if y & 1 else leaf
    output_x, _ = point((even_scalar + tweak) % N)
    return '5120' + output_x.to_bytes(32, 'big').hex()


class RPC:
    def __init__(self, port, cookie):
        self.conn = http.client.HTTPConnection('127.0.0.1', port, timeout=60)
        auth = base64.b64encode(cookie.encode()).decode()
        self.headers = {'Content-Type': 'application/json', 'Authorization': 'Basic ' + auth}

    def batch(self, requests):
        body = [{'jsonrpc': '1.0', 'id': i, 'method': method, 'params': params}
                for i, (method, params) in enumerate(requests)]
        self.conn.request('POST', '/', json.dumps(body), self.headers)
        response = self.conn.getresponse()
        data = response.read()
        require(response.status == 200, 'Core HTTP status ' + str(response.status))
        items = json.loads(data)
        require(isinstance(items, list) and len(items) == len(requests), 'wrong RPC batch size')
        ordered = sorted(items, key=lambda item: item['id'])
        for i, item in enumerate(ordered):
            require(item['id'] == i and item.get('error') is None, 'Core RPC error ' + str(item.get('error')))
        return [item['result'] for item in ordered]

    def call(self, method, *params):
        return self.batch([(method, list(params))])[0]


def fixtures(rpc):
    result = []
    for account in range(4):
        label = b'Sitoshi/SR1H/descriptor-range/v1/' + bytes([account])
        scalar = 1 + int.from_bytes(sha(label + b'key'), 'big') % (N-1)
        chain = sha(label + b'chain')
        # Synthetic account metadata. No seed or hardened ancestry is asserted.
        account_key = tpub(scalar, chain, 3, sha(label + b'parent')[:4], 2**31 + account)
        fingerprint = hashlib.new('ripemd160', sha(compressed(scalar))).digest()[:4]
        for branch in (0, 1):
            k, cc = child(scalar, chain, branch)
            branch_key = tpub(k, cc, 4, fingerprint, branch)
            templates = {'account': f'tr({account_key}/{branch}/*)', 'branch': f'tr({branch_key}/*)'}
            row = {'account_id': account, 'branch_id': branch, 'scalar': k, 'chain': cc}
            for arm, template in templates.items():
                info = rpc.call('getdescriptorinfo', template)
                require(info['isrange'] and not info['hasprivatekeys'], 'expected public ranged descriptor')
                row[arm] = template + '#' + info['checksum']
            result.append(row)
    return result


def run_panel(rpc, pid):
    require(rpc.call('getblockchaininfo')['chain'] == 'regtest', 'wrong chain')
    version = rpc.call('getnetworkinfo')['subversion']
    rows = fixtures(rpc)
    clock = process_cpu_clock_id(pid)
    timer = lambda: time.clock_gettime_ns(clock)
    rng = random.Random(5011822)
    records = []
    checked = 0
    # Warm both methods, the RPC connection and the node's EC implementation.
    for arm in ('account', 'branch'):
        rpc.batch([('deriveaddresses', [f[arm], [0, 2]]) for f in rows])
    for trial in range(TRIALS):
        sizes = list(COUNTS)
        rng.shuffle(sizes)
        for n in sizes:
            order = list(range(len(rows)))
            rng.shuffle(order)
            start = 1024 + 16384 * COUNTS.index(n) + 512 * trial
            end = start + n - 1
            sequence = ['account', 'branch', 'branch', 'account']
            if (trial + COUNTS.index(n)) % 2:
                sequence.reverse()
                sequence = ['branch' if arm == 'account' else 'account' for arm in sequence]
            queries = {arm: [('deriveaddresses', [rows[i][arm], [start, end]]) for i in order]
                       for arm in ('account', 'branch')}
            raw = {'account': [], 'branch': []}
            expected = None
            for arm in sequence:
                before = timer()
                actual = rpc.batch(queries[arm])
                elapsed = timer() - before
                require(elapsed > 0, 'invalid Core CPU clock sample')
                raw[arm].append(elapsed)
                require(all(isinstance(v, list) and len(v) == n for v in actual), 'short descriptor range')
                if expected is None:
                    expected = actual
                else:
                    require(actual == expected, 'account and branch expansion disagree or replay changed')
            # Catch cross-fixture substitution, stale range results and wrong Taproot parity.
            require(len({a for vector in expected for a in vector}) == len(rows)*n, 'duplicate fixture address')
            selected = rows[trial % len(rows)]
            vector = expected[order.index(trial % len(rows))]
            for offset in sorted({0, n-1}):
                address = rpc.call('validateaddress', vector[offset])
                script = expected_script(selected['scalar'], selected['chain'], start + offset)
                require(address['isvalid'] and address['scriptPubKey'] == script, 'private-path Taproot oracle mismatch')
                checked += 1
            delta = (sum(raw['account']) - sum(raw['branch'])) / (2 * len(rows))
            records.append({'trial': trial, 'count': n, 'start_index': start, 'fixture_order': order,
                            'arm_order': sequence, 'core_batch_cpu_ns': raw,
                            'account_minus_branch_ns_per_descriptor': delta,
                            'address_vectors_sha256': sha(json.dumps(expected, separators=(',', ':')).encode()).hex()})
    panels = []
    for n in COUNTS:
        subset = [r for r in records if r['count'] == n]
        require(len(subset) == TRIALS and sum(r['arm_order'][0] == 'account' for r in subset) == TRIALS//2,
                'imbalanced timing panel')
        deltas = [r['account_minus_branch_ns_per_descriptor'] for r in subset]
        summary = {'claim_count': n, 'median_account_minus_branch_ns_per_descriptor': statistics.median(deltas),
                   'positive_difference_trials': sum(d > 0 for d in deltas)}
        for arm in ('account', 'branch'):
            values = [r['core_batch_cpu_ns'][arm] for r in subset]
            summary[arm + '_median_ns_per_descriptor'] = statistics.median(sum(v)/(2*len(rows)) for v in values)
            summary[arm + '_median_repeat_gap_ns_per_descriptor'] = statistics.median(abs(v[0]-v[1])/len(rows) for v in values)
        panels.append(summary)
    by_pair = {(r['trial'], r['count']): r['account_minus_branch_ns_per_descriptor'] for r in records}
    slopes = [(by_pair[t, 255]-by_pair[t, 1])/254 for t in range(TRIALS)]
    return {'status': 'PASS', 'core': version, 'system': platform.uname()._asdict(),
            'core_cpu_affinity': sorted(os.sched_getaffinity(pid)), 'clock': 'bitcoind process CPU nanoseconds',
            'scope': 'Core descriptor parsing, range expansion, address encoding and server RPC handling. The paired difference includes any parsing or caching differences. It does not establish an EC operation count, a consensus surcharge or complete receiver time.',
            'fixtures': [{k: f[k] for k in ('account_id', 'branch_id', 'account', 'branch')} for f in rows],
            'private_oracle_script_checks': checked, 'panels': panels, 'trials': records,
            'difference_growth_ns_per_extra_address_1_to_255': slopes,
            'median_difference_growth_ns_per_extra_address': statistics.median(slopes)}


def benchmark():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    require(binary, 'bitcoind is required on PATH or in BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sr1h-core-ranges-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-daemon=0', '-server=1', '-listen=0', '-connect=0', '-listenonion=0',
                '-discover=0', '-dnsseed=0', '-par=1', '-rpcthreads=1', '-printtoconsole=0',
                '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', f'-datadir={tmp}']
        affinity = os.sched_getaffinity(0)
        os.sched_setaffinity(0, {min(affinity)})
        try:
            node = subprocess.Popen(args, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        finally:
            os.sched_setaffinity(0, affinity)
        rpc = None
        try:
            cookie = Path(tmp, 'regtest', '.cookie')
            deadline = time.monotonic() + 45
            while time.monotonic() < deadline:
                require(node.poll() is None, 'isolated bitcoind exited during startup')
                try:
                    rpc = RPC(port, cookie.read_text().strip())
                    rpc.call('getblockchaininfo')
                    break
                except (OSError, RuntimeError, http.client.HTTPException):
                    if rpc:
                        rpc.conn.close()
                    time.sleep(0.1)
            else:
                raise RuntimeError('isolated regtest RPC startup timed out')
            result = run_panel(rpc, node.pid)
        finally:
            if rpc:
                rpc.conn.close()
            if node.poll() is None:
                node.terminate()
            try:
                node.wait(timeout=20)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()
                raise RuntimeError('isolated regtest node exceeded shutdown timeout')
    return result


def main():
    result = benchmark()
    require(len(result['trials']) == TRIALS*len(COUNTS) and result['private_oracle_script_checks'] == 40,
            'incomplete benchmark dataset')
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, prefix=DATASET.stem+'-', delete=False) as out:
        tmp = Path(out.name)
        try:
            json.dump(result, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            tmp.unlink(missing_ok=True)
            raise
    try:
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': 'benchmarks/' + DATASET.name,
                      'core': result['core'], 'panels': result['panels'],
                      'median_difference_growth_ns_per_extra_address': result['median_difference_growth_ns_per_extra_address'],
                      'private_oracle_script_checks': result['private_oracle_script_checks']}))


if __name__ == '__main__':
    main()
