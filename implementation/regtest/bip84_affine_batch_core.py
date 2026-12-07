"""Time private BIP84 deposit derivation with three OpenSSL point conversion schedules.

Run on Linux with Python 3.12, libcrypto and bitcoind on PATH. All keys derive
from the public fixture string below. Timings include Python, HMAC, native EC
operations and script hashing. Core runs separately to build the script oracle.
"""
import base64
import ctypes as c
import ctypes.util
import hashlib
import hmac
import itertools
import json
import os
import platform
import shutil
import socket
import statistics
import subprocess
import tempfile
import time
import urllib.request
from contextlib import ExitStack, contextmanager
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'bip84_affine_batch_core.json'
SEED = hashlib.sha512(b'Sitoshi public BIP84 affine batch fixture v1').digest()
ORDER = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
HARD = 1 << 31
MODES = ('direct', 'affine_single', 'affine_64')
SIZES = (1, 16, 64, 256)
WINDOW = 64


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha256(data):
    return hashlib.sha256(data).digest()


def master():
    digest = hmac.digest(b'Bitcoin seed', SEED, 'sha512')
    scalar = int.from_bytes(digest[:32], 'big')
    need(0 < scalar < ORDER, 'invalid fixture master')
    return scalar, digest[32:]


def child(parent, index, prefix):
    scalar, chain = parent
    digest = hmac.digest(chain, prefix + index.to_bytes(4, 'big'), 'sha512')
    tweak = int.from_bytes(digest[:32], 'big')
    result = (scalar + tweak) % ORDER
    need(tweak < ORDER and result != 0, 'invalid child on designated fixture path')
    return result, digest[32:]


def hardened(parent, index):
    return child(parent, HARD + index, b'\x00' + parent[0].to_bytes(32, 'big'))


def testnet_master_xprv():
    scalar, chain = master()
    payload = bytes.fromhex('04358394') + bytes(9) + chain + b'\x00' + scalar.to_bytes(32, 'big')
    need(len(payload) == 78, 'master key serialization')
    value = int.from_bytes(payload + sha256(sha256(payload))[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    digits = []
    while value:
        value, digit = divmod(value, 58)
        digits.append(alphabet[digit])
    return ''.join(reversed(digits))


class Curve:
    def __init__(self, lifetime):
        name = ctypes.util.find_library('crypto')
        need(name, 'libcrypto not found')
        self.lib = c.CDLL(name)
        ptr = c.c_void_p
        size = c.c_size_t

        def bind(symbol, result, *args):
            fun = getattr(self.lib, symbol)
            fun.argtypes = list(args)
            fun.restype = result
            return fun

        version = bind('OpenSSL_version', c.c_char_p, c.c_int)
        self.version = version(0).decode()
        nid = bind('OBJ_txt2nid', c.c_int, c.c_char_p)(b'secp256k1')
        free_group = bind('EC_GROUP_free', None, ptr)
        free_ctx = bind('BN_CTX_free', None, ptr)
        self.group = bind('EC_GROUP_new_by_curve_name', ptr, c.c_int)(nid)
        need(self.group, 'EC_GROUP_new_by_curve_name')
        lifetime.callback(free_group, self.group)
        self.ctx = bind('BN_CTX_new', ptr)()
        need(self.ctx, 'BN_CTX_new')
        lifetime.callback(free_ctx, self.ctx)
        self.point_new = bind('EC_POINT_new', ptr, ptr)
        self.point_free = bind('EC_POINT_free', None, ptr)
        self.bn_import = bind('BN_bin2bn', ptr, c.c_char_p, c.c_int, ptr)
        self.bn_free = bind('BN_clear_free', None, ptr)
        self.mul = bind('EC_POINT_mul', c.c_int, ptr, ptr, ptr, ptr, ptr, ptr)
        self.affine = bind('EC_POINTs_make_affine', c.c_int, ptr, size, c.POINTER(ptr), ptr)
        self.encode = bind('EC_POINT_point2oct', size, ptr, ptr, c.c_int, ptr, size, ptr)

    def public_keys(self, scalars, mode):
        need(mode in MODES, 'unknown conversion schedule')
        output = []
        for start in range(0, len(scalars), WINDOW):
            with ExitStack() as lifetime:
                points = []
                for scalar in scalars[start:start + WINDOW]:
                    point = self.point_new(self.group)
                    need(point, 'EC_POINT_new')
                    lifetime.callback(self.point_free, point)
                    number = self.bn_import(scalar.to_bytes(32, 'big'), 32, None)
                    need(number, 'BN_bin2bn')
                    try:
                        need(self.mul(self.group, point, number, None, None, self.ctx) == 1, 'EC_POINT_mul')
                    finally:
                        self.bn_free(number)
                    points.append(point)
                if mode != 'direct':
                    width = 1 if mode == 'affine_single' else WINDOW
                    for offset in range(0, len(points), width):
                        chunk = points[offset:offset + width]
                        array = (c.c_void_p * len(chunk))(*chunk)
                        need(self.affine(self.group, len(chunk), array, self.ctx) == 1, 'EC_POINTs_make_affine')
                buf = c.create_string_buffer(33)
                for point in points:
                    need(self.encode(self.group, point, 2, buf, 33, self.ctx) == 33, 'compressed SEC1 encoding')
                    output.append(buf.raw)
        return output


def paths(layout, count):
    if layout == 'shared':
        return [(0, i % 2, i // 2) for i in range(count)]
    return [(i, i % 2, 0) for i in range(count)]


def derive(curve, requests, mode):
    prefix = hardened(hardened(master(), 84), 1)
    accounts = {a: hardened(prefix, a) for a in sorted({a for a, _, _ in requests})}
    acct_keys = dict(zip(accounts, curve.public_keys([v[0] for v in accounts.values()], mode), strict=True))
    branches = {(a, b): child(accounts[a], b, acct_keys[a]) for a, b in sorted({(a, b) for a, b, _ in requests})}
    branch_keys = dict(zip(branches, curve.public_keys([v[0] for v in branches.values()], mode), strict=True))
    leaves = [child(branches[a, b], i, branch_keys[a, b])[0] for a, b, i in requests]
    keys = curve.public_keys(leaves, mode)
    return [b'\x00\x14' + hashlib.new('ripemd160', sha256(key)).digest() for key in keys]


class Rpc:
    def __init__(self, port, cookie):
        self.url = f'http://127.0.0.1:{port}/'
        token = base64.b64encode(cookie.read_bytes().strip()).decode()
        self.headers = {'Authorization': 'Basic ' + token, 'Content-Type': 'application/json'}
        self.opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    def batch(self, method, params):
        output = []
        for start in range(0, len(params), 32):
            calls = [{'jsonrpc': '1.0', 'id': i, 'method': method, 'params': p}
                     for i, p in enumerate(params[start:start + 32])]
            req = urllib.request.Request(self.url, data=json.dumps(calls).encode(), headers=self.headers)
            with self.opener.open(req, timeout=30) as response:
                rows = json.load(response)
            indexed = {row['id']: row for row in rows}
            need(len(rows) == len(calls) and set(indexed) == set(range(len(calls))), 'Core batch IDs')
            for i in range(len(calls)):
                row = indexed[i]
                need(row.get('error') is None, f'Core {method} failed: {row.get("error")}')
                output.append(row['result'])
        return output


@contextmanager
def isolated_core():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    need(binary, 'bitcoind not found')
    with tempfile.TemporaryDirectory(prefix='sitoshi-affine-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cmd = [binary, '-regtest', '-server', '-listen=0', '-connect=0', '-discover=0',
               '-dnsseed=0', '-disablewallet', '-printtoconsole=0', f'-datadir={datadir}',
               '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}']
        with subprocess.Popen(cmd, stdout=subprocess.DEVNULL) as proc:
            try:
                cookie = Path(datadir) / 'regtest' / '.cookie'
                deadline = time.monotonic() + 30
                last_error = None
                while time.monotonic() < deadline:
                    need(proc.poll() is None, 'isolated bitcoind exited during startup')
                    if cookie.is_file():
                        try:
                            rpc = Rpc(port, cookie)
                            info = rpc.batch('getblockchaininfo', [[]])[0]
                            break
                        except (OSError, RuntimeError) as exc:
                            last_error = exc
                    time.sleep(0.1)
                else:
                    raise RuntimeError(f'Core startup timed out: {last_error}')
                need(info['chain'] == 'regtest', 'unexpected Core chain')
                yield rpc
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def core_scripts(rpc, requests):
    grouped = {}
    for a, b, i in requests:
        grouped.setdefault((a, b), set()).add(i)
    root = testnet_master_xprv()
    descriptors = [f'wpkh({root}/84h/1h/{a}h/{b}/*)' for a, b in grouped]
    infos = rpc.batch('getdescriptorinfo', [[desc] for desc in descriptors])
    params = []
    for desc, info, indices in zip(descriptors, infos, grouped.values(), strict=True):
        need(indices == set(range(max(indices) + 1)), 'noncontiguous oracle range')
        params.append([desc + '#' + info['checksum'], [0, max(indices)]])
    rows = rpc.batch('deriveaddresses', params)
    addresses = {(a, b, i): addr for (a, b), row in zip(grouped, rows, strict=True) for i, addr in enumerate(row)}
    need(set(addresses) == set(requests), 'Core returned unexpected child range')
    checks = rpc.batch('validateaddress', [[addresses[path]] for path in requests])
    need(all(item['isvalid'] and item['witness_version'] == 0 for item in checks), 'invalid regtest address')
    scripts = [bytes.fromhex(item['scriptPubKey']) for item in checks]
    need(all(len(sc) == 22 and sc.startswith(b'\x00\x14') for sc in scripts), 'unexpected witness program')
    return scripts


def measure(curve, layout, expected):
    requests = paths(layout, len(expected))
    orders = list(itertools.permutations(MODES))
    for mode in MODES:
        need(derive(curve, requests, mode) == expected, 'warm-up disagrees with Core')
    rounds = []
    for order in orders:
        samples = {}
        for mode in order:
            start = time.thread_time_ns()
            scripts = derive(curve, requests, mode)
            elapsed = time.thread_time_ns() - start
            need(scripts == expected and elapsed > 0, 'timed derivation disagrees with Core or timer failed')
            samples[mode] = elapsed
        rounds.append({'order': list(order), 'cpu_ns': samples})
    times = [row['cpu_ns'] for row in rounds]
    ratios = [row['affine_64'] / row['direct'] for row in times]
    return {'layout': layout, 'deposits': len(requests), 'script_sha256': sha256(b''.join(expected)).hex(),
            'native_points_by_depth': [len({a for a, _, _ in requests}), len({(a, b) for a, b, _ in requests}), len(requests)],
            'rounds': rounds, 'median_ms': {m: statistics.median(r[m] for r in times) / 1e6 for m in MODES},
            'paired_batch_over_direct': ratios, 'median_paired_batch_over_direct': statistics.median(ratios),
            'batch_faster_pairs': sum(r < 1 for r in ratios)}


def main():
    with isolated_core() as rpc:
        version = rpc.batch('getnetworkinfo', [[]])[0]['version']
        oracle = {layout: core_scripts(rpc, paths(layout, max(SIZES))) for layout in ('shared', 'distinct')}
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    need(os.sched_getaffinity(0) == {cpu}, 'CPU affinity')
    generator_x = bytes.fromhex('79be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
    expected_parity = [bytes([2]) + generator_x, bytes([3]) + generator_x, bytes([2]) + generator_x]
    with ExitStack() as lifetime:
        curve = Curve(lifetime)
        for mode in MODES:
            need(curve.public_keys([1, ORDER - 1, 1], mode) == expected_parity, 'point sign or ordering error')
        panels = [measure(curve, layout, oracle[layout][:n]) for n in SIZES for layout in oracle]
        result = {'status': 'verified', 'fixture_seed_hex': SEED.hex(), 'core_version': version,
                  'openssl': curve.version, 'platform': platform.platform(), 'python': platform.python_version(),
                  'pinned_cpu': cpu, 'point_window': WINDOW, 'clock': 'thread_time_ns', 'panels': panels,
                  'scope': 'Warm cleartext seed-to-script CPU. All modes use the same private derivation and point window. Core checks every script from the fixture master extended key. No proof generation, block connection or internal inversion count measured.'}
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, delete=False) as out:
        temp = Path(out.name)
        try:
            json.dump(result, out, indent=2, allow_nan=False)
            out.write('\n')
            out.flush()
            os.fsync(out.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        need(json.loads(temp.read_text(encoding='utf-8')) == result, 'dataset round trip')
        os.replace(temp, DATA)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'status': 'verified', 'dataset': str(DATA.relative_to(ROOT)), 'core': version,
                      'openssl': result['openssl'], 'panels': [{k: p[k] for k in ('layout', 'deposits', 'median_ms', 'median_paired_batch_over_direct', 'batch_faster_pairs')} for p in panels]}))


if __name__ == '__main__':
    main()
