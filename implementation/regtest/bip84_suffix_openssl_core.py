"""Time cleartext BIP84 seed-to-script derivation on synthetic regtest deposits."""
import argparse
import base64
import ctypes as C
import ctypes.util
import hashlib
import hmac
import http.client
import json
import os
import platform
import socket
import statistics
import subprocess
import sys
import tempfile
import time
from contextlib import ExitStack, contextmanager
from pathlib import Path


ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
HARD = 1 << 31
SEED = bytes(range(64))
WIDTHS = (1, 16, 64, 256)
MODES = ('private', 'public')


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


class Curve:
    """Reusable OpenSSL scratch. Both schedules cache compressed parent keys."""

    def __init__(self, resources):
        name = ctypes.util.find_library('crypto') or 'libcrypto.so'
        self.lib = C.CDLL(name)
        ptr, integer, size = C.c_void_p, C.c_int, C.c_size_t
        signatures = {
            'OpenSSL_version': (C.c_char_p, [integer]),
            'OBJ_txt2nid': (integer, [C.c_char_p]),
            'EC_GROUP_new_by_curve_name': (ptr, [integer]),
            'EC_GROUP_free': (None, [ptr]),
            'BN_CTX_new': (ptr, []), 'BN_CTX_free': (None, [ptr]),
            'BN_new': (ptr, []), 'BN_clear_free': (None, [ptr]),
            'BN_bin2bn': (ptr, [C.c_char_p, integer, ptr]),
            'EC_POINT_new': (ptr, [ptr]), 'EC_POINT_free': (None, [ptr]),
            'EC_POINT_mul': (integer, [ptr, ptr, ptr, ptr, ptr, ptr]),
            'EC_POINT_add': (integer, [ptr, ptr, ptr, ptr, ptr]),
            'EC_POINT_oct2point': (integer, [ptr, ptr, C.c_char_p, size, ptr]),
            'EC_POINT_point2oct': (size, [ptr, ptr, integer, ptr, size, ptr]),
        }
        for symbol, (result, args) in signatures.items():
            fn = getattr(self.lib, symbol)
            fn.restype, fn.argtypes = result, args

        def own(value, release):
            require(value, 'OpenSSL allocation failed')
            resources.callback(release, value)
            return value

        lib = self.lib
        self.version = lib.OpenSSL_version(0).decode()
        nid = lib.OBJ_txt2nid(b'secp256k1')
        require(nid != 0, 'OpenSSL lacks secp256k1')
        self.group = own(lib.EC_GROUP_new_by_curve_name(nid), lib.EC_GROUP_free)
        self.ctx = own(lib.BN_CTX_new(), lib.BN_CTX_free)
        self.scalar = own(lib.BN_new(), lib.BN_clear_free)
        self.result = own(lib.EC_POINT_new(self.group), lib.EC_POINT_free)
        self.parent = own(lib.EC_POINT_new(self.group), lib.EC_POINT_free)
        self.encoded = C.create_string_buffer(33)

    def point(self, scalar, parent=None):
        lib = self.lib
        require(lib.BN_bin2bn(scalar.to_bytes(32, 'big'), 32, self.scalar), 'BN_bin2bn')
        require(lib.EC_POINT_mul(self.group, self.result, self.scalar, None, None, self.ctx) == 1, 'EC_POINT_mul')
        if parent is not None:
            require(lib.EC_POINT_oct2point(self.group, self.parent, parent, len(parent), self.ctx) == 1, 'parent decode')
            require(lib.EC_POINT_add(self.group, self.result, self.result, self.parent, self.ctx) == 1, 'EC_POINT_add')
        size = lib.EC_POINT_point2oct(self.group, self.result, 2, self.encoded, 33, self.ctx)
        require(size == 33, 'invalid child point for requested index')
        return self.encoded.raw


def master(seed):
    digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    scalar = int.from_bytes(digest[:32], 'big')
    require(0 < scalar < ORDER, 'invalid synthetic master')
    return scalar, digest[32:]


def tweak(chain, prefix, index):
    digest = hmac.digest(chain, prefix + index.to_bytes(4, 'big'), 'sha512')
    left = int.from_bytes(digest[:32], 'big')
    require(left < ORDER, 'invalid tweak for requested index')
    return left, digest[32:]


def child_private(node, index, public=None):
    secret, chain = node
    prefix = b'\x00' + secret.to_bytes(32, 'big') if index >= HARD else public
    left, next_chain = tweak(chain, prefix, index)
    child = (secret + left) % ORDER
    require(child != 0, 'zero child for requested index')
    return child, next_chain


def child_public(curve, node, index):
    public, chain = node
    require(index < HARD, 'public hardened derivation requested')
    left, next_chain = tweak(chain, public, index)
    return curve.point(left, public), next_chain


def script(public):
    return b'\x00\x14' + hashlib.new('ripemd160', hashlib.sha256(public).digest()).digest()


def paths(layout, width):
    if layout == 'shared':
        return [(0, i % 2, i // 2) for i in range(width)]
    return [(i, i % 2, 0) for i in range(width)]


def derive(curve, seed, requested, mode):
    # Caches are fresh on every call, including each timed sample.
    coin = child_private(child_private(master(seed), HARD + 84), HARD + 1)
    accounts, branches, result = {}, {}, []
    for account, branch, index in requested:
        if account not in accounts:
            node = child_private(coin, HARD + account)
            public = curve.point(node[0])
            accounts[account] = (node, public) if mode == 'private' else (public, node[1])
        key = (account, branch)
        if mode == 'private':
            if key not in branches:
                node, public = accounts[account]
                child = child_private(node, branch, public)
                branches[key] = child, curve.point(child[0])
            node, public = branches[key]
            leaf = curve.point(child_private(node, index, public)[0])
        else:
            if key not in branches:
                branches[key] = child_public(curve, accounts[account], branch)
            leaf, _ = child_public(curve, branches[key], index)
        result.append(script(leaf))
    return result


def master_tprv(seed):
    scalar, chain = master(seed)
    payload = bytes.fromhex('04358394') + bytes(9) + chain + b'\x00' + scalar.to_bytes(32, 'big')
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    value = int.from_bytes(payload + checksum, 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    digits = []
    while value:
        value, remainder = divmod(value, 58)
        digits.append(alphabet[remainder])
    return ''.join(reversed(digits))


@contextmanager
def regtest():
    with tempfile.TemporaryDirectory(prefix='sitoshi-bip84-') as directory:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        process = subprocess.Popen(['bitcoind', '-regtest', '-datadir=' + directory,
                                    '-rpcport=' + str(port), '-listen=0', '-connect=0',
                                    '-discover=0', '-listenonion=0', '-disablewallet=1', '-printtoconsole=0'],
                                   stdout=subprocess.DEVNULL)
        cookie = Path(directory) / 'regtest' / '.cookie'

        def rpc(method, *params):
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            conn = http.client.HTTPConnection('127.0.0.1', port, timeout=15)
            try:
                body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params})
                conn.request('POST', '/', body, {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
                reply = json.loads(conn.getresponse().read())
                if reply.get('error'):
                    raise RuntimeError(method + ' ' + str(reply['error']))
                return reply['result']
            finally:
                conn.close()

        try:
            deadline = time.monotonic() + 30
            while True:
                require(process.poll() is None, 'private regtest node exited during startup')
                try:
                    info = rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError, ValueError, http.client.HTTPException):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            require(info['chain'] == 'regtest', 'wrong chain')
            yield rpc
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def core_scripts(rpc, requested):
    ranges = {}
    for account, branch, index in requested:
        key = account, branch
        ranges[key] = max(ranges.get(key, 0), index)
    root = master_tprv(SEED)
    result = {}
    for (account, branch), last in sorted(ranges.items()):
        desc = f'wpkh({root}/84h/1h/{account}h/{branch}/*)'
        checksum = rpc('getdescriptorinfo', desc)['checksum']
        addresses = rpc('deriveaddresses', desc + '#' + checksum, [0, last])
        require(len(addresses) == last + 1, 'Core range length')
        for index, address in enumerate(addresses):
            validated = rpc('validateaddress', address)
            raw = bytes.fromhex(validated['scriptPubKey'])
            require(validated['isvalid'] and len(raw) == 22 and raw.startswith(b'\x00\x14'), 'Core P2WPKH check')
            result[account, branch, index] = raw
    require(len(set(result.values())) == len(result), 'duplicate script for distinct synthetic paths')
    return result


def panel(curve, layout, width, oracle):
    requested = paths(layout, width)
    reference = [oracle[path] for path in requested]
    samples = {mode: [] for mode in MODES}
    for mode in MODES:
        require(derive(curve, SEED, requested, mode) == reference, 'warmup disagrees with Core')
    for pair in range(10):
        for mode in (MODES if pair % 2 == 0 else MODES[::-1]):
            start = time.thread_time_ns()
            actual = derive(curve, SEED, requested, mode)
            elapsed = time.thread_time_ns() - start
            require(actual == reference and elapsed > 0, f'failed {layout}/{width}/{mode}/{pair}')
            samples[mode].append(elapsed)
    ratios = [public / private for public, private in zip(samples['public'], samples['private'])]
    return {'layout': layout, 'deposits': width, 'accounts': len({p[0] for p in requested}),
            'branch_nodes': len({p[:2] for p in requested}), 'thread_cpu_ns': samples,
            'median_ms': {key: statistics.median(values) / 1e6 for key, values in samples.items()},
            'paired_public_over_private': ratios, 'median_paired_ratio': statistics.median(ratios),
            'script_list_sha256': hashlib.sha256(b''.join(reference)).hexdigest()}


def publish(path, report):
    with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=path.parent, delete=False) as output:
        temporary = Path(output.name)
        try:
            json.dump(report, output, indent=2, allow_nan=False)
            output.write('\n')
            output.flush()
            os.fsync(output.fileno())
        except BaseException:
            temporary.unlink(missing_ok=True)
            raise
    try:
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    layouts = ('shared', 'distinct')
    requested = {p for layout in layouts for p in paths(layout, max(WIDTHS))}
    with ExitStack() as resources:
        curve = Curve(resources)
        generator = bytes.fromhex('0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
        require(curve.point(1) == generator and curve.point(0, generator) == generator, 'generator control')
        require(curve.point(2) == curve.point(1, generator), 'public addition control')
        with regtest() as rpc:
            core_version = rpc('getnetworkinfo')['version']
            oracle = core_scripts(rpc, requested)
        altered = bytes([SEED[0] ^ 1]) + SEED[1:]
        for mode in MODES:
            require(derive(curve, altered, [(0, 0, 0)], mode) != [oracle[0, 0, 0]], 'changed seed control')
        affinity = os.sched_getaffinity(0)
        cpu = min(affinity)
        os.sched_setaffinity(0, {cpu})
        resources.callback(os.sched_setaffinity, 0, affinity)
        require(os.sched_getaffinity(0) == {cpu}, 'CPU affinity gate')
        rows = [panel(curve, layout, width, oracle) for layout in layouts for width in WIDTHS]
        report = {'status': 'verified', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
                  'core_version': core_version, 'openssl': curve.version, 'python': sys.version.split()[0],
                  'machine': platform.machine(), 'kernel': platform.release(), 'cpu_affinity': [cpu],
                  'clock': 'thread_time_ns', 'first_mode_even_pair': 'private', 'pairs_per_panel': 10,
                  'seed_fixture': 'bytes(range(64))', 'unique_core_paths': len(oracle), 'panels': rows,
                  'scope': 'Cleartext seed-to-P2WPKH with Python HMAC, scalar addition and script hashing, OpenSSL point operations and compressed parent caches. Each sample rebuilds its BIP32 tree. Public mode decodes a parent point for each normal derivation. Core checks descriptors from the serialized master outside timing. Full recovery proof size, proof verification CPU and block connection cost remain open.'}
    publish(args.output, report)
    print(json.dumps({'status': report['status'], 'dataset': str(args.output), 'openssl': report['openssl'],
                      'core_version': core_version, 'panels': [{k: row[k] for k in ('layout', 'deposits', 'median_ms', 'median_paired_ratio')} for row in rows]}))


if __name__ == '__main__':
    main()
