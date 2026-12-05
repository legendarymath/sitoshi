"""Measure shared HD recovery work against independently funded Core regtest outputs."""
import argparse
from collections import Counter
import hashlib
import hmac
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile
from time import perf_counter_ns


P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
H = 1 << 31
ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
MNEMONIC = 'abandon ' * 11 + 'about'
DATASET = 'benchmarks/hd_recovery_shared_derivation.json'
VERIFY = 'python3 implementation/regtest/hd_recovery_shared_derivation.py --output ' + DATASET


def check(condition, message):
    if not condition:
        raise ValueError(message)


def b32(value):
    return value.to_bytes(32, 'big')


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def point_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u:
        if (y + v) % P == 0:
            return None
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    z = (slope * slope - x - u) % P
    return z, (slope * (x - z) - y) % P


def public_point(k):
    check(0 < k < N, 'invalid fixture scalar')
    total, term = None, G
    while k:
        if k & 1:
            total = point_add(total, term)
        term = point_add(term, term)
        k >>= 1
    return total


def mnemonic_seed(passphrase):
    # Both fixture strings are ASCII, hence already in NFKD form.
    return hashlib.pbkdf2_hmac('sha512', MNEMONIC.encode('ascii'),
                               ('mnemonic' + passphrase).encode('ascii'), 2048)


def master(seed):
    raw = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    scalar = int.from_bytes(raw[:32], 'big')
    check(0 < scalar < N, 'invalid master')
    return scalar, raw[32:]


def core_master_tprv(seed):
    scalar, chain = master(seed)
    payload = bytes.fromhex('04358394') + bytes(9) + chain + b'\x00' + b32(scalar)
    raw = payload + sha(sha(payload))[:4]
    number, result = int.from_bytes(raw, 'big'), ''
    while number:
        number, digit = divmod(number, 58)
        result = ALPHABET[digit] + result
    return '1' * (len(raw) - len(raw.lstrip(b'\x00'))) + result


class Derivation:
    def __init__(self, seed, counts):
        self.counts = counts
        self.nodes = {(): master(seed)}
        self.points = {}
        counts['master_hmac_sha512'] += 1

    def point(self, path):
        if path not in self.points:
            self.points[path] = public_point(self.node(path)[0])
            self.counts['public_scalar_multiplications'] += 1
        return self.points[path]

    def node(self, path):
        if path in self.nodes:
            return self.nodes[path]
        parent, index = path[:-1], path[-1]
        scalar, chain = self.node(parent)
        if index >= H:
            prefix = b'\x00' + b32(scalar)
        else:
            x, y = self.point(parent)
            prefix = bytes([2 + (y & 1)]) + b32(x)
        raw = hmac.digest(chain, prefix + index.to_bytes(4, 'big'), 'sha512')
        self.counts['child_hmac_sha512'] += 1
        left = int.from_bytes(raw[:32], 'big')
        child = (scalar + left) % N
        check(left < N and child != 0, 'fixture encountered an invalid child at its specified index')
        self.nodes[path] = child, raw[32:]
        return self.nodes[path]

    def script(self, path, root):
        scalar, _ = self.node(path)
        x, y = self.point(path)
        tweak = int.from_bytes(tagged('TapTweak', b32(x) + root), 'big')
        check(tweak < N, 'invalid tap tweak')
        output_scalar = ((N - scalar if y & 1 else scalar) + tweak) % N
        out_x, _ = public_point(output_scalar)
        self.counts['public_scalar_multiplications'] += 1
        self.counts['tap_tweak_hashes'] += 1
        return '5120' + b32(out_x).hex()


class Core:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        self.cli = [os.environ.get('BITCOIN_CLI', 'bitcoin-cli'), *common]
        self.process = subprocess.Popen([os.environ.get('BITCOIND', 'bitcoind'), *common,
            '-listen=0', '-connect=0', '-dnsseed=0', '-disablewallet=1', '-printtoconsole=0'],
            stdout=subprocess.DEVNULL)

    def rpc(self, method, *args):
        request = ''.join(str(arg) + '\n' for arg in args)
        completed = subprocess.run(self.cli + ['-rpcwait', '-rpcwaittimeout=30', '-stdin', method],
                                   input=request, capture_output=True, text=True, timeout=45)
        check(completed.returncode == 0, method + ' failed: ' + completed.stderr.strip())
        return json.loads(completed.stdout)

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()  # SIGTERM requests orderly shutdown on the Linux pod.
        try:
            self.process.wait(timeout=30)
        except subprocess.TimeoutExpired:
            self.process.kill()
            self.process.wait()


def fund(core, seed):
    tprv = core_master_tprv(seed)
    leaf_key = b32(G[0])
    leaf_script = b'\x20' + leaf_key + b'\xac'
    leaf_root = tagged('TapLeaf', b'\xc0' + bytes([len(leaf_script)]) + leaf_script)
    rows = []
    for account in range(2):
        for branch in range(2):
            base = f'{tprv}/86h/1h/{account}h/{branch}/*'
            address_sets = {}
            for has_tree in (False, True):
                desc = f'tr({base},pk({leaf_key.hex()}))' if has_tree else f'tr({base})'
                checksum = core.rpc('getdescriptorinfo', desc)['checksum']
                address_sets[has_tree] = core.rpc('deriveaddresses', desc + '#' + checksum, '[0,2]')
            for index in range(3):
                has_tree = bool((account + branch + index) % 2)
                address = address_sets[has_tree][index]
                block_hash, = core.rpc('generatetoaddress', 1, address)
                coinbase = core.rpc('getblock', block_hash, 2)['tx'][0]
                output, = [o for o in coinbase['vout'] if o['scriptPubKey'].get('address') == address]
                utxo = core.rpc('gettxout', coinbase['txid'], output['n'])
                check(utxo and utxo['coinbase'], 'missing generated output')
                rows.append({'path': (86 + H, 1 + H, account + H, branch, index),
                             'root': leaf_root if has_tree else b'', 'tree': has_tree,
                             'outpoint': f"{coinbase['txid']}:{output['n']}",
                             'expected': utxo['scriptPubKey']['hex']})
    check(len({r['expected'] for r in rows}) == len(rows), 'fixture outputs must be distinct')
    return rows, leaf_root


def measure(rows, seed, share):
    counts = Counter()
    before = perf_counter_ns()
    common = Derivation(seed, counts) if share else None
    results = [(common or Derivation(seed, counts)).script(r['path'], r['root']) for r in rows]
    elapsed = perf_counter_ns() - before
    check(results == [r['expected'] for r in rows], 'derived script disagrees with Core UTXO')
    return {'matched_utxos': len(results), 'operations': dict(counts), 'elapsed_ns_one_pass': elapsed}


def benchmark():
    seed = mnemonic_seed('')
    check(seed.hex() == '5eb00bbddcf069084889a8ab9155568165f5c453ccb85e70811aaed6f6da5fc1'
                        '9a5ac40b389cd370d086206dec8aa6c43daea6690f20ad3d8d48b2d2ce9e38e4',
          'mnemonic vector mismatch')
    with tempfile.TemporaryDirectory(prefix='sitoshi-hd-recovery-') as directory:
        core = Core(directory)
        try:
            check(core.rpc('getblockchaininfo')['chain'] == 'regtest', 'expected regtest')
            version = core.rpc('getnetworkinfo')['subversion']
            rows, leaf_root = fund(core, seed)
        finally:
            core.close()
    separate = measure(rows, seed, False)
    shared = measure(rows, seed, True)
    paths = [r['path'] for r in rows]
    prefixes = {p[:i] for p in paths for i in range(1, len(p) + 1)}
    for run, masters, children in ((separate, len(rows), sum(map(len, paths))), (shared, 1, len(prefixes))):
        check(run['operations']['master_hmac_sha512'] == masters, 'master call count mismatch')
        check(run['operations']['child_hmac_sha512'] == children, 'child call count mismatch')
    correct = Derivation(seed, Counter())
    wrong = Derivation(mnemonic_seed('fixture-control'), Counter())
    controls = Counter()
    for r in rows:
        path = r['path']
        other_branch = path[:-2] + (1 - path[-2], path[-1])
        for name, candidate in [('wrong_passphrase', wrong.script(path, r['root'])),
                                ('wrong_branch', correct.script(other_branch, r['root'])),
                                ('wrong_tree_mode', correct.script(path, b'' if r['tree'] else leaf_root))]:
            check(candidate != r['expected'], name + ' matched funded script')
            controls[name] += 1
    return {'schema': 'sitoshi/hd-recovery-shared-derivation/1', 'result': 'PASS', 'core': version,
            'fixture': [{'path': list(r['path']), 'single_leaf_tree': r['tree'], 'outpoint': r['outpoint'],
                         'script_pubkey': r['expected']} for r in rows],
            'separate_walks': separate, 'shared_prefix_walk': shared, 'rejected_controls': dict(controls),
            'scope': 'Known paths, one public test mnemonic, empty or known single-leaf root. Both walks start with the same seed. Counters cover the Python derivation only. Elapsed times exclude mnemonic stretching, Core calls and controls. The counts measure native relation evaluation before circuit construction. No proof was generated and no owner-authentication claim was tested.',
            'verify_cmd': VERIFY}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    output = parser.parse_args().output
    report = json.dumps(benchmark(), indent=2, sort_keys=True) + '\n'
    if output:
        output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=output.parent, delete=False) as handle:
            temporary = Path(handle.name)
            try:
                handle.write(report)
                handle.flush()
                os.fsync(handle.fileno())
            except BaseException:
                temporary.unlink(missing_ok=True)
                raise
        try:
            os.replace(temporary, output)
        finally:
            temporary.unlink(missing_ok=True)
    print(report, end='')


if __name__ == '__main__':
    main()
