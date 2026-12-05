"""Check the public half of a BIP-86 recovery relation against Bitcoin Core.

The secret-side calculation is a transparent test oracle using a public BIP-86
fixture. It is not a ZK prover. The private proof would have to certify the
same internal key and bind the authorized spend in its public statement.
"""
import argparse
import hashlib
import hmac
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASE = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.7.pdf'
PUBLIC_HASH = 'b77de0c3a45e01e866d7f60ff862d2376de2dab3612b51a5ce8bbf0784ea6334'
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
INTERNAL = 'cc8a4bc64d897bddc5fbc2f670f7a8ba0b386779106cf1223c6fc5d7cd6fc115'
OUTPUT = 'a60869f0dbcf1dc659c9cecbaf8050135ea9e8cdc487053f1dc6880949dc684c'
HARD = 1 << 31


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).digest()


def word(x):
    return x.to_bytes(32, 'big')


def add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    x, y = a
    u, v = b
    if x == u and (y + v) % P == 0:
        return None
    if a == b:
        slope = 3 * x * x * pow(2 * y, -1, P) % P
    else:
        slope = (v - y) * pow(u - x, -1, P) % P
    out = (slope * slope - x - u) % P
    return out, (slope * (x - out) - y) % P


def mul(k):
    point, base = None, G
    while k:
        if k & 1:
            point = add(point, base)
        k >>= 1
        base = add(base, base)
    return point


def child_internal(seed, path):
    material = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    secret = int.from_bytes(material[:32], 'big')
    chain = material[32:]
    require(0 < secret < N, 'invalid fixture master key')
    for index in path:
        if index >= HARD:
            prefix = bytes(1) + word(secret)
        else:
            x, y = mul(secret)
            prefix = bytes([2 + (y & 1)]) + word(x)
        material = hmac.digest(chain, prefix + index.to_bytes(4, 'big'), 'sha512')
        tweak = int.from_bytes(material[:32], 'big')
        require(tweak < N, 'invalid fixed child index')
        secret = (secret + tweak) % N
        require(secret != 0, 'invalid zero child at fixed index')
        chain = material[32:]
    return word(mul(secret)[0])


def public_script(internal):
    require(len(internal) == 32, 'internal key length')
    x = int.from_bytes(internal, 'big')
    require(x < P, 'internal x outside field')
    rhs = (x**3 + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    require(y * y % P == rhs, 'internal x does not lift')
    if y & 1:
        y = P - y
    tag = digest(b'TapTweak')
    tweak = int.from_bytes(digest(tag + tag + internal), 'big')
    require(tweak < N, 'TapTweak outside scalar range')
    out = add((x, y), mul(tweak))
    require(out is not None, 'infinite output key')
    return '5120' + word(out[0]).hex()


def check_formal_boundary():
    # Check composition only. Derivation and TapTweak get their byte-level
    # tests below. No injectivity assumption is needed for this equivalence.
    key = z3.BitVecSort(256)
    derive = z3.Function('internal_at_fixed_path', z3.BitVecSort(512), key)
    tweak = z3.Function('bip86_output', key, key)
    seed = z3.BitVec('seed', 512)
    supplied, prevout = z3.BitVecs('supplied prevout', 256)
    split = z3.And(supplied == derive(seed), tweak(supplied) == prevout)
    direct = tweak(derive(seed)) == prevout
    solver = z3.Solver()
    solver.set(timeout=5000)
    outcomes = {}
    for name, formula, expected in [
        ('split_accepts_outside_direct_relation', z3.And(split, z3.Not(direct)), z3.unsat),
        ('direct_rejects_at_honest_split', z3.And(direct, supplied == derive(seed), z3.Not(split)), z3.unsat),
        ('consistent_statement', split, z3.sat),
    ]:
        solver.push()
        solver.add(formula)
        result = solver.check()
        require(result == expected, name + ' returned ' + str(result))
        outcomes[name] = str(result)
        solver.pop()
    return outcomes


def core_fixture(directory, keys):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    common = ['-regtest', '-datadir=' + str(directory), '-rpcport=' + str(port)]
    cli = ['bitcoin-cli', *common]

    def rpc(*args):
        return subprocess.check_output([*cli, *map(str, args)], text=True, timeout=40).strip()

    with (directory / 'console.log').open('wb') as log:
        node = subprocess.Popen(['bitcoind', *common, '-server=1', '-listen=0', '-discover=0', '-dnsseed=0', '-connect=0', '-disablewallet=1'], stdout=log, stderr=subprocess.STDOUT)
        try:
            subprocess.run([*cli, '-rpcwait', '-rpcwaittimeout=25', 'getblockchaininfo'], stdout=subprocess.DEVNULL, check=True, timeout=30)
            addresses = []
            for internal in keys:
                descriptor = json.loads(rpc('getdescriptorinfo', 'tr(' + internal.hex() + ')'))['descriptor']
                address, = json.loads(rpc('deriveaddresses', descriptor))
                script = json.loads(rpc('validateaddress', address))['scriptPubKey']
                require(script == public_script(internal), 'Core and public tweak disagree')
                addresses.append(address)
            require(len(set(addresses)) == len(addresses), 'fixture paths must differ')
            block_hash, = json.loads(rpc('generatetoaddress', 1, addresses[0]))
            rpc('generatetoaddress', 100, addresses[1])
            coinbase = json.loads(rpc('getblock', block_hash, 2))['tx'][0]
            output, = [v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == '5120' + OUTPUT]
            txid, vout = coinbase['txid'], output['n']
            coin = json.loads(rpc('gettxout', txid, vout, 'false'))
            require(coin['coinbase'] and coin['confirmations'] == 101, 'expected confirmed fixture coin')
            funded_script = coin['scriptPubKey']['hex']
            matches = [public_script(internal) == funded_script for internal in keys]
            require(matches == [True, False, False], 'funded script must select only the published path')
            require(rpc('gettxout', txid, len(coinbase['vout']), 'false') in ('', 'null'), 'absent output returned a coin')
            return {'core_version': json.loads(rpc('getnetworkinfo'))['version'], 'chain': 'regtest', 'txid': txid, 'vout': vout, 'confirmations': coin['confirmations'], 'script_pubkey': funded_script, 'receive_0_receive_1_change_0_match': matches, 'absent_vout_rejected': True}
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def replay():
    external = ROOT / 'implementation/formal/release_slh128s_complete_fors_floor_z3.py'
    wallet = ROOT / 'implementation/crypto/sr1_wallet_attempt_mask.py'
    records = {}
    for script in (external, wallet):
        run = subprocess.run([sys.executable, str(script)], cwd=ROOT, capture_output=True, text=True, timeout=65)
        require(run.returncode == 0, script.name + ' failed: ' + (run.stderr + run.stdout)[-1200:])
        records[script.name] = {'exit': run.returncode, 'source_sha256': digest(script.read_bytes()).hex()}
        if script == wallet:
            report = json.loads(run.stdout.strip())
            require(report['status'] == 'PASS', 'wallet replay status')
            require(report['sampling']['coefficient_count'] == 2048, 'wallet coefficient count drift')
            require(report['sampling']['xof_bytes_per_coefficient'] == 36, 'sampling width drift')
            require(report['wallet']['random_access_chunks_checked'] == 64, 'random access replay drift')
            records[script.name]['reproduced'] = {'coefficients': 2048, 'bytes_per_coefficient': 36, 'random_access_chunks': 64}
    return records


def update_archive():
    marker = '// release-sr1-bip86-funded-boundary-v1'
    section = '''

// release-sr1-bip86-funded-boundary-v1
== SR-1 recovery and a funded BIP-86 output

For a key-only BIP-86 output, a recovery proof can expose the 32-byte internal key derived at the claimed wallet path. A verifier can compute the public Taproot tweak and compare the resulting script with the coin at the transaction's exact outpoint. The private circuit must certify that internal key from the seed. The authorization statement must also bind the spend.

The reference test derived the published first receiving key from the BIP-86 mnemonic, mined its output on an isolated Bitcoin Core regtest, and read the coin after 101 confirmations. The receiving key matched. The next receiving key and the first change key each selected a different script. Z3 checked composition of the private and public predicates at a fixed path. The test used transparent reference derivation for the private half. A native proof of that derivation remains open.

Turn 1208 measured 79.4360545 ms median prefix verification for a separate HMAC encoding with an opaque payment digest. Turn 1210 checked the hedged mask and canonical nonce on first-layer openings. Turn 1211 reconstructed eight omitted field words in each of two authenticated fixtures, reducing 1,632 to 1,600 bytes and 1,824 to 1,792 bytes. Those measurements cover different constructions. Full-transcript privacy and end-to-end funded-spend authorization remain under review.
'''
    previous = ARCHIVE.read_bytes()
    if marker.encode() in previous:
        require(section.encode() in previous, 'archive marker exists with different content')
        return 'already present'
    with tempfile.TemporaryDirectory(dir=ARCHIVE.parent) as scratch:
        candidate = Path(scratch) / 'candidate.typ'
        # Keep the source beside the original so relative assets resolve identically.
        with tempfile.NamedTemporaryFile(dir=ARCHIVE.parent, suffix='.typ', delete=False) as stream:
            source = Path(stream.name)
            stream.write(previous + section.encode())
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(candidate.with_suffix('.pdf'))], cwd=ROOT, check=True, timeout=50)
            require(ARCHIVE.read_bytes() == previous, 'draft changed during preview')
            shutil.copymode(ARCHIVE, source)
            os.replace(source, ARCHIVE)
        finally:
            source.unlink(missing_ok=True)
    return 'appended after preview compile'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(digest(RELEASE.read_bytes()).hex() == PUBLIC_HASH, 'public v0.7 digest mismatch')
    mnemonic = ' '.join(['abandon'] * 11 + ['about'])
    seed = hashlib.pbkdf2_hmac('sha512', mnemonic.encode('ascii'), b'mnemonic', 2048)
    prefix = (86 + HARD, HARD, HARD)
    keys = [child_internal(seed, prefix + suffix) for suffix in ((0, 0), (0, 1), (1, 0))]
    require(keys[0].hex() == INTERNAL, 'published BIP-86 internal key mismatch')
    require(public_script(keys[0]) == '5120' + OUTPUT, 'published BIP-86 output key mismatch')
    formal = check_formal_boundary()
    with tempfile.TemporaryDirectory(prefix='sr1-bip86-') as scratch:
        funded = core_fixture(Path(scratch), keys)
    report = {'status': 'PASS', 'z3_version': z3.get_version_string(), 'formal': formal, 'funded_fixture': funded, 'replays': replay(), 'public_v07_sha256': PUBLIC_HASH, 'scope': 'Key-only BIP-86 public binding with transparent private-side reference derivation. Native private proof, spend authorization and transcript privacy remain open.'}
    if args.archive:
        report['archive'] = update_archive()
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
