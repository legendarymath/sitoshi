"""Check that every 0102 output marked as recoverable change is discoverable after seed restore.

Wallet-policy experiment on regtest. The fixed range is a test parameter. The
fixture seeds are public. No wallet is loaded and no transaction is signed.
"""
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
from contextlib import contextmanager
from decimal import Decimal

HARD = 1 << 31
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
LAST = 31
ACCOUNT = (84 | HARD, 1 | HARD, 0 | HARD)
ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
SAT = Decimal(100000000)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def master(seed):
    digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    scalar = int.from_bytes(digest[:32], 'big')
    check(0 < scalar < ORDER, 'invalid fixture master key')
    return scalar, digest[32:]


def public_key(scalar):
    # SEC1 private key with an explicit secp256k1 curve identifier. Only public
    # fixture secrets enter OpenSSL, through stdin rather than process arguments.
    key = bytes.fromhex('302e0201010420') + scalar.to_bytes(32, 'big')
    key += bytes.fromhex('a00706052b8104000a')
    cmd = ['openssl', 'ec', '-inform', 'DER', '-pubout', '-conv_form', 'compressed', '-outform', 'DER']
    encoded = subprocess.run(cmd, input=key, capture_output=True, check=True, timeout=10).stdout
    prefix = bytes.fromhex('3036301006072a8648ce3d020106052b8104000a032200')
    check(encoded.startswith(prefix) and len(encoded) == len(prefix) + 33, 'unexpected OpenSSL public key')
    result = encoded[len(prefix):]
    check(result[0] in (2, 3), 'uncompressed public key')
    return result


def child(node, index):
    scalar, chain = node
    parent = b'\x00' + scalar.to_bytes(32, 'big') if index & HARD else public_key(scalar)
    digest = hmac.digest(chain, parent + index.to_bytes(4, 'big'), 'sha512')
    tweak = int.from_bytes(digest[:32], 'big')
    result = (scalar + tweak) % ORDER
    check(tweak < ORDER and result != 0, 'invalid fixture child key')
    return result, digest[32:]


def recovery_scripts(seed, last):
    node = master(seed)
    for step in (*ACCOUNT, 1):
        node = child(node, step)
    scripts = {}
    for index in range(last + 1):
        pub = public_key(child(node, index)[0])
        key_hash = hashlib.new('ripemd160', sha(pub)).digest()
        script = (b'\x00\x14' + key_hash).hex()
        check(script not in scripts, 'duplicate fixture script')
        scripts[script] = index
    return scripts


def fixture_tprv(seed):
    scalar, chain = master(seed)
    payload = bytes.fromhex('04358394') + bytes(9) + chain + b'\x00' + scalar.to_bytes(32, 'big')
    data = payload + sha(sha(payload))[:4]
    value = int.from_bytes(data, 'big')
    digits = []
    while value:
        value, digit = divmod(value, 58)
        digits.append(ALPHABET[digit])
    return '1' * (len(data) - len(data.lstrip(b'\x00'))) + ''.join(reversed(digits))


@contextmanager
def isolated_core(directory):
    daemon = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    cli = os.environ.get('BITCOIN_CLI') or shutil.which('bitcoin-cli')
    check(daemon and cli, 'set BITCOIND and BITCOIN_CLI to the Core binaries')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    opts = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
    proc = subprocess.Popen([daemon, *opts, '-server=1', '-disablewallet=1', '-listen=0', '-connect=0', '-dnsseed=0', '-printtoconsole=0'])

    def rpc(method, *args):
        # -stdin keeps even the public fixture xprv out of command-line logging.
        result = subprocess.run([cli, *opts, '-rpcwait', '-rpcwaittimeout=30', '-stdin', method], input=''.join(str(arg) + '\n' for arg in args), text=True, capture_output=True, timeout=40)
        if result.returncode:
            raise RuntimeError(method + ' failed: ' + result.stderr.strip())
        return result.stdout.strip()

    try:
        rpc('getblockchaininfo')
        yield rpc
    finally:
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=15)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def core_addresses(rpc, seed, path, first, last):
    desc = 'wpkh(' + fixture_tprv(seed) + '/' + path + '/*)'
    info = json.loads(rpc('getdescriptorinfo', desc))
    return json.loads(rpc('deriveaddresses', desc + '#' + info['checksum'], json.dumps([first, last])))


def review(outputs, scripts):
    rows = []
    for output in outputs:
        script = output['scriptPubKey']['hex']
        amount = output['value'] * SAT
        check(amount == amount.to_integral_value(), 'fractional satoshi')
        rows.append({'vout': output['n'], 'script': script, 'sat': int(amount), 'change_index': scripts.get(script)})
    return rows


def restored_process(seed):
    cmd = [sys.executable, str(Path(__file__).resolve()), '--restore-map']
    raw = subprocess.run(cmd, input=seed.hex(), text=True, capture_output=True, check=True, timeout=60).stdout
    return json.loads(raw)


def run():
    seed = sha(b'Sitoshi public 0102 change recovery fixture')
    other = sha(b'Sitoshi independent public fixture')
    original = recovery_scripts(seed, LAST)
    # A separate process receives the seed and the fixed software profile only.
    restored = restored_process(seed)
    check(original == restored, 'seed restore changed the script inventory')
    with tempfile.TemporaryDirectory(prefix='sitoshi-change-') as directory, isolated_core(directory) as rpc:
        version = json.loads(rpc('getnetworkinfo'))['version']
        change = core_addresses(rpc, seed, '84h/1h/0h/1', 0, LAST + 1)
        canonical = [json.loads(rpc('validateaddress', addr))['scriptPubKey'] for addr in change]
        check(len(canonical) == LAST + 2, 'Core range has wrong length')
        check([restored.get(script) for script in canonical] == [*range(LAST + 1), None], 'Core descriptor disagrees with signer range')
        receive = core_addresses(rpc, seed, '84h/1h/0h/0', 0, 0)[0]
        account1 = core_addresses(rpc, seed, '84h/1h/1h/1', 0, 0)[0]
        foreign = core_addresses(rpc, other, '84h/1h/0h/1', LAST, LAST)[0]
        candidates = [change[0], receive, change[LAST], change[LAST + 1], account1, foreign]
        amounts = [11001, 22002, 33003, 44004, 55005, 66006]
        outputs = [{addr: format(Decimal(n) / SAT, '.8f')} for addr, n in zip(candidates, amounts)]
        raw = rpc('createrawtransaction', json.dumps([{'txid': '12' * 32, 'vout': 0}]), json.dumps(outputs))
        tx = json.loads(rpc('decoderawtransaction', raw), parse_float=Decimal)
        before = review(tx['vout'], original)
        after = review(tx['vout'], restored)
        check(before == after, 'review changed after restore')
        check([row['vout'] for row in after] == list(range(len(candidates))), 'output order changed')
        check([row['sat'] for row in after] == amounts, 'output amount changed')
        check([row['change_index'] for row in after] == [0, None, LAST, None, None, None], 'wrong change classification')
        check('0014' + '01' * 20 not in restored, 'fixed Turn 509 fixture unexpectedly recognized')
        explicit = [row for row in after if row['change_index'] is None]
        check(sum(row['sat'] for row in explicit) == sum(amounts[i] for i in (1, 3, 4, 5)), 'explicit review total differs')
        print(json.dumps({'schema': 'sitoshi/0102-change-descriptor-recovery/1', 'core_version': version, 'txid': tx['txid'], 'range_last_inclusive': LAST, 'core_scripts_compared': len(canonical), 'seed_only_scripts_recovered': len(restored), 'outputs': after, 'explicit_review_sat': sum(row['sat'] for row in explicit), 'turn509_fixed_script_recognized': False, 'scope': 'One public regtest seed profile, native P2WPKH internal branch and an unsigned Core transaction. Tests output classification. The frozen R5 signer, fee display, issuance history and on-chain discovery are outside this experiment.'}, sort_keys=True))


if __name__ == '__main__':
    if sys.argv[1:] == ['--restore-map']:
        print(json.dumps(recovery_scripts(bytes.fromhex(sys.stdin.read().strip()), LAST)))
    else:
        check(len(sys.argv) == 1, 'unknown argument')
        run()
