"""Measure transaction-local ML-DSA key disclosure using liboqs and Bitcoin Core.

Run from the repository root. Core decodes synthetic transactions offline. The
Python verifier implements the candidate witness rule. No transactions are sent.
The fixture's witness version and digest are placeholders for this experiment.
"""

import argparse
from contextlib import contextmanager, ExitStack
from hashlib import sha256
import json
from pathlib import Path
import socket
import struct
import subprocess
import tempfile

import oqs


MECHANISM = 'ML-DSA-44'
KEY_BYTES = 1312
SIG_BYTES = 2420
FULL = 'full_key_per_input'
FIRST = 'first_use_key'
CASES = {
    'singleton': [0],
    'all_distinct': list(range(8)),
    'one_commitment': [0] * 8,
    'interleaved': [0, 1, 0, 2, 1, 3, 2, 0],
}


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def compact(n):
    if 0 <= n < 253:
        return bytes([n])
    for prefix, fmt, limit in [(253, '<H', 2**16), (254, '<I', 2**32), (255, '<Q', 2**64)]:
        if 0 <= n < limit:
            return bytes([prefix]) + struct.pack(fmt, n)
    raise ValueError('size out of range')


def field(data):
    return compact(len(data)) + data


def tagged(label, data):
    tag = sha256(label.encode('ascii')).digest()
    return sha256(tag + tag + data).digest()


def program(key):
    # OP_16 PUSH32 is a fixture marker. This script is never funded or broadcast.
    return bytes([0x60, 32]) + tagged('Sitoshi/0301/fixture/ML-DSA-44/key', key)


def prevout_data(amount, script):
    return struct.pack('<Q', amount) + field(script)


def digest_base(txhash, spent):
    return tagged('Sitoshi/0301/fixture/tx', txhash + compact(len(spent)) + b''.join(spent))


def digest(base, index):
    return tagged('Sitoshi/0301/fixture/input', base + struct.pack('<I', index))


@contextmanager
def core_decoder():
    with tempfile.TemporaryDirectory(prefix='sitoshi-0301-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        node = subprocess.Popen(['bitcoind', *args, '-daemon=0', '-server=1', '-listen=0', '-discover=0', '-printtoconsole=0'])
        try:
            cli = ['bitcoin-cli', *args]
            info = json.loads(subprocess.check_output([*cli, '-rpcwait', '-rpcwaittimeout=30', 'getnetworkinfo'], timeout=35))

            def decode(raw):
                result = subprocess.run([*cli, '-stdin', 'decoderawtransaction'], input=raw.hex() + '\n', text=True, capture_output=True, timeout=30, check=True)
                return json.loads(result.stdout)

            yield info['subversion'], decode
        finally:
            if node.poll() is None:
                node.terminate()
            try:
                node.wait(timeout=20)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()


def build_fixture(case, layout, signers, keys):
    version = struct.pack('<I', 2)
    lock = struct.pack('<I', 0)
    ins = []
    utxos = {}
    for index, key_index in enumerate(layout):
        txhash = sha256(f'{case}/funding/{index}'.encode()).digest()
        ins.append(txhash + struct.pack('<I', 0) + field(b'') + struct.pack('<I', 0xffffffff))
        utxos[(txhash[::-1].hex(), 0)] = (100000, program(keys[key_index]))
    payee = bytes([0, 20]) + sha256(b'fixture payment').digest()[:20]
    output = prevout_data(100000 * len(layout) - 1000, payee)
    body = compact(len(ins)) + b''.join(ins) + compact(1) + output
    stripped = version + body + lock
    txhash = sha256(sha256(stripped).digest()).digest()
    base = digest_base(txhash, [prevout_data(*entry) for entry in utxos.values()])
    signatures = [signers[k].sign(digest(base, i)) for i, k in enumerate(layout)]
    check(all(len(sig) == SIG_BYTES for sig in signatures), 'unexpected ML-DSA-44 signature size')

    def encode(items):
        witness = b''.join(compact(len(stack)) + b''.join(field(item) for item in stack) for stack in items)
        return version + bytes([0, 1]) + body + witness + lock

    return utxos, signatures, stripped, encode


def witness_items(layout, keys, signatures, mode):
    seen = set()
    result = []
    for k, sig in zip(layout, signatures):
        key = keys[k]
        result.append([key, sig] if mode == FULL or key not in seen else [sig])
        seen.add(key)
    return result


class InvalidWitness(ValueError):
    pass


def validate(decoded, utxos, verifier, mode):
    # Resolve by the commitment in the actual spent output, in transaction order.
    # All inputs in this fixture select the candidate ML-DSA spend rule.
    spent = [utxos[(vin['txid'], vin['vout'])] for vin in decoded['vin']]
    txhash = bytes.fromhex(decoded['txid'])[::-1]
    base = digest_base(txhash, [prevout_data(*entry) for entry in spent])
    cache = {}
    calls = 0
    for i, (vin, (_, script)) in enumerate(zip(decoded['vin'], spent)):
        stack = [bytes.fromhex(x) for x in vin.get('txinwitness', [])]
        needs_key = mode == FULL or script not in cache
        if len(stack) != (2 if needs_key else 1):
            raise InvalidWitness('shape')
        if needs_key:
            key = stack[0]
            if len(key) != KEY_BYTES or program(key) != script:
                raise InvalidWitness('key')
            cache[script] = key
        sig = stack[-1]
        if len(sig) != SIG_BYTES or not verifier.verify(digest(base, i), sig, cache[script]):
            raise InvalidWitness('signature')
        calls += 1
    return calls


def rejection_controls(decode, encode, utxos, verifier, canonical, keys):
    # The interleaved layout first repeats key 0 at index 2.
    changes = [
        ('first_key_absent', 0, canonical[0][1:], 'shape'),
        ('later_key_redundant', 2, [keys[0], *canonical[2]], 'shape'),
        ('wrong_first_key', 0, [keys[1], canonical[0][-1]], 'key'),
        ('same_key_other_input_signature', 2, [canonical[0][-1]], 'signature'),
    ]
    rejected = {}
    for name, index, replacement, expected in changes:
        items = canonical.copy()
        items[index] = replacement
        try:
            validate(decode(encode(items)), utxos, verifier, FIRST)
        except InvalidWitness as exc:
            check(str(exc) == expected, f'{name}: unexpected rejection {exc}')
            rejected[name] = str(exc)
        else:
            raise AssertionError(f'{name}: accepted')
    return rejected


def measure():
    rows = []
    controls = {}
    with ExitStack() as stack:
        core_version, decode = stack.enter_context(core_decoder())
        signer_count = max(max(layout) for layout in CASES.values()) + 1
        signers = [stack.enter_context(oqs.Signature(MECHANISM)) for _ in range(signer_count)]
        keys = [s.generate_keypair() for s in signers]
        check(len(set(keys)) == signer_count and all(len(k) == KEY_BYTES for k in keys), 'key fixture')
        verifier = stack.enter_context(oqs.Signature(MECHANISM))
        for case, layout in CASES.items():
            utxos, sigs, stripped, encode = build_fixture(case, layout, signers, keys)
            expected_txid = sha256(sha256(stripped).digest()).digest()[::-1].hex()
            modes = {}
            wtxids = {}
            for mode in (FULL, FIRST):
                items = witness_items(layout, keys, sigs, mode)
                raw = encode(items)
                decoded = decode(raw)
                calls = validate(decoded, utxos, verifier, mode)
                check(decoded['txid'] == expected_txid, 'stripped txid mismatch')
                check(decoded['size'] == len(raw), 'serialized length mismatch')
                check(decoded['weight'] == 3 * len(stripped) + len(raw), 'weight mismatch')
                check(decoded['vsize'] == (decoded['weight'] + 3) // 4, 'vsize mismatch')
                check(calls == len(layout), 'signature verification count')
                wtxids[mode] = decoded['hash']
                modes[mode] = {k: decoded[k] for k in ('size', 'weight', 'vsize')}
                modes[mode]['valid_signature_checks'] = calls
                if case == 'interleaved' and mode == FIRST:
                    controls = rejection_controls(decode, encode, utxos, verifier, items, keys)
            repeats = len(layout) - len(set(layout))
            saved = modes[FULL]['weight'] - modes[FIRST]['weight']
            check(saved == repeats * len(field(keys[0])), 'unexpected key-framing delta')
            check((wtxids[FULL] == wtxids[FIRST]) == (repeats == 0), 'unexpected witness identity')
            rows.append({'case': case, 'input_key_labels': layout, 'modes': modes, 'weight_saved_wu': saved})
    return {'schema_version': 1, 'mechanism': MECHANISM, 'liboqs_version': oqs.oqs_version(), 'bitcoin_core': core_version, 'public_key_bytes': len(keys[0]), 'signature_bytes': len(sigs[0]), 'cases': rows, 'rejection_controls': controls, 'scope': 'Core decoded serialized fixtures. Python enforced the candidate rule and liboqs verified each signature. Test-only digest and prevouts. No activation, relay, fee-rate or mainnet workload measurement.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    path = parser.parse_args().output
    report = measure()
    payload = json.dumps(report, indent=2) + '\n'
    path.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=path.parent, delete=False) as tmp:
        staging = Path(tmp.name)
        try:
            tmp.write(payload)
            tmp.flush()
        except BaseException:
            tmp.close()
            staging.unlink(missing_ok=True)
            raise
    try:
        check(json.loads(staging.read_text(encoding='utf-8')) == report, 'dataset round trip')
        staging.replace(path)
    finally:
        staging.unlink(missing_ok=True)
    print(payload, end='')


if __name__ == '__main__':
    main()
