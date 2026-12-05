"""Identify ordinary sweep destinations whose output weight covers Core 28's sigop charge.

Use on both the held transaction and its replacement. The caller supplies every
input's authenticated previous scriptPubKey and actual scriptSig, and every
signed output script in order. This is a wallet display check for Core 28's
default bytes-per-sigop setting. It does not estimate the fee or predict relay.
"""
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile

from z3 import If, Int, Solver, Sum, unsat


# (prefix, directly pushed payload width, suffix, Core decodescript type)
TEMPLATES = (
    (bytes.fromhex('76a914'), 20, bytes.fromhex('88ac'), 'pubkeyhash'),
    (bytes.fromhex('a914'), 20, bytes.fromhex('87'), 'scripthash'),
    (bytes.fromhex('0014'), 20, b'', 'witness_v0_keyhash'),
    (bytes.fromhex('0020'), 32, b'', 'witness_v0_scripthash'),
    (bytes.fromhex('5120'), 32, b'', 'witness_v1_taproot'),
)


def destination(script):
    for prefix, width, suffix, name in TEMPLATES:
        if len(script) == len(prefix) + width + len(suffix):
            if script.startswith(prefix) and script.endswith(suffix):
                return name
    return None


def covered_transaction(inputs, outputs):
    if not inputs or not outputs:
        return False
    # Native Taproot inputs have zero legacy/P2SH/witness-v0 sigop cost in
    # this policy calculation. Funding scripts must come from verified prevouts.
    return (all(destination(prevout) == 'witness_v1_taproot' and script_sig == b''
                for prevout, script_sig in inputs)
            and all(destination(script) is not None for script in outputs))


def covered_replacement(prior_inputs, prior_outputs, new_inputs, new_outputs):
    return (covered_transaction(prior_inputs, prior_outputs)
            and covered_transaction(new_inputs, new_outputs))


def legacy_sigops(script):
    # Independent decoder for the five recognized templates only. Their data
    # pushes all have direct length opcodes. Never interpret pushed hash bytes.
    offset = 0
    count = 0
    while offset < len(script):
        opcode = script[offset]
        offset += 1
        if 1 <= opcode <= 75:
            offset += opcode
            if offset > len(script):
                raise ValueError('truncated push')
        elif opcode in (0xac, 0xad):
            count += 1
        elif opcode not in (0x00, 0x51, 0x76, 0x87, 0x88, 0xa9):
            raise ValueError('opcode outside the payment templates')
    return count


def executable(name):
    override = os.environ.get('BITCOIND' if name == 'bitcoind' else 'BITCOIN_CLI')
    path = override or shutil.which(name)
    if not path:
        raise RuntimeError(f'{name} missing from PATH')
    return path


def core_types(scripts):
    daemon = executable('bitcoind')
    cli = executable('bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='sitoshi-address-scope-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        common = ['-regtest', f'-datadir={Path(tmp)}', f'-rpcport={port}']
        node = subprocess.Popen([daemon, *common, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-printtoconsole=0'], stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL)
        try:
            def rpc(*args):
                raw = subprocess.check_output([cli, *common, '-rpcwait', '-rpcwaittimeout=30', *args], timeout=35)
                return json.loads(raw)
            network = rpc('getnetworkinfo')
            assert 280000 <= network['version'] < 290000, network['subversion']
            return network['subversion'], [rpc('decodescript', s.hex())['type'] for s in scripts]
        finally:
            node.terminate()
            try:
                node.wait(timeout=15)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()


def main():
    # Include all four signature-check opcodes INSIDE the pushed hashes.
    payload = bytes.fromhex('acadaeaf') * 8
    scripts = [prefix + payload[:width] + suffix for prefix, width, suffix, _ in TEMPLATES]
    pubkey = bytes.fromhex('0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798')
    bare_multisig = b'\x51\x21' + pubkey + b'\x51\xae'
    core, decoded = core_types(scripts + [bare_multisig])
    names = [row[3] for row in TEMPLATES]
    assert decoded == names + ['multisig'], decoded
    assert [destination(script) for script in scripts] == names
    inputs = [(scripts[-1], b'')]
    assert covered_replacement(inputs, scripts, inputs, list(reversed(scripts)))
    for unknown in [bare_multisig, b'', scripts[0][:-1], scripts[-1] + b'\x00']:
        assert not covered_replacement(inputs, [unknown], inputs, scripts)
        assert not covered_replacement(inputs, scripts, inputs, [unknown])
    for unsupported in [[], [(scripts[0], b'')], [(scripts[-1], b'\x51')]]:
        assert not covered_replacement(unsupported, scripts, inputs, scripts)
        assert not covered_replacement(inputs, scripts, unsupported, scripts)

    # Serialize the complete TxOut. The amount occupies eight bytes and every
    # recognized script has a one-byte CompactSize length. Four WU per byte.
    weights = [4 * len(bytes(8) + bytes([len(s)]) + s) for s in scripts]
    sigop_costs = [4 * legacy_sigops(s) for s in scripts]
    assert sigop_costs == [4, 0, 0, 0, 0]
    counts = [Int('count_' + name) for name in names]
    other_weight = Int('other_weight')
    weight = other_weight + Sum([n * w for n, w in zip(counts, weights)])
    sigop_weight = 20 * Sum([n * c for n, c in zip(counts, sigop_costs)])
    policy_weight = If(weight >= sigop_weight, weight, sigop_weight)
    solver = Solver()
    solver.add(other_weight >= 0, Sum(counts) > 0, *[n >= 0 for n in counts])
    solver.add((policy_weight + 3) / 4 != (weight + 3) / 4)
    result = solver.check()
    assert result == unsat, result
    rows = [{'destination': name, 'serialized_output_wu': w, 'sigop_weight_wu': 20 * c}
            for name, w, c in zip(names, weights, sigop_costs)]
    print(json.dumps({'result': 'PASS', 'core': core, 'default_bytes_per_sigop': 20,
                      'script_classes': rows, 'different_policy_vsize': str(result),
                      'outside_scope_control': decoded[-1],
                      'scope': 'Both transactions must qualify. Core checked script types. Z3 checked size equality. Relay admission is separate.'}))


if __name__ == '__main__':
    main()
