"""Check when an offline Taproot sweep signer can display weight-based vsize.

Scope: native Taproot key-path inputs with empty scriptSigs and the five
address output templates checked in Surveyor Turn 678. A P2PKH output
contributes 136 serialized WU and four units of legacy sigop cost. The other
four templates contribute zero sigop cost. The symbolic check covers arbitrary
mixtures. Core supplies the signed transactions and the mempool measurements.
This checks policy size. Replacement fees and package admission are separate.
"""
import json
import os
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile

from z3 import If, Ints, Solver, unsat


SETTINGS = (20, 34, 35, 40)
SHAPES = (('pkh', 1), ('pkh', 100), ('tr', 100))
MODES = ('DEFAULT', 'ALL')
VERIFY = 'python3 implementation/crypto/sweep_p2pkh_policy_crossover.py'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def address_bound():
    count, other_weight, price = Ints('p2pkh_count other_weight bytes_per_sigop')
    weight = 136 * count + other_weight
    # A constant upper bound keeps the proof in linear integer arithmetic.
    # For fixed nonnegative sigop cost, lowering price cannot raise policy size.
    worst_charge = 34 * 4 * count
    policy = (If(weight >= worst_charge, weight, worst_charge) + 3) / 4
    solver = Solver()
    solver.add(count >= 0, other_weight >= 0, policy != (weight + 3) / 4)
    require(solver.check() == unsat, 'weight and policy size can differ at 34')
    solver = Solver()
    solver.add(price >= 0, price <= 34, price * 4 > 136)
    require(solver.check() == unsat, 'per-output charge exceeds serialized weight')


def rpc(datadir, port, method, *args, wallet=False, wait=False):
    command = [os.environ.get('BITCOIN_CLI', 'bitcoin-cli'), '-regtest',
               f'-datadir={datadir}', f'-rpcport={port}']
    if wallet:
        command.append('-rpcwallet=survey')
    if wait:
        command.extend(['-rpcwait', '-rpcwaittimeout=40'])
    command.append(method)
    command.extend(value if isinstance(value, str) else json.dumps(value) for value in args)
    result = subprocess.run(command, capture_output=True, text=True, timeout=90)
    if result.returncode:
        raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
    return result.stdout.strip()


@contextmanager
def node(datadir, price):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    binary = os.environ.get('BITCOIND', 'bitcoind')
    command = [binary, '-regtest', f'-datadir={datadir}', f'-rpcport={port}',
               '-listen=0', '-dnsseed=0', '-connect=0', '-persistmempool=0',
               '-printtoconsole=0', f'-bytespersigop={price}']
    process = subprocess.Popen(command, stdout=subprocess.DEVNULL)
    try:
        rpc(datadir, port, 'getblockchaininfo', wait=True)
        def call(method, *args, wallet=False):
            return rpc(datadir, port, method, *args, wallet=wallet)
        yield call
    finally:
        if process.poll() is None:
            try:
                rpc(datadir, port, 'stop')
                process.wait(timeout=30)
            finally:
                if process.poll() is None:
                    process.kill()
                    process.wait()


def decode(text):
    return json.loads(text, parse_float=Decimal)


def amount(sats):
    return format(Decimal(sats).scaleb(-8), '.8f')


def build_cases(call):
    call('createwallet', 'survey')
    mining_address = call('getnewaddress', '', 'bech32m', wallet=True)
    call('generatetoaddress', 110, mining_address)
    coins = decode(call('listunspent', 101, wallet=True))
    require(len(coins) >= len(SHAPES) * len(MODES), 'need independent mature coins')
    descriptors = decode(call('listdescriptors', wallet=True))['descriptors']
    addresses = {}
    for kind in ('pkh', 'tr'):
        desc, = [row['desc'] for row in descriptors if row['active'] and
                 not row['internal'] and row['desc'].startswith(kind + '(')]
        addresses[kind] = decode(call('deriveaddresses', desc, [0, 99]))
        require(len(set(addresses[kind])) == 100, 'recipient derivation failed')
    cases = []
    for kind, count in SHAPES:
        for mode in MODES:
            coin = coins.pop()
            require(coin['address'] == mining_address, 'unexpected funding address')
            source = [{'txid': coin['txid'], 'vout': coin['vout']}]
            distributable = int(coin['amount'] * 100000000) - 20000
            share, remainder = divmod(distributable, count)
            outputs = [{addr: amount(share + (remainder if i == 0 else 0))}
                       for i, addr in enumerate(addresses[kind][:count])]
            raw = call('createrawtransaction', source, outputs)
            signed = decode(call('signrawtransactionwithwallet', raw, [], mode, wallet=True))
            require(signed['complete'], f'incomplete {mode} transaction')
            tx = decode(call('decoderawtransaction', signed['hex']))
            vin, = tx['vin']
            witness, = vin['txinwitness']
            signature = bytes.fromhex(witness)
            require(vin['scriptSig']['hex'] == '' and len(signature) == 64 + (mode == 'ALL'),
                    'unexpected Taproot input framing')
            require(mode != 'ALL' or signature[-1] == 1, 'unexpected hash type')
            expected_type = 'pubkeyhash' if kind == 'pkh' else 'witness_v1_taproot'
            require(len(tx['vout']) == count and all(out['scriptPubKey']['type'] == expected_type
                    for out in tx['vout']), 'output templates differ from the signing plan')
            cases.append({'kind': kind, 'outputs': count, 'mode': mode, 'raw': signed['hex'],
                          'txid': tx['txid'], 'wtxid': tx['hash'], 'weight': tx['weight'],
                          'weight_vb': tx['vsize'], 'policy_vb': {}})
    return cases


def main():
    address_bound()
    for variable, default in [('BITCOIND', 'bitcoind'), ('BITCOIN_CLI', 'bitcoin-cli')]:
        require(shutil.which(os.environ.get(variable, default)), f'missing {default}')
    with tempfile.TemporaryDirectory(prefix='survey-address-policy-') as temporary:
        datadir = Path(temporary)
        cases = []
        for price in SETTINGS:
            with node(datadir, price) as call:
                info = decode(call('getnetworkinfo'))
                require(280000 <= info['version'] < 290000, 'requires Bitcoin Core 28.x')
                if not cases:
                    cases = build_cases(call)
                require(decode(call('getrawmempool')) == [], 'expected empty mempool on restart')
                for case in cases:
                    txid = call('sendrawtransaction', case['raw'])
                    require(txid == case['txid'], 'broadcast transaction identity changed')
                    entry = decode(call('getmempoolentry', txid))
                    require(entry['wtxid'] == case['wtxid'] and entry['weight'] == case['weight'],
                            'mempool witness or weight differs from the signed case')
                    cost = 4 * case['outputs'] if case['kind'] == 'pkh' else 0
                    predicted = (max(case['weight'], price * cost) + 3) // 4
                    observed = entry['vsize']
                    require(observed == predicted, f'Core disagrees at {price} for {txid}')
                    case['policy_vb'][price] = observed
        for case in cases:
            measured = case['policy_vb']
            baseline = case['weight_vb']
            require(measured[20] == measured[34] == baseline, 'address bound failed')
            if case['kind'] == 'pkh' and case['outputs'] == 100:
                require(baseline < measured[35] < measured[40], 'missing sharpness witness')
            else:
                require(set(measured.values()) == {baseline}, 'control changed size')
            del case['raw']
        print(json.dumps({'result': 'PASS', 'core': info['subversion'], 'verify_cmd': VERIFY,
                          'max_uniform_integer_bytes_per_sigop': 34, 'cases': cases,
                          'scope': 'Five address templates and native P2TR key-path inputs. Apply independently to both transactions. This measures individual mempool size.'}))


if __name__ == '__main__':
    main()
