"""Measure output review from a saved public change descriptor on a private regtest."""
import hashlib
import json
import os
from decimal import Decimal
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_restored_change_descriptor.json'
VERIFY = 'python3 implementation/regtest/sweep_restored_change_descriptor.py'
GATE_SCRIPT = '0014' + '01' * 20  # Turn 509 identifies this literal in the 0102 fixture.
SAT = 100_000_000


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sats(value):
    amount = Decimal(str(value)) * SAT
    check(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


def btc(amount):
    return format(Decimal(amount) / SAT, '.8f')


def executable(name, env_name):
    path = os.environ.get(env_name) or shutil.which(name)
    if path:
        return path
    for base in ('/workspace/sitoshi/bin', '/opt/bitcoin/bin', '/usr/local/bin'):
        candidate = Path(base) / name
        if candidate.is_file():
            return str(candidate)
    raise RuntimeError(f'{name} unavailable. Set {env_name} to its executable path.')


def run_trial(rpc):
    check(rpc('getblockchaininfo')['chain'] == 'regtest', 'incorrect chain')
    version = rpc('getnetworkinfo')['version']
    payer, recipient = 'payer', 'recipient'
    for wallet in (payer, recipient):
        rpc('createwallet', wallet)

    # Capture the public descriptor before issuing any change address.
    entries = rpc('listdescriptors', wallet=payer)['descriptors']
    internal = [e for e in entries if e['active'] and e.get('internal') and e['desc'].startswith('wpkh(')]
    check(len(internal) == 1 and internal[0]['next_index'] == 0, 'fresh internal wpkh descriptor required')
    descriptor = internal[0]['desc']
    change = [rpc('getrawchangeaddress', 'bech32', wallet=payer) for _ in range(3)]
    recipient_address = rpc('getnewaddress', '', 'bech32', wallet=recipient)
    fixture_address = rpc('decodescript', GATE_SCRIPT)['address']
    mining_address = rpc('getnewaddress', '', 'bech32', wallet=payer)
    check(len(set(change + [recipient_address, fixture_address, mining_address])) == 6, 'fixture address collision')
    for address in change:
        info = rpc('getaddressinfo', address, wallet=payer)
        check(info['ismine'] and info['ischange'], 'live wallet disagrees with change issuance')

    rpc('generatetoaddress', 108, mining_address)
    coins = sorted(rpc('listunspent', 101, wallet=payer), key=lambda c: (c['txid'], c['vout']))
    check(len(coins) >= 4, 'four mature funding outputs required')
    # Each transaction is an independently authorized payment using a distinct coin.
    # The two-recipient control explicitly authorizes both amounts as payments.
    plans = [
        ('change_last', [recipient_address, change[0]], 0, [1]),
        ('change_first', [change[1], recipient_address], 1, [0]),
        ('two_recipients', [recipient_address, fixture_address], 0, []),
        ('next_change_index', [recipient_address, change[2]], 0, [1]),
    ]
    prepared = []
    for coin, (name, addresses, primary, issued_change) in zip(coins, plans):
        prevout = rpc('gettxout', coin['txid'], coin['vout'])
        value = sats(prevout['value'])
        amounts = [value - 70_000 - 2_000] * 2
        amounts[primary] = 70_000
        check(min(amounts) > 0, 'fixture input too small')
        outputs = [{addr: btc(amount)} for addr, amount in zip(addresses, amounts)]
        inputs = [{'txid': coin['txid'], 'vout': coin['vout']}]
        unsigned = rpc('createrawtransaction', inputs, outputs)
        signed = rpc('signrawtransactionwithwallet', unsigned, wallet=payer)
        check(signed['complete'], f'incomplete fixture {name}')
        txid = rpc('sendrawtransaction', signed['hex'])
        prepared.append((name, txid, signed['hex'], value, addresses, amounts, issued_change))

    block = rpc('generatetoaddress', 1, mining_address)[0]
    mined_block = rpc('getblock', block, 1)
    block_txids = mined_block['tx']
    check(set(block_txids[1:]) == {p[1] for p in prepared} and len(block_txids) == 5, 'unexpected block contents')
    for wallet in (payer, recipient):
        rpc('unloadwallet', wallet)
    check(rpc('listwallets') == [], 'review requires all wallets unloaded')

    def script(address):
        return rpc('validateaddress', address)['scriptPubKey']

    profiles = {}
    for end in (1, 2):
        derived = rpc('deriveaddresses', descriptor, [0, end])
        check(derived == change[:end + 1], 'public derivation differs from live issuance')
        profiles[end] = {script(address) for address in derived}
    check(GATE_SCRIPT not in profiles[2], 'fixture script unexpectedly matches the test descriptor')

    rows = []
    for name, txid, signed_hex, value, addresses, amounts, issued_change in prepared:
        raw = rpc('getrawtransaction', txid, False, block)
        check(raw == signed_hex, f'mined witness differs for {name}')
        decoded = rpc('decoderawtransaction', raw)
        outputs = [{'n': v['n'], 'script': v['scriptPubKey']['hex'], 'sat': sats(v['value'])} for v in decoded['vout']]
        expected = [{'n': i, 'script': script(a), 'sat': amounts[i]} for i, a in enumerate(addresses)]
        check(outputs == expected, f'mined outputs differ from the authorized plan for {name}')
        check(all(len(o['script']) == 44 and o['script'].startswith('0014') for o in outputs), 'mixed script types')
        fee = value - sum(o['sat'] for o in outputs)
        check(fee == 2_000, 'incorrect mined fee')
        reviews = {}
        for end, known in profiles.items():
            # Only exact matches may collapse into change. Show every other script and amount.
            recognized = [o['n'] for o in outputs if o['script'] in known]
            shown = [o for o in outputs if o['script'] not in known]
            expected_change = [] if name == 'next_change_index' and end == 1 else issued_change
            check(recognized == expected_change, f'{name} change classification at index {end}')
            check(shown == [o for o in expected if o['n'] not in expected_change], f'{name} incomplete review')
            reviews[f'indices_0_to_{end}'] = {'recognized_change_vouts': recognized, 'displayed_outputs': shown,
                                              'displayed_sat': sum(o['sat'] for o in shown)}
        rows.append({'case': name, 'txid': txid, 'wtxid': decoded['hash'], 'weight_wu': decoded['weight'],
                     'input_sat': value, 'fee_sat': fee, 'issued_change_vouts': issued_change,
                     'mined_outputs': outputs, 'reviews': reviews})
    stats = rpc('getblockstats', mined_block['height'], ['blockhash', 'totalfee'])
    check(stats['blockhash'] == block, 'block statistics refer to a different block')
    block_fee = stats['totalfee']
    check(sum(row['fee_sat'] for row in rows) == block_fee, 'block fee reconciliation failed')
    return {'schema': 'sitoshi/restored-change-descriptor/1', 'core_version': version, 'blockhash': block,
            'block_fee_sat': block_fee, 'public_test_descriptor': descriptor, 'fixture_script': GATE_SCRIPT,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY,
            'scope': 'Bitcoin Core P2WPKH transactions and public descriptor recovery. The review is a software model. R5.2 signer execution, descriptor authentication and physical display behavior are outside this measurement.',
            'rows': rows}


def main():
    daemon = executable('bitcoind', 'BITCOIND')
    client = executable('bitcoin-cli', 'BITCOIN_CLI')
    with tempfile.TemporaryDirectory(prefix='sitoshi-descriptor-review-') as directory:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        shared = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        with (Path(directory) / 'console.log').open('w') as log:
            node = subprocess.Popen([daemon, *shared, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0'], stdout=log, stderr=log)
            def rpc(method, *args, wallet=None):
                cmd = [client, *shared, '-rpcwait', '-rpcwaittimeout=30']
                if wallet is not None:
                    cmd.append('-rpcwallet=' + wallet)
                cmd.extend([method, *(a if isinstance(a, str) else json.dumps(a) for a in args)])
                result = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
                if result.returncode:
                    raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
                raw = result.stdout.strip()
                if raw.startswith(('{', '[')):
                    return json.loads(raw, parse_float=Decimal)
                return raw
            try:
                data = run_trial(rpc)
            finally:
                if node.poll() is None:
                    node.terminate()
                    try:
                        node.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        node.kill()
                        node.wait()
    payload = json.dumps(data, indent=2, sort_keys=True) + '\n'
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, encoding='utf-8', delete=False) as tmp:
        tmp.write(payload)
    os.replace(tmp.name, DATASET)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(),
                      'core_version': data['core_version'], 'block_fee_sat': data['block_fee_sat'],
                      'displayed_sat': {row['case']: {k: v['displayed_sat'] for k, v in row['reviews'].items()} for row in data['rows']}}))


if __name__ == '__main__':
    main()
