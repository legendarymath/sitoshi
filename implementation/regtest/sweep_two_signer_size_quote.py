#!/usr/bin/env python3
"""Check a pre-signing size quote for two wallets spending native P2TR key paths.

Each input uses one BIP340 signature, with no annex or script path. An unknown
mode spans DEFAULT and ALL. The exact quote requires both wallets to commit to
and use their declared modes. Bitcoin Core supplies and validates the signatures.
"""
import json
import os
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/sweep_two_signer_size_quote.json'
VERIFY = 'python3 implementation/regtest/sweep_two_signer_size_quote.py'
MODES = ('DEFAULT', 'ALL')
OWNERS = ('alice', 'bob')
INPUT_COUNTS = {'alice': 3, 'bob': 10}
SAT = 100_000_000


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sats(value):
    amount = Decimal(str(value)) * SAT
    check(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


def btc(value):
    return format(Decimal(value) / SAT, '.8f')


def bounds(stripped_bytes, owners, plan):
    # The unsigned serialization already includes every CompactSize count,
    # input, and output. Add marker/flag and each serialized witness stack.
    check(stripped_bytes > 0 and owners and set(owners) == set(plan), 'incomplete signer plan')
    low = high = 4 * stripped_bytes + 2
    for owner in owners:
        mode = plan[owner]
        check(mode in (None, *MODES), 'unsupported signature mode')
        low += 66 + int(mode == 'ALL')
        high += 66 + int(mode != 'DEFAULT')
    return {'min_wu': low, 'max_wu': high, 'min_vb': (low + 3) // 4, 'max_vb': (high + 3) // 4}


def binary(name):
    override = os.environ.get(name.upper().replace('-', '_'))
    if override:
        return override
    found = shutil.which(name)
    if found:
        return found
    for base in (Path('/opt'), Path('/tmp'), Path('/workspace'), Path('/usr/local')):
        for pattern in (f'bitcoin*/bin/{name}', f'bitcoin*/src/{name}', f'bin/{name}'):
            for path in sorted(base.glob(pattern)):
                if path.is_file() and os.access(path, os.X_OK):
                    return str(path)
    raise FileNotFoundError(name)


def rpc_client(cli, datadir, port):
    def call(method, *args, wallet=None):
        command = [cli, '-regtest', f'-datadir={datadir}', f'-rpcport={port}', '-rpcwait', '-rpcwaittimeout=30']
        if wallet:
            command.append(f'-rpcwallet={wallet}')
        command.append(method)
        command.extend(a if isinstance(a, str) else json.dumps(a) for a in args)
        result = subprocess.run(command, capture_output=True, text=True, timeout=60)
        if result.returncode:
            raise RuntimeError(f'{method}: {result.stderr.strip()}')
        output = result.stdout.strip()
        try:
            return json.loads(output, parse_float=Decimal)
        except json.JSONDecodeError:
            return output
    return call


def fixture(rpc):
    for wallet in ('miner', *OWNERS):
        rpc('createwallet', wallet)
    mine_to = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 101, mine_to)
    payments = {}
    for owner, count in INPUT_COUNTS.items():
        for _ in range(count):
            payments[rpc('getnewaddress', '', 'bech32m', wallet=owner)] = btc(100_000)
    funding = rpc('sendmany', '', payments, wallet='miner')
    rpc('generatetoaddress', 1, mine_to)
    coins = []
    for owner, count in INPUT_COUNTS.items():
        rows = [r for r in rpc('listunspent', 1, wallet=owner) if r['txid'] == funding]
        check(len(rows) == count, f'{owner} funding count')
        for row in rows:
            script = row['scriptPubKey']
            check(len(script) == 68 and script.startswith('5120') and row['spendable'], 'expected spendable P2TR')
            coins.append((row['vout'], owner, sats(row['amount'])))
    coins.sort()
    inputs = [{'txid': funding, 'vout': i, 'sequence': 4294967293} for i, _, _ in coins]
    return inputs, [o for _, o, _ in coins], sum(v for _, _, v in coins), mine_to


def unsigned(rpc, inputs, destination, amount):
    return rpc('createrawtransaction', inputs, [{destination: btc(amount)}])


def prepare(rpc, raw, owners):
    psbt = rpc('converttopsbt', raw)
    for owner in OWNERS:
        psbt = rpc('walletprocesspsbt', psbt, False, wallet=owner)['psbt']
    fields = rpc('decodepsbt', psbt)['inputs']
    check(len(fields) == len(owners) and all('witness_utxo' in f for f in fields), 'missing BIP341 prevout')
    check(all('final_scriptwitness' not in f for f in fields), 'unexpected prior signature')
    return psbt


def trial(rpc, psbt, order, owners, modes, stripped, fee, txid, rate, initial_estimate):
    # Take the first range before either wallet signs. After the first wallet
    # signs, use its actual witness widths and keep the second mode unknown.
    unknown = dict.fromkeys(OWNERS)
    initial = bounds(stripped, owners, unknown)
    exact = bounds(stripped, owners, modes)
    first, second = order
    part = rpc('walletprocesspsbt', psbt, True, modes[first], wallet=first)
    check(not part['complete'], 'one wallet completed the whole sweep')
    fields = rpc('decodepsbt', part['psbt'])['inputs']
    check(len(fields) == len(owners), 'partial PSBT input count')
    observed_modes = set()
    for owner, field in zip(owners, fields):
        witness = field.get('final_scriptwitness')
        if owner != first:
            check(witness is None, 'first wallet finalized a peer input')
            continue
        check(witness and len(witness) == 1, 'unexpected first-wallet witness shape')
        sig = bytes.fromhex(witness[0])
        check(len(sig) == 64 or (len(sig) == 65 and sig[-1] == 1), 'unexpected Taproot signature')
        observed_modes.add('DEFAULT' if len(sig) == 64 else 'ALL')
    check(observed_modes == {modes[first]}, 'first signer diverged from quote')
    unknown[first] = observed_modes.pop()
    after_first = bounds(stripped, owners, unknown)
    partial_estimate = rpc('analyzepsbt', part['psbt']).get('estimated_vsize')
    finished = rpc('walletprocesspsbt', part['psbt'], True, modes[second], wallet=second)
    check(finished['complete'], 'second wallet did not complete the sweep')
    signed = rpc('finalizepsbt', finished['psbt'])['hex']
    tx = rpc('decoderawtransaction', signed)
    check(tx['txid'] == txid and len(tx['vin']) == len(owners), 'unsigned transaction changed')
    for owner, vin in zip(owners, tx['vin']):
        witness = vin['txinwitness']
        check(len(witness) == 1, 'unexpected finalized witness shape')
        sig = bytes.fromhex(witness[0])
        expected = modes[owner]
        check(len(sig) == 64 if expected == 'DEFAULT' else len(sig) == 65 and sig[-1] == 1, 'final signer mode mismatch')
    check(exact['min_wu'] == exact['max_wu'] == tx['weight'], 'exact quote missed signed weight')
    check(exact['min_vb'] == exact['max_vb'] == tx['vsize'], 'exact quote missed signed vsize')
    check(initial['min_wu'] <= after_first['min_wu'] <= tx['weight'] <= after_first['max_wu'] <= initial['max_wu'], 'signer range missed final weight')
    receipt = rpc('testmempoolaccept', [signed])[0]
    required = rate * tx['vsize']
    check(receipt['allowed'] == (fee >= required), f'admission disagreed: {receipt}')
    if receipt['allowed']:
        check(sats(receipt['fees']['base']) == fee and receipt['vsize'] == tx['vsize'], 'mempool fee receipt')
    else:
        check('fee' in receipt.get('reject-reason', '').lower(), f'unexpected refusal: {receipt}')
    return {'order': list(order), 'modes': modes.copy(), 'txid': txid, 'wtxid': tx['hash'], 'unsigned_range': initial,
            'after_first_range': after_first, 'planned_exact': exact, 'core_unsigned_estimated_vb': initial_estimate,
            'core_partial_estimated_vb': partial_estimate, 'signed_wu': tx['weight'], 'signed_vb': tx['vsize'],
            'fee_sat': fee, 'floor_fee_sat': required, 'allowed': receipt['allowed'], 'reason': receipt.get('reject-reason')}


def benchmark(rpc):
    network = rpc('getnetworkinfo')
    check(network['version'] // 10000 == 28, 'this benchmark targets Bitcoin Core 28')
    inputs, owners, total, destination = fixture(rpc)
    policy = rpc('getmempoolinfo')
    check(sats(policy['minrelaytxfee']) == sats(policy['mempoolminfee']) == 5000, 'unexpected relay floor')
    check(policy['size'] == 0, 'expected empty mempool')
    rate = 5
    template = unsigned(rpc, inputs, destination, total)
    stripped = len(bytes.fromhex(template))
    trials = []
    for a in MODES:
        for b in MODES:
            modes = dict(zip(OWNERS, (a, b)))
            size = bounds(stripped, owners, modes)['min_vb']
            for fee in (rate * size - 1, rate * size):
                raw = unsigned(rpc, inputs, destination, total - fee)
                decoded = rpc('decoderawtransaction', raw)
                check(len(bytes.fromhex(raw)) == stripped and decoded['weight'] == 4 * stripped, 'expected stripped template')
                check(len(decoded['vout']) == 1 and total - sats(decoded['vout'][0]['value']) == fee, 'fee readback')
                psbt = prepare(rpc, raw, owners)
                estimate = rpc('analyzepsbt', psbt).get('estimated_vsize')
                for order in (OWNERS, OWNERS[::-1]):
                    trials.append(trial(rpc, psbt, order, owners, modes, stripped, fee, decoded['txid'], rate, estimate))
    check(len(trials) == 16 and sum(row['allowed'] for row in trials) == 8, 'incomplete boundary coverage')
    check(rpc('getrawmempool') == [], 'trial changed mempool history')
    return {'result': 'PASS', 'core': network['subversion'], 'proposal': 'SIT-BIP-0102 R5.5 wallet display',
            'scope': 'standard P2TR key-path fixture, one signature per input, DEFAULT or ALL, empty regtest mempool',
            'inputs_per_wallet': INPUT_COUNTS, 'stripped_bytes': stripped, 'relay_sat_per_kvb': 5000,
            'verify_cmd': VERIFY, 'trials': trials}


def main():
    daemon, cli = binary('bitcoind'), binary('bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='sitoshi-signer-size-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [daemon, '-regtest', f'-datadir={datadir}', f'-rpcport={port}', '-server=1', '-listen=0', '-connect=0',
                '-fallbackfee=0.00010000', '-minrelaytxfee=0.00005000', '-incrementalrelayfee=0.00001000', '-printtoconsole=0']
        proc = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        rpc = rpc_client(cli, datadir, port)
        try:
            report = benchmark(rpc)
        finally:
            if proc.poll() is None:
                proc.terminate()
            try:
                proc.wait(timeout=30)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATA.parent, delete=False, encoding='utf-8') as out:
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, DATA)
    sizes = {f"{r['modes']['alice']}/{r['modes']['bob']}": r['signed_vb'] for r in report['trials']}
    print(json.dumps({'result': report['result'], 'core': report['core'], 'signed_vb_by_alice_bob_mode': sizes,
                      'admitted': sum(r['allowed'] for r in report['trials']), 'trials': len(report['trials']),
                      'dataset': str(DATA.relative_to(ROOT))}))


if __name__ == '__main__':
    main()
