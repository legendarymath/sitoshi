"""Measure Core 28's replacement fee boundary using wallet-owned Taproot sweeps."""
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
from collections import Counter
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_large_replacement_fee_rounding.json'
VERIFY = 'python3 implementation/regtest/sweep_large_replacement_fee_rounding.py'
COIN = 100_000_000
INPUT_COUNTS = (8, 32, 64)
PRIOR_RATES = (50, 1000)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def binary(env_name, name):
    path = shutil.which(os.environ.get(env_name, name))
    require(path, f'Cannot find {name}. Set {env_name} to its installed path.')
    return path


def ceil_div(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def quotes(old_fee, old_size, new_size):
    # The configured incremental relay fee is exactly one satoshi per vbyte.
    incremental = old_fee + new_size
    rational = old_fee * new_size // old_size + 1
    old_rate_per_kvb = 1000 * old_fee // old_size
    quantized = ceil_div((old_rate_per_kvb + 1) * new_size, 1000)
    return {
        'incremental_floor_sat': incremental,
        'strict_ratio_quote_sat': max(incremental, rational),
        'integer_sat_per_kvb_quote_sat': max(incremental, quantized),
    }


def run_case(rpc, coins, destination, prior_rate):
    inputs = [{'txid': c['txid'], 'vout': c['vout'], 'sequence': 4294967293} for c in coins]
    total = sum(int(c['amount'] * COIN) for c in coins)

    def sign(fee, mode):
        value = format(Decimal(total - fee) / COIN, '.8f')
        raw = rpc('createrawtransaction', inputs, [{destination: value}])
        signed = rpc('signrawtransactionwithwallet', raw, [], mode)
        require(signed['complete'], 'Wallet could not sign the consolidation')
        tx = rpc('decoderawtransaction', signed['hex'])
        width = 64 if mode == 'DEFAULT' else 65
        require(len(tx['vin']) == len(coins), 'Unexpected input count')
        for vin in tx['vin']:
            stack = vin['txinwitness']
            require(len(stack) == 1 and len(bytes.fromhex(stack[0])) == width, 'Unexpected key-path witness')
        require(len(tx['vout']) == 1 and tx['vout'][0]['scriptPubKey']['type'] == 'witness_v1_taproot', 'Unexpected destination')
        require(total - int(tx['vout'][0]['value'] * COIN) == fee, 'Signed fee mismatch')
        return signed['hex'], tx

    _, pilot = sign(10000, 'DEFAULT')
    prior_fee = prior_rate * pilot['vsize']
    old_hex, old = sign(prior_fee, 'DEFAULT')
    require(old['vsize'] == pilot['vsize'], 'Original size changed after pricing')
    old_id = rpc('sendrawtransaction', old_hex)
    entry = rpc('getmempoolentry', old_id)
    require(entry['ancestorcount'] == entry['descendantcount'] == 1, 'Expected an isolated original')
    require(entry['vsize'] == old['vsize'] and int(entry['fees']['base'] * COIN) == prior_fee, 'Original mempool readback mismatch')
    _, replacement = sign(prior_fee + 1, 'ALL')
    new_size = replacement['vsize']
    require(replacement['weight'] - old['weight'] == len(coins), 'Witness growth differs from one byte per input')
    formulas = quotes(prior_fee, entry['vsize'], new_size)
    probes = {}

    def probe(fee):
        if fee not in probes:
            raw, tx = sign(fee, 'ALL')
            require(tx['weight'] == replacement['weight'], 'Replacement size changed across fee probes')
            result, = rpc('testmempoolaccept', [raw])
            require(result['txid'] == tx['txid'] and result['wtxid'] == tx['hash'], 'RPC examined different bytes')
            reason = result.get('reject-reason', '')
            if result['allowed']:
                require(result['vsize'] == new_size and int(result['fees']['base'] * COIN) == fee, 'Candidate readback mismatch')
            else:
                require('fee' in reason.lower(), f'Non-fee rejection at {fee} sat: {reason}')
            probes[fee] = {'allowed': result['allowed'], 'reason': reason, 'raw': raw, 'txid': tx['txid']}
        return probes[fee]['allowed']

    predictions = [formulas['strict_ratio_quote_sat'], formulas['integer_sat_per_kvb_quote_sat']]
    for predicted in set(predictions):
        probe(predicted)
    low = min(predictions) - 1
    high = max(predictions)
    if probe(low):
        low = prior_fee + 1
    require(not probe(low), 'Could not establish a refused lower bound')
    while not probe(high):
        high = prior_fee + 2 * (high - prior_fee)
        require(high < total and high - prior_fee <= 10_000_000, 'Could not bracket the boundary')
    while low + 1 < high:
        middle = (low + high) // 2
        if probe(middle):
            high = middle
        else:
            low = middle
    require(high == low + 1 and probe(high) and not probe(low), 'Boundary failed')
    new_id = rpc('sendrawtransaction', probes[high]['raw'])
    admitted = rpc('getmempoolentry', new_id)
    pool = set(rpc('getrawmempool'))
    require(new_id == probes[high]['txid'] and new_id in pool and old_id not in pool, 'Original was not replaced')
    require(admitted['vsize'] == new_size and int(admitted['fees']['base'] * COIN) == high, 'Mempool fee or size mismatch')
    matches = [key for key in ('strict_ratio_quote_sat', 'integer_sat_per_kvb_quote_sat') if formulas[key] == high]
    return {
        'inputs': len(coins), 'original_rate_sat_per_vb': prior_rate, 'original_fee_sat': prior_fee,
        'original_vsize': entry['vsize'], 'replacement_vsize': admitted['vsize'],
        'original_weight_wu': old['weight'], 'replacement_weight_wu': replacement['weight'],
        'original_txid': old_id, 'admitted_txid': new_id, **formulas,
        'minimum_admitted_fee_sat': high, 'refused_fee_sat': low, 'refusal_reason': probes[low]['reason'],
        'matching_calculations': matches,
        'fee_probes': [{'fee_sat': fee, 'allowed': row['allowed'], 'reason': row['reason']} for fee, row in sorted(probes.items())],
    }


def measure(datadir):
    daemon = binary('BITCOIND', 'bitcoind')
    cli = binary('BITCOIN_CLI', 'bitcoin-cli')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    flags = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
    node = subprocess.Popen([daemon, *flags, '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0', '-incrementalrelayfee=0.00001000', '-minrelaytxfee=0.00001000'], stdout=subprocess.DEVNULL)

    def rpc(method, *args):
        params = [a if isinstance(a, str) else json.dumps(a, separators=(',', ':')) for a in args]
        command = [cli, *flags, '-rpcwait', '-rpcwaittimeout=20', method, *params]
        result = subprocess.run(command, capture_output=True, text=True, timeout=40)
        require(result.returncode == 0, f'{method}: {result.stderr.strip()}')
        output = result.stdout.strip()
        if output.startswith(('{', '[')):
            return json.loads(output, parse_float=Decimal)
        return output

    try:
        info = rpc('getnetworkinfo')
        require(280000 <= info['version'] < 290000, 'This receipt targets Core 28.x')
        require(rpc('getblockchaininfo')['chain'] == 'regtest', 'Expected regtest')
        policy = rpc('getmempoolinfo')
        for field in ('incrementalrelayfee', 'minrelaytxfee'):
            require(policy[field] * COIN == 1000, f'Unexpected {field}')
        rpc('createwallet', 'rounding')
        mining_address = rpc('getnewaddress', '', 'bech32m')
        count = sum(INPUT_COUNTS) * len(PRIOR_RATES)
        rpc('generatetoaddress', count + 101, mining_address)
        coins = sorted((c for c in rpc('listunspent', 101) if c['spendable']), key=lambda c: (c['txid'], c['vout']))
        require(len(coins) >= count, 'Insufficient mature coinbase outputs')
        rows = []
        offset = 0
        for n in INPUT_COUNTS:
            for rate in PRIOR_RATES:
                rows.append(run_case(rpc, coins[offset:offset + n], rpc('getnewaddress', '', 'bech32m'), rate))
                offset += n
        require(any(r['strict_ratio_quote_sat'] != r['integer_sat_per_kvb_quote_sat'] for r in rows), 'Fixtures did not distinguish the calculations')
        require(any(r['replacement_vsize'] < 1000 for r in rows) and any(r['replacement_vsize'] > 1000 for r in rows), 'Missing size control')
        require(len(rpc('getrawmempool')) == len(rows), 'Expected one surviving replacement per case')
        return {
            'schema': 'sitoshi/sweep-large-replacement-fee-rounding/1', 'core': info['subversion'], 'core_version': info['version'],
            'chain': 'regtest', 'incremental_relay_sat_per_kvb': 1000, 'min_relay_sat_per_kvb': 1000,
            'scope': 'Confirmed P2TR inputs, one wallet-owned P2TR output, DEFAULT original, ALL replacement. Each calculation uses the exact signed sizes. This receipt covers the direct-conflict fee boundary.',
            'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'verify_cmd': VERIFY, 'cases': rows,
        }
    finally:
        if node.poll() is None:
            node.terminate()
            try:
                node.wait(timeout=15)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-rounding-') as directory:
        report = measure(directory)
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        temporary = Path(out.name)
        try:
            json.dump(report, out, indent=2, sort_keys=True, allow_nan=False)
            out.write('\n')
        except BaseException:
            out.close()
            temporary.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(temporary.read_text(encoding='utf-8')) == report, 'Dataset readback failed')
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    counts = Counter(tuple(r['matching_calculations']) for r in report['cases'])
    print(json.dumps({'result': 'PASS', 'core': report['core'], 'dataset': str(DATASET.relative_to(ROOT)), 'match_counts': {','.join(k) or 'neither': v for k, v in counts.items()}, 'boundaries': [{k: r[k] for k in ('inputs', 'original_rate_sat_per_vb', 'replacement_vsize', 'strict_ratio_quote_sat', 'integer_sat_per_kvb_quote_sat', 'minimum_admitted_fee_sat')} for r in report['cases']]}))


if __name__ == '__main__':
    main()
