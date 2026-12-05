"""Measure the premium for an offline key-path replacement quote on Bitcoin Core 28.

All inputs are confirmed P2TR outputs. Each prior has one direct replacement,
no descendants, two outputs and no annex. The wallet knows the exact prior
fee and the unsigned shapes, but has no durable signature-width evidence.
The two wallets sign ordinary payments using their own regtest keys.
"""

import base64
import hashlib
import http.client
import itertools
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_offline_fee_quote_premium.json'
SAT = 100_000_000
DEPOSIT = 2_000_000
PAYMENT = 1_000_000
MODES = tuple(itertools.product(('DEFAULT', 'ALL'), repeat=2))
CASES = tuple(itertools.product((6, 11), (2, 750), MODES, MODES))


def require(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def btc(sats):
    return format(Decimal(sats) / SAT, '.8f')


def sats(value):
    amount = Decimal(str(value)) * SAT
    require(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


@contextmanager
def core_node():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        binary = next((str(p) for p in (Path('/usr/local/bin/bitcoind'), Path('/opt/bitcoin/bin/bitcoind'), Path('/opt/bitcoin-28.0/bin/bitcoind')) if p.is_file()), None)
    require(binary, 'Bitcoin Core bitcoind executable required')
    with tempfile.TemporaryDirectory(prefix='sitoshi-offline-quote-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-datadir=' + directory, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', '-fallbackfee=0.00010000', '-minrelaytxfee=0.00001000', '-incrementalrelayfee=0.00001000', '-printtoconsole=0']
        process = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(directory) / 'regtest' / '.cookie'
        header = {}

        def rpc(method, *params, wallet=None):
            conn = http.client.HTTPConnection('127.0.0.1', port, timeout=30)
            try:
                payload = json.dumps({'jsonrpc': '1.0', 'id': 'sweep', 'method': method, 'params': params})
                conn.request('POST', '/wallet/' + wallet if wallet else '/', payload, header)
                result = json.loads(conn.getresponse().read(), parse_float=Decimal)
            finally:
                conn.close()
            if result['error'] is not None:
                raise RuntimeError(f'{method}: {result["error"]}')
            return result['result']

        try:
            deadline = time.monotonic() + 45
            while True:
                require(process.poll() is None, 'bitcoind exited at startup')
                try:
                    credential = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
                    header.update({'Authorization': 'Basic ' + credential, 'Content-Type': 'application/json'})
                    network = rpc('getnetworkinfo')
                    break
                except (OSError, RuntimeError, http.client.HTTPException):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            require(network['version'] // 10000 == 28, network['subversion'])
            require(rpc('getblockchaininfo')['chain'] == 'regtest', 'wrong chain')
            yield rpc, network['subversion']
        finally:
            if process.poll() is None:
                try:
                    rpc('stop')
                except Exception:
                    process.terminate()
                try:
                    process.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def new_address(rpc, wallet):
    return rpc('getnewaddress', '', 'bech32m', wallet=wallet)


def fund_cases(rpc):
    for name in ('miner', 'left', 'right'):
        rpc('createwallet', name)
    mining = new_address(rpc, 'miner')
    rpc('generatetoaddress', 101, mining)
    groups = []
    outputs = {}
    for n, *_ in CASES:
        addresses = [new_address(rpc, 'left' if i % 2 == 0 else 'right') for i in range(n)]
        groups.append(addresses)
        outputs.update({address: btc(DEPOSIT) for address in addresses})
    require(len(outputs) == sum(map(len, groups)), 'funding address reused')
    txid = rpc('sendmany', '', outputs, wallet='miner')
    funding = rpc('getrawtransaction', txid, True)
    indexes = {out['scriptPubKey']['address']: out['n'] for out in funding['vout'] if sats(out['value']) == DEPOSIT and out['scriptPubKey']['type'] == 'witness_v1_taproot'}
    rpc('generatetoaddress', 1, mining)
    return [[{'txid': txid, 'vout': indexes[a], 'sequence': 4294967293} for a in addresses] for addresses in groups]


def signed_size_bounds(stripped_bytes, inputs):
    # Two marker/flag bytes. Each input adds its item count, item length and signature.
    minimum_weight = 4 * stripped_bytes + 2 + inputs * (1 + 1 + 64)
    maximum_weight = minimum_weight + inputs
    return (minimum_weight + 3) // 4, (maximum_weight + 3) // 4


def offline_quote(prior_fee, prior_min_vb, candidate_max_vb):
    # The fixture pins incremental relay to 1 sat/vB. Core compares integer sat/kvB rates.
    next_rate = (1000 * prior_fee) // prior_min_vb + 1
    rate_floor = (next_rate * candidate_max_vb + 999) // 1000
    incremental_floor = prior_fee + candidate_max_vb
    return max(rate_floor, incremental_floor)


def measure(rpc, case, inputs):
    n, rate, prior_modes, replacement_modes = case
    recipient, change = new_address(rpc, 'miner'), new_address(rpc, 'left')

    def unsigned(fee):
        change_sats = n * DEPOSIT - PAYMENT - fee
        require(change_sats > 1000, 'change depleted')
        return rpc('createrawtransaction', inputs, [{recipient: btc(PAYMENT)}, {change: btc(change_sats)}])

    def sign(fee, modes):
        raw = unsigned(fee)
        for signer, mode in zip(('left', 'right'), modes):
            result = rpc('signrawtransactionwithwallet', raw, [], mode, wallet=signer)
            raw = result['hex']
            require(result['complete'] == (signer == 'right'), ('signer coverage', signer))
        decoded = rpc('decoderawtransaction', raw)
        require(len(decoded['vin']) == n, 'input count')
        for i, item in enumerate(decoded['vin']):
            stack = item['txinwitness']
            width = 64 if modes[i % 2] == 'DEFAULT' else 65
            require(len(stack) == 1 and len(bytes.fromhex(stack[0])) == width, ('witness shape', i, modes))
            if width == 65:
                require(stack[0][-2:] == '01', 'unexpected explicit sighash')
        paid = n * DEPOSIT - sum(sats(out['value']) for out in decoded['vout'])
        require(paid == fee, ('fee readback', paid, fee))
        return raw, decoded

    prior_template = unsigned(0)
    prior_min, prior_max = signed_size_bounds(len(bytes.fromhex(prior_template)), n)
    prior_fee = rate * prior_min
    raw, prior = sign(prior_fee, prior_modes)
    prior_id = rpc('sendrawtransaction', raw)
    entry = rpc('getmempoolentry', prior_id)
    require(not entry['depends'] and not entry['spentby'], 'prior has mempool relatives')
    require(sats(entry['fees']['base']) == prior_fee and entry['vsize'] == prior['vsize'], 'mempool prior readback')
    require(prior_min <= entry['vsize'] <= prior_max, 'prior size outside bounds')
    # The replacement keeps both scripts and changes only the amount of change.
    candidate_template = unsigned(prior_fee + 1)
    candidate_min, candidate_max = signed_size_bounds(len(bytes.fromhex(candidate_template)), n)
    quote = offline_quote(prior_fee, prior_min, candidate_max)
    probes = {}

    def accepts(fee):
        if fee not in probes:
            raw_candidate, candidate = sign(fee, replacement_modes)
            require(candidate_min <= candidate['vsize'] <= candidate_max, 'candidate size outside bounds')
            result = rpc('testmempoolaccept', [raw_candidate])[0]
            require(result['txid'] == candidate['txid'], 'candidate identity')
            probes[fee] = (result['allowed'], candidate['vsize'], result.get('reject-reason', ''))
        return probes[fee][0]

    # Distinct fees give distinct txids. Every probe checks the same mempool prior.
    low, high = prior_fee + 1, quote
    require(accepts(high), ('offline quote refused', case, high, probes[high]))
    require(not accepts(low), ('unexpected low-fee admission', case, low))
    while high - low > 1:
        middle = (high + low) // 2
        if accepts(middle):
            high = middle
        else:
            low = middle
    require(high == low + 1 and accepts(high) and not accepts(low), 'fee boundary')
    require(len({item[1] for item in probes.values()}) == 1, 'replacement vsize varied with fee')
    require(rpc('getmempoolentry', prior_id)['wtxid'] == prior['hash'], 'prior changed during probes')
    return {'inputs': n, 'prior_rate_per_minimum_vb': rate, 'prior_modes_left_right': prior_modes, 'replacement_modes_left_right': replacement_modes, 'prior_txid': prior_id, 'prior_min_vb': prior_min, 'prior_core_vb': entry['vsize'], 'replacement_max_vb': candidate_max, 'replacement_core_vb': probes[high][1], 'prior_fee_sat': prior_fee, 'offline_quote_sat': quote, 'first_admitted_sat': high, 'one_sat_below': {'fee_sat': low, 'reason': probes[low][2]}, 'premium_sat': quote - high, 'core_admission_probes': len(probes)}


def main():
    with core_node() as (rpc, version):
        policy = rpc('getmempoolinfo')
        require(sats(policy['incrementalrelayfee']) == 1000 and sats(policy['minrelaytxfee']) == 1000, 'unexpected fee policy')
        inputs = fund_cases(rpc)
        rows = [measure(rpc, case, group) for case, group in zip(CASES, inputs, strict=True)]
        require(len(rows) == 64 and len({r['prior_txid'] for r in rows}) == len(CASES), 'incomplete or repeated fixture')
        require(all(r['premium_sat'] >= 0 and r['one_sat_below']['reason'] for r in rows), 'boundary evidence missing')
        require(all(rpc('getmempoolentry', r['prior_txid'])['spentby'] == [] for r in rows), 'descendant appeared')
    summaries = []
    for n, rate in itertools.product((6, 11), (2, 750)):
        premiums = [r['premium_sat'] for r in rows if (r['inputs'], r['prior_rate_per_minimum_vb']) == (n, rate)]
        require(len(premiums) == 16, 'missing signing pattern')
        summaries.append({'inputs': n, 'prior_rate_per_minimum_vb': rate, 'min_premium_sat': min(premiums), 'max_premium_sat': max(premiums), 'quotes_at_boundary': premiums.count(0)})
    data = {'result': 'PASS', 'core': version, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'scope': 'Two-wallet Taproot key-path sweeps, 64/65-byte signatures, fixed scripts, one isolated prior, 1000 sat/kvB incremental relay. Admission measured with testmempoolaccept.', 'summary': summaries, 'rows': rows}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as output:
        temp = Path(output.name)
        try:
            json.dump(data, output, indent=2, allow_nan=False)
            output.write('\n')
            output.flush()
            os.fsync(output.fileno())
        except BaseException:
            temp.unlink(missing_ok=True)
            raise
    try:
        require(len(json.loads(temp.read_text())['rows']) == len(CASES), 'dataset readback')
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps({'result': 'PASS', 'core': version, 'cases': len(rows), 'summary': summaries, 'dataset': str(DATASET.relative_to(ROOT))}))


if __name__ == '__main__':
    main()
