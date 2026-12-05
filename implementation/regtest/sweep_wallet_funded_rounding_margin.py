"""Measure Core 28 wallet-funded PSBT fees at the integer replacement-rate boundary."""

import json
import os
import shutil
import socket
import subprocess
import tempfile
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_wallet_funded_rounding_margin.json'
VERIFY_CMD = 'python3 implementation/regtest/sweep_wallet_funded_rounding_margin.py'
COIN = 100_000_000
DEPOSIT = 1_000_000
PRIOR_RATE = 1_000_000  # sat/kvB
WALLET_RATE = '1000.001'  # sat/vB, as accepted by walletcreatefundedpsbt
INCREMENTAL_RATE = 1000  # sat/kvB


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sats(value):
    amount = Decimal(str(value)) * COIN
    require(amount == amount.to_integral_value(), 'fractional satoshi from RPC')
    return int(amount)


def btc(value):
    return format(Decimal(value) / COIN, '.8f')


def binaries():
    candidates = [Path(p) for p in [shutil.which('bitcoind')] if p]
    for base in (Path('/workspace/sitoshi'), Path('/workspace'), Path('/opt'), Path('/usr/local')):
        candidates.extend(base.glob('bitcoin*/bin/bitcoind'))
        candidates.extend(base.glob('bin/bitcoind'))
    for daemon in candidates:
        cli = daemon.with_name('bitcoin-cli')
        if daemon.is_file() and cli.is_file():
            return daemon, cli
    raise FileNotFoundError('bitcoin-cli and bitcoind are required')


@contextmanager
def fresh_node(directory):
    daemon, cli = binaries()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    common = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
    proc = subprocess.Popen([str(daemon), *common, '-listen=0', '-connect=0', '-dnsseed=0', '-fallbackfee=0.0002', '-incrementalrelayfee=0.00001000', '-bytespersigop=20', '-maxtxfee=1', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def rpc(method, *args, wallet=None, wait=False):
        cmd = [str(cli), *common]
        if wait:
            cmd.extend(['-rpcwait', '-rpcwaittimeout=30'])
        if wallet is not None:
            cmd.append(f'-rpcwallet={wallet}')
        cmd.append(method)
        cmd.extend(arg if isinstance(arg, str) else json.dumps(arg) for arg in args)
        reply = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        if reply.returncode:
            raise RuntimeError(f'{method} failed: {reply.stderr.strip()}')
        raw = reply.stdout.strip()
        try:
            return json.loads(raw, parse_float=Decimal)
        except json.JSONDecodeError:
            return raw

    try:
        info = rpc('getnetworkinfo', wait=True)
        require(info['version'] == 280000, f'expected Core 28.0, got {info["subversion"]}')
        require(sats(info['incrementalfee']) == INCREMENTAL_RATE, 'unexpected incremental relay fee')
        yield rpc, info['subversion']
    finally:
        if proc.poll() is None:
            proc.terminate()
            try:
                proc.wait(timeout=20)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait()


def deposits(rpc, count):
    addresses = [rpc('getnewaddress', '', 'bech32m', wallet='sweep') for _ in range(count)]
    txid = rpc('sendmany', '', {addr: btc(DEPOSIT) for addr in addresses}, wallet='bank')
    wire = rpc('gettransaction', txid, wallet='bank')['hex']
    outputs = rpc('decoderawtransaction', wire)['vout']
    index = {out['scriptPubKey'].get('address'): out for out in outputs}
    points = []
    for addr in addresses:
        out = index[addr]
        require(sats(out['value']) == DEPOSIT and out['scriptPubKey']['type'] == 'witness_v1_taproot', 'unexpected deposit')
        points.append({'txid': txid, 'vout': out['n'], 'sequence': 0xfffffffd})
    return points


def inspect_signed(rpc, wire, points, destination, mode):
    tx = rpc('decoderawtransaction', wire)
    inputs = tx['vin']
    expected = {(p['txid'], p['vout']) for p in points}
    require(len(inputs) == len(points) and {(v['txid'], v['vout']) for v in inputs} == expected, 'wallet changed input set')
    for inp in inputs:
        stack = inp['txinwitness']
        require(len(stack) == 1 and inp['sequence'] == 0xfffffffd, 'unexpected witness or sequence')
        sig = bytes.fromhex(stack[0])
        valid_width = len(sig) == 64 if mode == 'DEFAULT' else len(sig) == 65 and sig[-1] == 1
        require(valid_width, f'unexpected signature for {mode}')
    outputs = tx['vout']
    require(len(outputs) == 1 and outputs[0]['scriptPubKey'].get('address') == destination, 'wallet changed output layout')
    fee = len(points) * DEPOSIT - sats(outputs[0]['value'])
    return {'wire': wire, 'fee': fee, 'vsize': tx['vsize'], 'weight': tx['weight'], 'txid': tx['txid']}


def exact_spend(rpc, points, dest, fee, mode):
    outputs = [{dest: btc(len(points) * DEPOSIT - fee)}]
    raw = rpc('createrawtransaction', points, outputs)
    signed = rpc('signrawtransactionwithwallet', raw, [], mode, wallet='sweep')
    require(signed['complete'], 'raw signing incomplete')
    tx = inspect_signed(rpc, signed['hex'], points, dest, mode)
    require(tx['fee'] == fee, 'exact fee did not survive serialization')
    return tx


def sign_funded(rpc, psbt, points, dest, mode):
    processed = rpc('walletprocesspsbt', psbt, True, mode, wallet='sweep')
    final = rpc('finalizepsbt', processed['psbt'])
    require(final['complete'], 'PSBT signing incomplete')
    return inspect_signed(rpc, final['hex'], points, dest, mode)


def admission(rpc, tx):
    result = rpc('testmempoolaccept', [tx['wire']])[0]
    require(result['txid'] == tx['txid'], 'admission response belongs to another transaction')
    if result['allowed']:
        require(result['vsize'] == tx['vsize'] and sats(result['fees']['base']) == tx['fee'], 'mempool size or fee disagrees with transaction')
    return result


def trial(rpc, points, dest, miner):
    first = points[:1]
    size = exact_spend(rpc, first, dest, 1000, 'DEFAULT')['vsize']
    old = exact_spend(rpc, first, dest, PRIOR_RATE * size // 1000, 'DEFAULT')
    require(old['vsize'] == size and old['fee'] * 1000 == PRIOR_RATE * size, 'prior rate drift')
    options = {'add_inputs': False, 'subtractFeeFromOutputs': [0], 'replaceable': True, 'fee_rate': WALLET_RATE}
    funded = rpc('walletcreatefundedpsbt', points, [{dest: btc(len(points) * DEPOSIT)}], 0, options, True, wallet='sweep')
    require(funded['changepos'] == -1, 'wallet inserted change')
    prepared = []
    for mode in ('DEFAULT', 'ALL'):
        tx = sign_funded(rpc, funded['psbt'], points, dest, mode)
        require(tx['fee'] == sats(funded['fee']), 'wallet-reported fee differs from signed fee')
        # Core compares integer sat/kvB. These large replacements make the strict rate test binding.
        minimum = ((PRIOR_RATE + 1) * tx['vsize'] + 999) // 1000
        require(minimum - 1 >= old['fee'] + tx['vsize'], 'incremental relay charge obscures rate boundary')
        at = exact_spend(rpc, points, dest, minimum, mode)
        below = exact_spend(rpc, points, dest, minimum - 1, mode)
        require(at['weight'] == below['weight'] == tx['weight'], 'boundary controls changed weight')
        for candidate in (tx, at, below):
            require(admission(rpc, candidate)['allowed'], 'candidate failed standalone policy')
        prepared.append((mode, tx, at, below))
    require(prepared[0][1]['txid'] == prepared[1][1]['txid'], 'two signing modes changed the funded body')
    require(prepared[1][1]['weight'] - prepared[0][1]['weight'] == len(points), 'one signature byte per input expected')
    require(rpc('sendrawtransaction', old['wire']) == old['txid'], 'prior submission mismatch')
    entry = rpc('getmempoolentry', old['txid'])
    require(entry['vsize'] == size and sats(entry['fees']['modified']) == old['fee'], 'unexpected conflict policy size or fee delta')
    rows = []
    for mode, tx, at, below in prepared:
        accepted = admission(rpc, at)
        refused = admission(rpc, below)
        wallet_answer = admission(rpc, tx)
        require(accepted['allowed'] and not refused['allowed'] and 'fee' in refused.get('reject-reason', '').lower(), 'one-satoshi boundary not observed')
        margin = tx['fee'] - at['fee']
        require(wallet_answer['allowed'] == (margin >= 0), 'wallet admission disagrees with measured boundary')
        if mode == 'ALL':
            require((tx['vsize'], at['fee']) == {32: (1902, 1902002), 64: (3750, 3750004)}[len(points)], 'Turn 685 boundary drift')
        rows.append({'inputs': len(points), 'sighash': mode, 'prior_fee_sat': old['fee'], 'prior_vsize': size, 'wallet_fee_sat': tx['fee'], 'signed_weight_wu': tx['weight'], 'signed_vsize': tx['vsize'], 'core_minimum_sat': at['fee'], 'one_sat_below_rejection': refused['reject-reason'], 'wallet_margin_sat': margin, 'wallet_allowed': wallet_answer['allowed'], 'wallet_reject_reason': wallet_answer.get('reject-reason')})
    require(rpc('getrawmempool') == [old['txid']], 'admission probes changed the conflict set')
    rpc('generatetoaddress', 1, miner)
    return rows


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-wallet-fee-') as work:
        with fresh_node(work) as (rpc, core):
            for name in ('bank', 'sweep'):
                rpc('createwallet', name)
            miner = rpc('getnewaddress', '', 'bech32m', wallet='bank')
            rpc('generatetoaddress', 101, miner)
            funds = deposits(rpc, 96)
            rpc('generatetoaddress', 1, miner)
            dest = rpc('getnewaddress', '', 'bech32m', wallet='bank')
            rows = trial(rpc, funds[:32], dest, miner) + trial(rpc, funds[32:], dest, miner)
    record = {'result': 'PASS', 'core': core, 'wallet_rpc': 'walletcreatefundedpsbt', 'requested_sat_per_vb': WALLET_RATE, 'bytes_per_sigop': 20, 'incremental_sat_per_kvb': INCREMENTAL_RATE, 'scope': 'One direct conflict with no descendants or local fee adjustments. Native Taproot key-path spends, one output, identical funded body within each signing pair. Measures Core wallet funding and mempool admission. The Sitoshi release display is a separate implementation.', 'verify_cmd': VERIFY_CMD, 'rows': rows}
    payload = json.dumps(record, sort_keys=True, indent=2) + '\n'
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, encoding='utf-8', delete=False) as out:
        temp = Path(out.name)
        out.write(payload)
    try:
        os.replace(temp, DATASET)
    finally:
        temp.unlink(missing_ok=True)
    print(json.dumps(record, sort_keys=True))


if __name__ == '__main__':
    main()
