"""Mine a partial fee-budget rollover alongside an outstanding old-cohort payment.

Wallet-policy experiment on stock Bitcoin Core. The enrollment records, destination
scripts and approved rollover txid are trusted. The newly enrolled coin contributes
value and zero fee allowance. This does not qualify enrollment provisioning or a
hardware signer. No proposed PQ opcode is used by these Taproot key-path spends.
"""
import base64
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks/sit_bip_shared_partial_cohort_rollover.json'
COIN = Decimal(100_000_000)
CAP = 10_280
PER_COIN = 1_285


def sats(amount):
    value = Decimal(str(amount)) * COIN
    if value != value.to_integral_value():
        raise ValueError('fractional satoshi')
    return int(value)


def btc(value):
    return format(Decimal(value) / COIN, '.8f')


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def bitcoind_path():
    for candidate in (os.environ.get('BITCOIND'), shutil.which('bitcoind'), '/opt/bitcoin/bin/bitcoind', '/usr/local/bin/bitcoind'):
        if candidate and os.access(candidate, os.X_OK) and Path(candidate).is_file():
            return candidate
    for base in (Path('/workspace/sitoshi'), Path('/workspace'), Path('/opt')):
        for binary in sorted(base.glob('bitcoin*/bin/bitcoind')):
            if os.access(binary, os.X_OK):
                return str(binary)
    raise FileNotFoundError('bitcoind')


class Core:
    def __init__(self, directory):
        self.directory = Path(directory)
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        self.proc = subprocess.Popen([bitcoind_path(), '-regtest', f'-datadir={directory}', f'-rpcport={self.port}', '-listen=0', '-connect=0', '-dnsseed=0', '-server=1', '-fallbackfee=0.0002', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def rpc(self, method, *args, wallet=None):
        cookie = (self.directory / 'regtest' / '.cookie').read_bytes()
        route = '/wallet/' + wallet if wallet else '/'
        request = Request(f'http://127.0.0.1:{self.port}{route}', data=json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': args}).encode(), headers={'Authorization': 'Basic ' + base64.b64encode(cookie).decode(), 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=30) as response:
                reply = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
        if reply.get('error'):
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    def ready(self):
        deadline = time.monotonic() + 45
        while time.monotonic() < deadline:
            if self.proc.poll() is not None:
                raise RuntimeError('isolated bitcoind exited during startup')
            try:
                self.rpc('getblockchaininfo')
                return
            except (FileNotFoundError, URLError, RuntimeError):
                time.sleep(0.15)
        raise TimeoutError('isolated bitcoind startup')

    def close(self):
        if self.proc.poll() is None:
            try:
                self.rpc('stop')
                self.proc.wait(timeout=15)
            except (OSError, RuntimeError, subprocess.TimeoutExpired):
                if self.proc.poll() is None:
                    self.proc.terminate()
                    self.proc.wait(timeout=15)


def outpoint(coin):
    return (coin['txid'], coin['vout'])


def review(tx, inventory, destination):
    """Review a local Core decoding against authenticated prevouts and one payee."""
    coins = {outpoint(c): c for c in inventory}
    require(len(coins) == len(inventory), 'duplicate enrollment')
    refs = [outpoint(v) for v in tx['vin']]
    if not refs or len(set(refs)) != len(refs) or any(r not in coins for r in refs):
        raise ValueError('input enrollment')
    if len(tx['vout']) != 1 or tx['vout'][0]['scriptPubKey']['hex'] != destination:
        raise ValueError('destination')
    available = sum(coins[r]['allowance_sat'] for r in refs)
    output = sats(tx['vout'][0]['value'])
    fee = sum(coins[r]['value_sat'] for r in refs) - output
    if not 0 <= fee <= available:
        raise ValueError('fee outside allowance')
    return {'fee_sat': fee, 'input_allowance_sat': available, 'unused_sat': available - fee, 'output_sat': output}


def restored_review(parent, child, original, new_coin, approved_parent_id, change_script, payee_script):
    if parent['txid'] != approved_parent_id:
        raise ValueError('parent approval')
    origin = review(parent, original, change_script)
    carry = {'txid': approved_parent_id, 'vout': 0, 'value_sat': origin['output_sat'], 'allowance_sat': origin['unused_sat']}
    if outpoint(new_coin) in {outpoint(c) for c in original} | {outpoint(carry)}:
        raise ValueError('deposit identity')
    # A later deposit adds spendable value. Enrollment grants it no new fee budget.
    fresh = {**new_coin, 'allowance_sat': 0}
    if {outpoint(v) for v in child['vin']} != {outpoint(carry), outpoint(fresh)}:
        raise ValueError('rollover inputs')
    return review(child, [carry, fresh], payee_script)


def expect_refusal(reason, function, *args):
    try:
        function(*args)
    except ValueError as exc:
        require(str(exc) == reason, f'expected {reason}, got {exc}')
        return str(exc)
    raise AssertionError(f'expected refusal: {reason}')


def run(core):
    rpc = core.rpc
    rpc('createwallet', 'funder')
    rpc('createwallet', 'owner')

    def address(wallet):
        addr = rpc('getnewaddress', '', 'bech32m', wallet=wallet)
        return addr, rpc('getaddressinfo', addr, wallet=wallet)['scriptPubKey']

    miner, _ = address('funder')
    rpc('generatetoaddress', 101, miner)

    def deposits(count, allowance):
        targets = [address('owner') for _ in range(count)]
        txid = rpc('sendmany', '', {addr: btc(1_000_000) for addr, _ in targets}, wallet='funder')
        decoded = rpc('decoderawtransaction', rpc('gettransaction', txid, wallet='funder')['hex'])
        by_script = {v['scriptPubKey']['hex']: v for v in decoded['vout']}
        result = []
        for _, script in targets:
            vout = by_script[script]
            value = sats(vout['value'])
            require(value == 1_000_000, 'deposit funding amount')
            result.append({'txid': txid, 'vout': vout['n'], 'value_sat': value, 'script_hex': script, 'allowance_sat': allowance})
        rpc('generatetoaddress', 1, miner)
        return result

    def payment(inputs, destination, fee):
        value = sum(c['value_sat'] for c in inputs) - fee
        refs = [{'txid': c['txid'], 'vout': c['vout']} for c in inputs]
        return rpc('createrawtransaction', refs, {destination: btc(value)})

    def sign(raw):
        result = rpc('signrawtransactionwithwallet', raw, wallet='owner')
        require(result['complete'], 'incomplete Taproot payment')
        decoded = rpc('decoderawtransaction', result['hex'])
        require(decoded['txid'] == rpc('decoderawtransaction', raw)['txid'], 'signing changed reviewed payment')
        return result['hex'], decoded

    original = deposits(8, PER_COIN)
    require(sum(c['allowance_sat'] for c in original) == CAP, 'initial cohort cap')
    old_addr, old_script = address('funder')
    change_addr, change_script = address('owner')
    payee_addr, payee_script = address('funder')

    # Sign and withhold the old payment before the additional deposit even exists.
    old_raw = payment(original[:4], old_addr, 5_140)
    old_review = review(rpc('decoderawtransaction', old_raw), original, old_script)
    old_hex, old = sign(old_raw)
    parent_raw = payment(original[4:], change_addr, 1_800)
    parent_review = review(rpc('decoderawtransaction', parent_raw), original, change_script)
    parent_hex, parent = sign(parent_raw)
    approved_parent = parent['txid']
    fresh, = deposits(1, 0)
    require(rpc('sendrawtransaction', parent_hex) == approved_parent, 'rollover broadcast')
    carry_coin = {'txid': approved_parent, 'vout': 0, 'value_sat': parent_review['output_sat']}
    join = [carry_coin, fresh]

    def child_review(raw, approval=approved_parent):
        # Reconstruct the allowance for every invocation. No signer ledger is reused.
        return restored_review(rpc('decoderawtransaction', parent_hex), rpc('decoderawtransaction', raw), original, fresh, approval, change_script, payee_script)

    child_raw = payment(join, payee_addr, 3_340)
    child_result = child_review(child_raw)
    controls = {
        'one_sat_above_carry': expect_refusal('fee outside allowance', child_review, payment(join, payee_addr, 3_341)),
        'missing_carry': expect_refusal('rollover inputs', child_review, payment([fresh], payee_addr, 1_000)),
        'different_payee': expect_refusal('destination', child_review, payment(join, old_addr, 3_340)),
        'different_parent_approval': expect_refusal('parent approval', child_review, child_raw, old['txid']),
    }
    child_hex, child = sign(child_raw)
    require(rpc('sendrawtransaction', child_hex) == child['txid'], 'successor broadcast')
    require(rpc('sendrawtransaction', old_hex) == old['txid'], 'withheld payment broadcast')
    expected = {old['txid']: old_review, approved_parent: parent_review, child['txid']: child_result}
    require(set(rpc('getrawmempool')) == set(expected), 'unexpected mempool membership')
    blockhash, = rpc('generatetoaddress', 1, miner)
    block = rpc('getblock', blockhash, 3)
    mined = {tx['txid']: {'fee_sat': sats(tx['fee']), 'weight_wu': tx['weight']} for tx in block['tx'][1:]}
    require(set(mined) == set(expected), 'unexpected mined transactions')
    for txid, receipt in expected.items():
        require(mined[txid]['fee_sat'] == receipt['fee_sat'], 'mined fee differs from review')
    stats = rpc('getblockstats', block['height'], ['blockhash', 'totalfee'])
    require(stats['blockhash'] == blockhash and stats['totalfee'] == sum(row['fee_sat'] for row in mined.values()) == CAP, 'block fee reconciliation')
    return {'schema': 'sitoshi/shared-sweep/partial-cohort-rollover/1', 'core_version': rpc('getnetworkinfo')['version'], 'cap_sat': CAP, 'original_enrollment': original, 'later_deposit': fresh, 'txids': {'withheld_payment': old['txid'], 'rollover': approved_parent, 'successor_payment': child['txid']}, 'signed_transactions': {'withheld_payment': old_hex, 'rollover': parent_hex, 'successor_payment': child_hex}, 'reviewed_scripts': {'withheld_payee': old_script, 'rollover_change': change_script, 'successor_payee': payee_script}, 'reviews': expected, 'controls': controls, 'mined': mined, 'blockhash': blockhash, 'height': block['height'], 'total_mined_fee_sat': stats['totalfee'], 'scope': 'One partial rollover with one designated change output and a newly received zero-allowance deposit. Authenticated enrollment, payee scripts, approved parent identity and local Core decoding are assumed. Stock Taproot spends exercise wallet fee policy. Physical restore and PQ consensus validation are outside this fixture.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-rollover-') as directory:
        core = Core(directory)
        try:
            core.ready()
            result = run(core)
        finally:
            core.close()
    result['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    data = (json.dumps(result, sort_keys=True, indent=2) + '\n').encode()
    DATA.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATA.parent, delete=False) as tmp:
        tmp.write(data)
    os.replace(tmp.name, DATA)
    print(json.dumps({'dataset': DATA.relative_to(ROOT).as_posix(), 'sha256': hashlib.sha256(data).hexdigest(), 'blockhash': result['blockhash'], 'total_mined_fee_sat': result['total_mined_fee_sat'], 'mined': result['mined'], 'controls': result['controls']}, sort_keys=True))


if __name__ == '__main__':
    main()
