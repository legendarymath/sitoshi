"""Exercise exact owner approval for a child spending one reviewed sweep change output."""
import json
import os
import socket
import subprocess
import tempfile
from dataclasses import asdict, dataclass, replace
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_change_child_owner_approval.json'
VERIFY = 'python3 implementation/regtest/sweep_change_child_owner_approval.py'
COIN = Decimal(100_000_000)


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def sats(value):
    n = Decimal(str(value)) * COIN
    check(n == n.to_integral_value(), 'fractional satoshi')
    return int(n)


def btc(n):
    return format(Decimal(n) / COIN, '.8f')


class Core:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.options = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        self.process = subprocess.Popen(['bitcoind', *self.options, '-server=1', '-listen=0', '-connect=0', '-discover=0', '-printtoconsole=0', '-fallbackfee=0.0001'])

    def rpc(self, method, *args, wallet=None):
        command = ['bitcoin-cli', *self.options, '-rpcwait', '-rpcwaittimeout=30']
        if wallet is not None:
            command.append('-rpcwallet=' + wallet)
        encoded = [json.dumps(x, separators=(',', ':')) if isinstance(x, (dict, list)) else str(x) for x in args]
        result = subprocess.run([*command, method, *encoded], capture_output=True, text=True, timeout=60)
        check(result.returncode == 0, method + ' failed: ' + result.stderr.strip())
        raw = result.stdout.strip()
        return json.loads(raw, parse_float=Decimal) if raw.startswith(('{', '[')) else raw

    def close(self):
        if self.process.poll() is None:
            try:
                self.rpc('stop')
            finally:
                try:
                    self.process.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    self.process.kill()
                    self.process.wait()


@dataclass(frozen=True)
class ParentReceipt:
    txid: str
    wtxid: str
    fee_sat: int
    change_vout: int
    change_sat: int
    change_script: str


@dataclass(frozen=True)
class Screen:
    parent_txid: str
    parent_wtxid: str
    change_vout: int
    change_spent_sat: int
    child_txid: str
    return_script: str
    wallet_return_sat: int
    parent_fee_sat: int
    child_fee_sat: int
    combined_fee_sat: int


class Refusal(ValueError):
    pass


class ChildSigner:
    def __init__(self, core, receipt, return_script):
        self.core = core
        self.receipt = receipt
        self.return_script = return_script
        self.sign_calls = 0

    def review(self, raw):
        tx = self.core.rpc('decoderawtransaction', raw)
        r = self.receipt
        if len(tx['vin']) != 1 or len(tx['vout']) != 1:
            raise Refusal('child shape')
        source, output = tx['vin'][0], tx['vout'][0]
        if (source.get('txid'), source.get('vout')) != (r.txid, r.change_vout):
            raise Refusal('unreviewed outpoint')
        script = output['scriptPubKey']['hex']
        if script != self.return_script:
            raise Refusal('unexpected return script')
        returned = sats(output['value'])
        if not 0 < returned <= r.change_sat:
            raise Refusal('invalid return amount')
        fee = r.change_sat - returned
        return Screen(r.txid, r.wtxid, r.change_vout, r.change_sat, tx['txid'], script, returned, r.fee_sat, fee, r.fee_sat + fee)

    def release(self, raw, approved_screen, owner_package_limit):
        screen = self.review(raw)
        if screen != approved_screen:
            raise Refusal('exact child approval required')
        if screen.combined_fee_sat > owner_package_limit:
            raise Refusal('combined fee exceeds approval')
        self.sign_calls += 1
        signed = self.core.rpc('signrawtransactionwithwallet', raw, wallet='owner')
        check(signed['complete'], 'incomplete child signature')
        check(self.review(signed['hex']) == screen, 'signed child differs from screen')
        return signed['hex']


def exercise(core):
    rpc = core.rpc
    network = rpc('getnetworkinfo')['subversion']
    for name in ('miner', 'owner'):
        rpc('createwallet', name)
    def address(wallet):
        return rpc('getnewaddress', '', 'bech32m', wallet=wallet)
    def script(wallet, addr):
        return rpc('getaddressinfo', addr, wallet=wallet)['scriptPubKey']
    miner = address('miner')
    rpc('generatetoaddress', 101, miner)
    deposits = [address('owner') for _ in range(13)]
    funding_id = rpc('sendmany', '', {addr: btc(100_000) for addr in deposits}, wallet='miner')
    rpc('generatetoaddress', 1, miner)
    funding = rpc('decoderawtransaction', rpc('gettransaction', funding_id, wallet='miner')['hex'])
    by_script = {o['scriptPubKey']['hex']: o for o in funding['vout']}
    inputs = []
    for addr in deposits:
        out = by_script[script('owner', addr)]
        coin = rpc('gettxout', funding_id, out['n'])
        check(sats(coin['value']) == sats(out['value']) == 100_000 and coin['scriptPubKey']['hex'] == out['scriptPubKey']['hex'], 'funding prevout mismatch')
        inputs.append({'txid': funding_id, 'vout': out['n']})
    payee = address('miner')
    change = rpc('getrawchangeaddress', 'bech32m', wallet='owner')
    back = rpc('getrawchangeaddress', 'bech32m', wallet='owner')
    raw = rpc('createrawtransaction', inputs, [{payee: btc(1_000_000)}, {change: btc(297_600)}])
    signed = rpc('signrawtransactionwithwallet', raw, wallet='owner')
    check(signed['complete'], 'incomplete parent')
    parent = rpc('decoderawtransaction', signed['hex'])
    check([(i['txid'], i['vout']) for i in parent['vin']] == [(i['txid'], i['vout']) for i in inputs], 'parent input mismatch')
    vouts = parent['vout']
    check([(o['scriptPubKey']['hex'], sats(o['value'])) for o in vouts] == [(script('miner', payee), 1_000_000), (script('owner', change), 297_600)], 'parent outputs differ from review')
    fee = sum(sats(funding['vout'][i['vout']]['value']) for i in inputs) - sum(sats(o['value']) for o in vouts)
    receipt = ParentReceipt(parent['txid'], parent['hash'], fee, vouts[1]['n'], sats(vouts[1]['value']), vouts[1]['scriptPubKey']['hex'])
    check(rpc('sendrawtransaction', signed['hex']) == receipt.txid, 'parent broadcast mismatch')
    check(sats(rpc('getmempoolentry', receipt.txid)['fees']['base']) == fee == 2_400, 'parent fee mismatch')
    signer = ChildSigner(core, receipt, script('owner', back))
    def child(child_fee, dest=back, index=receipt.change_vout, locktime=0):
        return rpc('createrawtransaction', [{'txid': receipt.txid, 'vout': index, 'sequence': 4294967293}], [{dest: btc(receipt.change_sat - child_fee)}], locktime)
    low, high = child(1_600), child(3_330)
    low_screen, high_screen = signer.review(low), signer.review(high)
    refused = []
    def refuse(label, transaction, approved, limit, reason):
        before = signer.sign_calls
        try:
            signer.release(transaction, approved, limit)
        except Refusal as err:
            check(str(err) == reason and signer.sign_calls == before, 'wrong refusal: ' + label)
            refused.append({'case': label, 'reason': reason, 'sign_calls': signer.sign_calls - before})
        else:
            raise RuntimeError('released without expected approval: ' + label)
    refuse('parent ceiling alone', low, None, 4_000, 'exact child approval required')
    refuse('exact screen over package limit', high, high_screen, 4_000, 'combined fee exceeds approval')
    refuse('old screen for changed fee', high, low_screen, 5_730, 'exact child approval required')
    refuse('different return destination', child(3_330, dest=payee), high_screen, 5_730, 'unexpected return script')
    refuse('same amounts with changed locktime', child(3_330, locktime=1), high_screen, 5_730, 'exact child approval required')
    rows = []
    for unsigned, approved, limit in ((low, low_screen, 4_000), (high, high_screen, 5_730)):
        signed_hex = signer.release(unsigned, approved, limit)
        admission = rpc('testmempoolaccept', [signed_hex])[0]
        check(admission.get('allowed') is True and sats(admission['fees']['base']) == approved.child_fee_sat, 'Core rejected child or disagreed on fee')
        check(approved.combined_fee_sat == limit, 'fixture package fee mismatch')
        rows.append({'screen': asdict(approved), 'owner_package_limit_sat': limit, 'core_child_fee_sat': sats(admission['fees']['base']), 'vsize': admission['vsize'], 'wtxid': admission['wtxid']})
    check(signer.sign_calls == 2, 'unexpected number of child signatures')
    check(rpc('sendrawtransaction', signed_hex) == high_screen.child_txid, 'broadcast child changed')
    block_id = rpc('generatetoaddress', 1, miner)[0]
    block = rpc('getblock', block_id, 3)
    mined = [t for t in block['tx'] if t['txid'] in (receipt.txid, high_screen.child_txid)]
    check([t['hash'] for t in mined] == [receipt.wtxid, rows[-1]['wtxid']], 'mined witness identity mismatch')
    mined_fees = [sats(t['fee']) for t in mined]
    check(mined_fees == [fee, high_screen.child_fee_sat] and sum(mined_fees) == high_screen.combined_fee_sat, 'mined fees differ from screen')
    wallet_coin = rpc('gettxout', high_screen.child_txid, 0)
    check(sats(wallet_coin['value']) == high_screen.wallet_return_sat and wallet_coin['scriptPubKey']['hex'] == high_screen.return_script, 'mined return differs from screen')
    return {'schema': 'sitoshi/sweep-child-owner-approval/1', 'core': network, 'verify_cmd': VERIFY, 'scope': 'Standard Taproot regtest. The harness supplies the trusted parent receipt, wallet return script and owner decisions. Physical display and PQ script execution are outside this test.', 'parent': asdict(receipt), 'parent_vsize': parent['vsize'], 'original_parent_ceiling_sat': 4_000, 'refusals': refused, 'signed_children': rows, 'block': block_id, 'mined_fees_sat': mined_fees, 'mined_wallet_return_sat': sats(wallet_coin['value'])}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-child-approval-') as directory:
        core = Core(directory)
        try:
            result = exercise(core)
        finally:
            core.close()
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps({'result': 'PASS', 'core': result['core'], 'dataset': str(DATASET.relative_to(ROOT)), 'refusals': len(result['refusals']), 'child_signatures': len(result['signed_children']), 'mined_fees_sat': result['mined_fees_sat'], 'mined_wallet_return_sat': result['mined_wallet_return_sat']}))


if __name__ == '__main__':
    main()
