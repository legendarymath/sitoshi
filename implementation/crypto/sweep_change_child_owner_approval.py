"""Exercise separate owner approval for a child spending a sweep's change.

Bitcoin Core supplies transaction decoding, descriptor-wallet signatures and an
independent check of actual fees. The owner button is simulated in process.
The parent receipt and fresh internal return script are signer-owned inputs.
This fixture covers one parent and one direct child, evaluated independently
for each quote. It does not model descendant chains or durable device storage.
"""

import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
from dataclasses import dataclass
from decimal import Decimal


SAT = 100_000_000
SEQUENCE = 0xfffffffd


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def btc(sats):
    return format(Decimal(sats) / SAT, '.8f')


def sats(value):
    amount = Decimal(str(value)) * SAT
    check(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


def binary(name):
    for candidate in (os.environ.get(name.upper().replace('-', '_')), shutil.which(name),
                      '/opt/bitcoin/bin/' + name, '/usr/local/bin/' + name):
        if candidate and os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return candidate
    raise RuntimeError('Missing executable ' + name)


class Core:
    def __init__(self, directory, port):
        common = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        self.cli = [binary('bitcoin-cli')] + common
        # The funding wallet needs a fee rate before regtest has fee estimates.
        self.node = subprocess.Popen([binary('bitcoind')] + common + [
            '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0',
            '-fallbackfee=0.00002000', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def connect(self):
        self.call('getblockchaininfo', wait=True)

    def call(self, method, *args, wallet=None, wait=False):
        command = list(self.cli)
        if wait:
            command += ['-rpcwait', '-rpcwaittimeout=30']
        if wallet:
            command.append('-rpcwallet=' + wallet)
        command.append(method)
        command.extend(a if isinstance(a, str) else json.dumps(a, separators=(',', ':')) for a in args)
        run = subprocess.run(command, capture_output=True, text=True, timeout=60)
        check(run.returncode == 0, method + ': ' + run.stderr.strip())
        output = run.stdout.strip()
        if output.startswith(('{', '[')):
            return json.loads(output, parse_float=Decimal)
        return output

    def close(self):
        if self.node.poll() is None:
            self.node.terminate()
            try:
                self.node.wait(timeout=20)
            except subprocess.TimeoutExpired:
                self.node.kill()
                self.node.wait()


def new_address(core, wallet, internal=False):
    if internal:
        return core.call('getrawchangeaddress', 'bech32m', wallet=wallet)
    return core.call('getnewaddress', '', 'bech32m', wallet=wallet)


def spend(core, inputs, outputs):
    return core.call('createrawtransaction', inputs, [{address: btc(value)} for address, value in outputs], 0, True)


def sign(core, raw):
    result = core.call('signrawtransactionwithwallet', raw, wallet='signer')
    check(result['complete'], 'wallet could not sign all inputs')
    return result['hex']


@dataclass(frozen=True)
class Parent:
    txid: str
    wtxid: str
    change_vout: int
    change_sat: int
    change_script: str
    fee_sat: int
    ceiling_sat: int


class Refused(ValueError):
    pass


class ChildSigner:
    def __init__(self, core, parent, return_address):
        self.core = core
        self.parent = parent
        self.address = return_address
        info = core.call('getaddressinfo', return_address, wallet='signer')
        check(info['ismine'] and info['ischange'], 'return address must come from the internal descriptor')
        self.script = info['scriptPubKey']
        self.pending = None
        self.approved = None
        self.sign_calls = 0

    def review(self, raw):
        self.pending = self.approved = None
        tx = self.core.call('decoderawtransaction', raw)
        if tx['version'] != 2 or tx['locktime'] != 0 or len(tx['vin']) != 1 or len(tx['vout']) != 1:
            raise Refused('child shape')
        vin, out = tx['vin'][0], tx['vout'][0]
        p = self.parent
        if (vin['txid'], vin['vout']) != (p.txid, p.change_vout):
            raise Refused('parent change outpoint')
        if vin['sequence'] != SEQUENCE or vin['scriptSig']['hex'] or 'txinwitness' in vin:
            raise Refused('unsigned input framing')
        if out['scriptPubKey']['hex'] != self.script:
            raise Refused('internal return script')
        returned = sats(out['value'])
        fee = p.change_sat - returned
        if fee <= 0 or returned <= 0:
            raise Refused('child amount')
        screen = {
            'action': 'Approve a new transaction spending sweep change',
            'parent_txid': p.txid, 'parent_wtxid': p.wtxid, 'change_vout': p.change_vout,
            'parent_change_sat': p.change_sat, 'parent_fee_sat': p.fee_sat,
            'parent_replacement_ceiling_sat': p.ceiling_sat, 'child_fee_sat': fee,
            'total_parent_and_child_fee_sat': p.fee_sat + fee,
            'total_above_parent_ceiling_sat': max(0, p.fee_sat + fee - p.ceiling_sat),
            'return_address': self.address, 'returned_to_wallet_sat': returned}
        self.pending = raw
        return screen

    def owner_button(self):
        if self.pending is None:
            raise Refused('no review')
        self.approved, self.pending = self.pending, None

    def release(self, raw):
        approved, self.approved = self.approved, None
        if approved is None or raw != approved:
            raise Refused('exact child approval required')
        self.sign_calls += 1
        return sign(self.core, approved)


def expect_refusal(device, reason, operation):
    before = device.sign_calls
    try:
        operation()
    except Refused as exc:
        check(str(exc) == reason, 'unexpected refusal: ' + str(exc))
    else:
        raise RuntimeError('accepted case requiring refusal: ' + reason)
    check(device.sign_calls == before, 'wallet signed before refusing')


def exercise(core):
    core.call('createwallet', 'funding')
    core.call('createwallet', 'signer')
    miner = new_address(core, 'funding')
    core.call('generatetoaddress', 101, miner)
    addresses = [new_address(core, 'signer') for _ in range(13)]
    funding_id = core.call('sendmany', '', {a: btc(100000) for a in addresses}, wallet='funding')
    core.call('generatetoaddress', 1, miner)
    funding_hex = core.call('gettransaction', funding_id, wallet='funding')['hex']
    funding = core.call('decoderawtransaction', funding_hex)
    deposits = {o['scriptPubKey'].get('address'): o for o in funding['vout']}
    parent_inputs = []
    input_total = 0
    for address in addresses:
        out = deposits[address]
        coin = core.call('gettxout', funding_id, out['n'])
        check(coin['scriptPubKey']['hex'] == out['scriptPubKey']['hex'] and sats(coin['value']) == 100000,
              'funding receipt mismatch')
        input_total += sats(coin['value'])
        parent_inputs.append({'txid': funding_id, 'vout': out['n'], 'sequence': SEQUENCE})
    recipient = new_address(core, 'funding')
    change = new_address(core, 'signer', internal=True)
    signed_parent = sign(core, spend(core, parent_inputs, [(recipient, 1000000), (change, 297600)]))
    decoded = core.call('decoderawtransaction', signed_parent)
    fee = input_total - sum(sats(o['value']) for o in decoded['vout'])
    change_info = core.call('getaddressinfo', change, wallet='signer')
    change_out, = [o for o in decoded['vout'] if o['scriptPubKey']['hex'] == change_info['scriptPubKey']]
    check(change_info['ischange'] and fee == 2400, 'parent approval fixture')
    parent = Parent(decoded['txid'], decoded['hash'], change_out['n'], sats(change_out['value']),
                    change_info['scriptPubKey'], fee, 4000)
    check(core.call('sendrawtransaction', signed_parent) == parent.txid, 'parent broadcast')
    entry = core.call('getmempoolentry', parent.txid)
    check(sats(entry['fees']['base']) == parent.fee_sat and entry['wtxid'] == parent.wtxid, 'parent accounting')
    return_address = new_address(core, 'signer', internal=True)
    device = ChildSigner(core, parent, return_address)
    vin = [{'txid': parent.txid, 'vout': parent.change_vout, 'sequence': SEQUENCE}]
    lo, hi = [spend(core, vin, [(return_address, parent.change_sat - f)]) for f in (1600, 3330)]
    expect_refusal(device, 'exact child approval required', lambda: device.release(lo))
    for reason, raw in [
        ('parent change outpoint', spend(core, [dict(vin[0], vout=1-parent.change_vout)], [(return_address, 295000)])),
        ('internal return script', spend(core, vin, [(recipient, 295000)])),
        ('child shape', spend(core, vin, [(return_address, 290000), (recipient, 5000)])),
        ('child amount', spend(core, vin, [(return_address, parent.change_sat)]))]:
        expect_refusal(device, reason, lambda: device.review(raw))
    device.review(lo)
    device.owner_button()
    expect_refusal(device, 'exact child approval required', lambda: device.release(hi))
    screens = []
    for raw, quoted in ((lo, 1600), (hi, 3330)):
        screen = device.review(raw)
        expect_refusal(device, 'exact child approval required', lambda: device.release(raw))
        device.owner_button()
        signed = device.release(raw)
        expect_refusal(device, 'exact child approval required', lambda: device.release(raw))
        child = core.call('decoderawtransaction', signed)
        witness = child['vin'][0]['txinwitness']
        check(child['txid'] == core.call('decoderawtransaction', raw)['txid'] and
              len(witness) == 1 and len(bytes.fromhex(witness[0])) == 64, 'signed child framing')
        admitted, = core.call('testmempoolaccept', [signed])
        check(admitted['allowed'], 'signed child rejected: ' + str(admitted))
        paid = sats(admitted['fees']['base'])
        total = sats(entry['fees']['base']) + paid
        returned = sats(child['vout'][0]['value'])
        check(paid == quoted == screen['child_fee_sat'] and total == screen['total_parent_and_child_fee_sat']
              and max(0, total - parent.ceiling_sat) == screen['total_above_parent_ceiling_sat']
              and returned == screen['returned_to_wallet_sat'] == parent.change_sat - paid,
              'screen differs from signed child or Core accounting')
        screens.append({'screen': screen, 'child_txid': child['txid'], 'child_vsize': child['vsize'],
                        'core_child_fee_sat': paid, 'core_total_fee_sat': total})
    check(device.sign_calls == 2, 'unexpected number of child signatures')
    check(core.call('getrawtransaction', parent.txid) == signed_parent, 'parent changed')
    print(json.dumps({'result': 'PASS', 'core': core.call('getnetworkinfo')['subversion'],
                      'signed_parent_sha256': hashlib.sha256(bytes.fromhex(signed_parent)).hexdigest(),
                      'parent_vsize': decoded['vsize'], 'parent_ceiling_sat': parent.ceiling_sat,
                      'child_sign_calls': device.sign_calls, 'reviews': screens,
                      'scope': 'fresh standard Taproot regtest fixture; simulated trusted owner button'}))


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-child-approval-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        core = Core(directory, port)
        try:
            core.connect()
            exercise(core)
        finally:
            core.close()


if __name__ == '__main__':
    main()
