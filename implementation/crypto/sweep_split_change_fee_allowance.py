"""Check an offline fee allowance for sibling change spends on Bitcoin Core regtest.

Both devices are provisioned with the same immutable receipt digest and issuer key.
Each may spend its assigned outpoint once on chain, returning one output to its
own approved script. The receipt covers this generation only. The experiment
does not implement receipt reissuance, recursive delegation or physical devices.
"""
import hashlib
import json
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal

import oqs


SATS = 100_000_000
DOMAIN = b'Sitoshi/split-change-fee-fixture/v1\x00'
ALGORITHM = 'ML-DSA-44'


def check(ok, message):
    if not ok:
        raise RuntimeError(message)


def sats(value):
    scaled = Decimal(str(value)) * SATS
    check(scaled == scaled.to_integral_value(), 'fractional satoshi')
    return int(scaled)


def btc(value):
    return format(Decimal(value) / SATS, '.8f')


def encode(receipt):
    return DOMAIN + json.dumps(receipt, sort_keys=True, separators=(',', ':'), allow_nan=False).encode('ascii')


def input_ref(txid, index):
    return {'txid': txid, 'vout': index}


def spends_only(tx, ref):
    return len(tx['vin']) == 1 and all(tx['vin'][0].get(k) == v for k, v in ref.items())


def output_record(output):
    return {'amount_sat': sats(output['value']), 'script': output['scriptPubKey']['hex']}


def quota(receipt, index):
    branches = receipt['branches']
    split_fee = receipt['parent_change_sat'] - sum(b['amount_sat'] for b in branches)
    available = receipt['cap_sat'] - receipt['parent_fee_sat'] - split_fee
    check(len(branches) == 2 and index in (0, 1), 'invalid branch layout')
    check(split_fee >= 0 and available >= 0, 'insufficient budget for split')
    share, extra = divmod(available, len(branches))
    return share + int(index < extra)


class Refusal(Exception):
    pass


class BranchSigner:
    def __init__(self, wallet, index, issuer_key, pinned_digest, rpc):
        self.wallet = wallet
        self.index = index
        self.issuer_key = issuer_key
        self.pinned_digest = pinned_digest
        self.rpc = rpc
        self.sign_calls = 0

    def sign(self, receipt, signature, raw):
        message = encode(receipt)
        with oqs.Signature(ALGORITHM) as verifier:
            if not verifier.verify(message, signature, self.issuer_key):
                raise Refusal('receipt signature')
        if hashlib.sha256(message).digest() != self.pinned_digest:
            raise Refusal('receipt enrollment')
        tx = self.rpc(None, 'decoderawtransaction', raw)
        branch = receipt['branches'][self.index]
        if not spends_only(tx, input_ref(receipt['split_txid'], self.index)):
            raise Refusal('branch outpoint')
        if len(tx['vout']) != 1 or tx['vout'][0]['scriptPubKey']['hex'] != branch['return_script']:
            raise Refusal('return script')
        fee = branch['amount_sat'] - sats(tx['vout'][0]['value'])
        if not 0 <= fee <= quota(receipt, self.index):
            raise Refusal('branch fee')
        self.sign_calls += 1
        signed = self.rpc(self.wallet, 'signrawtransactionwithwallet', raw)
        check(signed['complete'], 'incomplete branch signature')
        return signed['hex']


def fixture(rpc):
    wallets = ['funding', 'root', 'left', 'right']
    for wallet in wallets:
        rpc(None, 'createwallet', wallet)

    def address(wallet):
        addr = rpc(wallet, 'getnewaddress', '', 'bech32m')
        return addr, rpc(wallet, 'getaddressinfo', addr)['scriptPubKey']

    miner, _ = address('funding')

    def mine(count=1):
        return rpc(None, 'generatetoaddress', count, miner)[-1]

    def build(ref, outputs):
        return rpc(None, 'createrawtransaction', [ref], [{addr: btc(value)} for addr, value in outputs])

    def send(wallet, raw):
        signed = rpc(wallet, 'signrawtransactionwithwallet', raw)
        check(signed['complete'], 'incomplete root signature')
        tx = rpc(None, 'decoderawtransaction', signed['hex'])
        check(rpc(None, 'sendrawtransaction', signed['hex']) == tx['txid'], 'broadcast txid')
        return tx

    def block_fee(block_hash, ids):
        block = rpc(None, 'getblock', block_hash, 1)
        check(sorted(block['tx'][1:]) == sorted(ids), 'unexpected mined transaction set')
        stats = rpc(None, 'getblockstats', block['height'], ['blockhash', 'totalfee'])
        check(stats['blockhash'] == block_hash, 'fee statistics belong to a different block')
        return stats['totalfee']

    mine(101)
    deposit, deposit_script = address('root')
    funding_id = rpc('funding', 'sendtoaddress', deposit, btc(1_300_000))
    mine()
    funding = rpc(None, 'decoderawtransaction', rpc('funding', 'gettransaction', funding_id)['hex'])
    funding_outputs = [v for v in funding['vout'] if v['scriptPubKey']['hex'] == deposit_script]
    check(len(funding_outputs) == 1, 'ambiguous funding output')
    coin = funding_outputs[0]
    check(sats(coin['value']) == 1_300_000, 'funding amount')
    ref = input_ref(funding_id, coin['n'])
    recipient, recipient_script = address('funding')
    change, change_script = address('root')
    parent = send('root', build(ref, [(recipient, 1_000_000), (change, 297_600)]))
    check(spends_only(parent, ref), 'parent funding link')
    check([output_record(v) for v in parent['vout']] == [
        {'amount_sat': 1_000_000, 'script': recipient_script},
        {'amount_sat': 297_600, 'script': change_script}], 'parent review')
    parent_fee = sats(coin['value']) - sum(sats(v['value']) for v in parent['vout'])
    change_sat = sats(parent['vout'][1]['value'])
    branches = [address(w) for w in wallets[2:]]
    returns = [address(w) for w in wallets[2:]]
    parent_ref = input_ref(parent['txid'], 1)
    split = send('root', build(parent_ref, [(a, 148_000) for a, _ in branches]))
    expected = [{'amount_sat': 148_000, 'script': script} for _, script in branches]
    check(spends_only(split, parent_ref) and [output_record(v) for v in split['vout']] == expected, 'split review')
    base_fee = block_fee(mine(), [parent['txid'], split['txid']])
    check(base_fee == parent_fee + change_sat - sum(b['amount_sat'] for b in expected) == 4000, 'base fees')

    receipt = {'chain': rpc(None, 'getblockhash', 0), 'parent_txid': parent['txid'], 'change_vout': 1,
               'parent_fee_sat': parent_fee, 'parent_change_sat': change_sat, 'split_txid': split['txid'],
               'cap_sat': 7331, 'branches': [dict(b, return_script=r[1]) for b, r in zip(expected, returns)]}
    message = encode(receipt)
    altered = dict(receipt, cap_sat=receipt['cap_sat'] + 2)
    with oqs.Signature(ALGORITHM) as issuer:
        pk = issuer.generate_keypair()
        sig = issuer.sign(message)
        other_sig = issuer.sign(encode(altered))
    pin = hashlib.sha256(message).digest()
    devices = [BranchSigner(w, i, pk, pin, rpc) for i, w in enumerate(wallets[2:])]
    checks = []

    def refuse(device, reason, plan, signature, raw):
        before = device.sign_calls
        try:
            device.sign(plan, signature, raw)
        except Refusal as exc:
            check(str(exc) == reason and device.sign_calls == before, 'wrong refusal or premature signing')
            checks.append([device.wallet, reason])
            return
        raise RuntimeError('accepted invalid review: ' + reason)

    signed_children = []
    shares = [quota(receipt, i) for i in range(2)]
    check(shares == [1666, 1665], 'odd satoshi allocation')
    for i, device in enumerate(devices):
        branch_ref = input_ref(split['txid'], i)
        value = expected[i]['amount_sat'] - shares[i]
        destination = returns[i][0]
        raw = build(branch_ref, [(destination, value)])
        refuse(device, 'branch fee', receipt, sig, build(branch_ref, [(destination, value - 1)]))
        refuse(device, 'branch outpoint', receipt, sig, build(input_ref(split['txid'], 1-i), [(destination, value)]))
        refuse(device, 'return script', receipt, sig, build(branch_ref, [(returns[1-i][0], value)]))
        refuse(device, 'receipt signature', altered, sig, raw)
        refuse(device, 'receipt enrollment', altered, other_sig, raw)
        signed_children.append(device.sign(receipt, sig, raw))
    check([d.sign_calls for d in devices] == [1, 1], 'branch signature count')
    child_ids = [rpc(None, 'sendrawtransaction', raw) for raw in reversed(signed_children)]
    child_fees = block_fee(mine(), child_ids)
    returned = sum(sats(rpc(None, 'decoderawtransaction', raw)['vout'][0]['value']) for raw in signed_children)
    total = base_fee + child_fees
    check(total == parent_fee + change_sat - returned == receipt['cap_sat'], 'mined total versus owner ceiling')
    return {'result': 'PASS', 'core': rpc(None, 'getnetworkinfo')['subversion'], 'base_mined_fees_sat': base_fee,
            'branch_allowances_sat': shares, 'child_mined_fees_sat': child_fees, 'wallet_return_sat': returned,
            'total_mined_fees_sat': total, 'owner_cap_sat': receipt['cap_sat'], 'refusals_before_sign': checks,
            'offchain_receipt_message_bytes': len(message), 'offchain_receipt_signature_bytes': len(sig),
            'scope': 'one pinned split receipt; two standard Taproot branch spends; software signers'}


def main():
    daemon, cli = shutil.which('bitcoind'), shutil.which('bitcoin-cli')
    check(daemon and cli, 'Bitcoin Core binaries required on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-split-fee-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        options = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        process = subprocess.Popen([daemon, *options, '-listen=0', '-connect=0', '-printtoconsole=0', '-fallbackfee=0.00002000'])
        def rpc(wallet, method, *args):
            cmd = [cli, *options]
            if wallet:
                cmd.append('-rpcwallet=' + wallet)
            argv = [a if isinstance(a, str) else json.dumps(a) for a in args]
            run = subprocess.run([*cmd, method, *argv], text=True, capture_output=True, timeout=90)
            check(run.returncode == 0, method + ': ' + run.stderr.strip())
            data = run.stdout.strip()
            return json.loads(data, parse_float=Decimal) if data.startswith(('{', '[')) else data
        try:
            subprocess.run([cli, *options, '-rpcwait', '-rpcwaittimeout=45', 'getblockchaininfo'], check=True, stdout=subprocess.DEVNULL, timeout=50)
            result = fixture(rpc)
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
