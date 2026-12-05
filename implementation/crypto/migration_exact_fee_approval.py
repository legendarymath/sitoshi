"""Scope an exceptional Core 28 fee authorization to one reviewed regtest package.

The migration opening is a classical carrier. Its destination and selected coins
stand in for an independently reviewed migration plan. The receipt is trusted
wallet state held in this process. It must never be accepted from a coordinator.
"""
import base64
import hashlib
import json
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import ProxyHandler, Request, build_opener

SAT = 100_000_000
COIN_VALUE = 100 * SAT
APPROVED_FEE = 14_335_151
ANCHOR = bytes.fromhex('51024e73')
MARKER = bytes.fromhex('6a03534954')
SEQUENCE = 0xfffffffd


class Refused(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def approve(condition, message):
    if not condition:
        raise Refused(message)


def sats(value):
    exact = Decimal(str(value)) * SAT
    require(exact == exact.to_integral_value(), 'fractional satoshi')
    return int(exact)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def vector(data):
    require(len(data) < 253, 'fixture requires one-byte CompactSize')
    return bytes([len(data)]) + data


def wire(inputs, outputs):
    require(0 < len(inputs) < 253 and 0 < len(outputs) < 253, 'fixture count')
    body = bytearray(struct.pack('<iB', 3, len(inputs)))
    for txid, index in inputs:
        body.extend(bytes.fromhex(txid)[::-1] + struct.pack('<I', index))
        body.extend(b'\x00' + struct.pack('<I', SEQUENCE))
    body.append(len(outputs))
    for value, script in outputs:
        body.extend(struct.pack('<Q', value) + vector(script))
    return bytes(body) + bytes(4)


@dataclass(frozen=True)
class Approval:
    parent_sha256: str
    parent_txid: str
    reserve: int


def review(parent_raw, decode, approved_inputs, destination, fee_budget):
    # approved_inputs are independently read from the wallet's confirmed UTXOs.
    parent = decode(parent_raw)
    inputs = [(v['txid'], v['vout']) for v in parent['vin']]
    approve(len(inputs) == len(approved_inputs) and set(inputs) == set(approved_inputs), 'funding coins')
    approve(parent['version'] == 3 and parent['locktime'] == 0, 'opening header')
    approve(all(v['sequence'] == SEQUENCE for v in parent['vin']), 'opening sequence')
    total = sum(approved_inputs.values())
    approve(0 < fee_budget < total, 'fee authorization')
    expected = [(total - fee_budget, destination), (fee_budget, ANCHOR)]
    actual = [(sats(v['value']), bytes.fromhex(v['scriptPubKey']['hex'])) for v in parent['vout']]
    approve(actual == expected, 'destination, reserve or parent fee')
    return Approval(sha(parent_raw), parent['txid'], fee_budget)


def submit_reviewed_pair(receipt, parent, child, submit, *, approve_exact_fee=False):
    approve(sha(parent) == receipt.parent_sha256, 'signed parent changed')
    expected = wire([(receipt.parent_txid, 1)], [(0, MARKER)])
    approve(child == expected, 'child differs from reviewed burn')
    # The only input spends the checked reserve. Its only output pays zero.
    # This witness-free child has vsize equal to its serialized byte length.
    quote = (1000 * receipt.reserve + len(child) - 1) // len(child)
    if quote >= SAT:
        approve(approve_exact_fee is True, 'exceptional fee requires owner approval')
        cap = '0'
    else:
        cap = format(Decimal(quote) / SAT, '.8f')
    return submit('submitpackage', [parent.hex(), child.hex()], cap)


def locate_core():
    installed = shutil.which('bitcoind')
    if installed:
        return installed
    for root in (Path('/opt'), Path('/workspace'), Path('/usr/local')):
        for pattern in ('bitcoin*/bin/bitcoind', 'bin/bitcoind'):
            for candidate in sorted(root.glob(pattern)):
                if candidate.is_file():
                    return str(candidate)
    raise RuntimeError('Core bitcoind executable unavailable')


def exercise(rpc):
    network = rpc('getnetworkinfo')
    require(280000 <= network['version'] < 290000, 'requires Core 28.x')
    require(rpc('getblockchaininfo')['chain'] == 'regtest', 'requires regtest')
    rpc('createwallet', 'owner')
    def wallet(method, *params):
        return rpc(method, *params, wallet=True)
    def decode(raw):
        return rpc('decoderawtransaction', raw.hex())

    mining = wallet('getnewaddress', '', 'bech32')
    rpc('generatetoaddress', 104, mining)
    coins = [u for u in wallet('listunspent', 101) if sats(u['amount']) == 50 * SAT and u['spendable']]
    require(len(coins) >= 2, 'two mature subsidy outputs required')
    selected = sorted((u['txid'], u['vout']) for u in coins)[:2]
    amounts = {p: sats(rpc('gettxout', *p)['value']) for p in selected}
    require(sum(amounts.values()) == COIN_VALUE, 'fixture funding value')
    destination_address = wallet('getnewaddress', '', 'bech32m')
    destination = bytes.fromhex(wallet('getaddressinfo', destination_address)['scriptPubKey'])
    denominator = 144 * 997940
    reserve = (2060 * COIN_VALUE * 100 + denominator - 1) // denominator + 65
    require(reserve == APPROVED_FEE, 'CR-R3 reserve at phi=.99')
    unsigned = wire(selected, [(COIN_VALUE - reserve, destination), (reserve, ANCHOR)])
    signed = wallet('signrawtransactionwithwallet', unsigned.hex())
    require(signed['complete'], 'opening signature incomplete')
    parent = bytes.fromhex(signed['hex'])
    receipt = review(parent, decode, amounts, destination, APPROVED_FEE)
    child_input = (receipt.parent_txid, 1)
    child = wire([child_input], [(0, MARKER)])
    child_info = decode(child)
    require(child_info['vsize'] == len(child) == 65, 'owner child size')

    refused = {}
    calls = []
    def record(*args):
        calls.append(args)
    def negative(name, action, reason):
        try:
            action()
        except Refused as exc:
            require(str(exc) == reason, (name, str(exc)))
            refused[name] = reason
        else:
            raise RuntimeError('wallet accepted ' + name)
    negative('different_owner_budget', lambda: review(parent, decode, amounts, destination, APPROVED_FEE - 1), 'destination, reserve or parent fee')
    negative('different_reviewed_destination', lambda: review(parent, decode, amounts, b'\x51', APPROVED_FEE), 'destination, reserve or parent fee')
    negative('missing_approved_coin', lambda: review(parent, decode, {selected[0]: amounts[selected[0]]}, destination, APPROVED_FEE), 'funding coins')
    negative('no_fee_override_approval', lambda: submit_reviewed_pair(receipt, parent, child, record), 'exceptional fee requires owner approval')
    changed = bytearray(parent)
    changed[-5] ^= 1  # last witness byte before nLockTime for the P2WPKH fixture
    changed = bytes(changed)
    changed_info = decode(changed)
    require(changed_info['txid'] == receipt.parent_txid and changed_info['hash'] != decode(parent)['hash'], 'same-txid witness control')
    negative('different_parent_witness', lambda: submit_reviewed_pair(receipt, changed, child, record, approve_exact_fee=True), 'signed parent changed')
    edits = {
        'wrong_anchor_index': wire([(receipt.parent_txid, 0)], [(0, MARKER)]),
        'extra_input': wire([child_input, selected[0]], [(0, MARKER)]),
        'nonzero_output': wire([child_input], [(1, MARKER)]),
        'extra_output': wire([child_input], [(0, MARKER), (0, MARKER)]),
        'different_marker': wire([child_input], [(0, bytes.fromhex('6a03534955'))]),
    }
    for name, altered in edits.items():
        negative(name, lambda: submit_reviewed_pair(receipt, parent, altered, record, approve_exact_fee=True), 'child differs from reviewed burn')
    require(not calls and not rpc('getrawmempool'), 'rejected request reached submission')
    def submit(*args):
        record(*args)
        return rpc(*args)
    result = submit_reviewed_pair(receipt, parent, child, submit, approve_exact_fee=True)
    require(calls == [('submitpackage', [parent.hex(), child.hex()], '0')], 'unexpected submission')
    require(result['package_msg'] == 'success', result)
    ids = [receipt.parent_txid, child_info['txid']]
    fees = [sats(rpc('getmempoolentry', txid)['fees']['base']) for txid in ids]
    require(fees == [0, reserve], ('individual mempool fees', fees))
    block_hash = rpc('generatetoaddress', 1, mining)[0]
    block = rpc('getblock', block_hash, 2)
    require([t['txid'] for t in block['tx'][1:]] == ids, 'mined package identity')
    stats = rpc('getblockstats', block['height'], ['totalfee', 'subsidy'])
    payout = sum(sats(o['value']) for o in block['tx'][0]['vout'])
    require(stats['totalfee'] == payout - stats['subsidy'] == reserve, 'mined fee reconciliation')
    print(json.dumps({'core': network['subversion'], 'fixture': 'classical regtest opening', 'funded_sat': sum(amounts.values()), 'reserve_sat': reserve, 'parent_sha256': receipt.parent_sha256, 'child_vb': child_info['vsize'], 'refusals': refused, 'refused_submit_calls': 0, 'approved_submit_calls': len(calls), 'mempool_fees_sat': fees, 'mined_fee_sat': stats['totalfee'], 'coinbase_sat': payout, 'block': block_hash, 'source_sha256': sha(Path(__file__).read_bytes())}, sort_keys=True))


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-fee-approval-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        proc = subprocess.Popen([locate_core(), '-regtest', '-datadir=' + tmp, '-rpcport=' + str(port), '-listen=0', '-connect=0', '-acceptnonstdtxn=0', '-printtoconsole=0'])
        cookie = Path(tmp) / 'regtest' / '.cookie'
        http = build_opener(ProxyHandler({}))
        def rpc(method, *params, wallet=False):
            url = 'http://127.0.0.1:' + str(port) + ('/wallet/owner' if wallet else '/')
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            req = Request(url, json.dumps({'id': 1, 'method': method, 'params': list(params)}).encode(), {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                response = http.open(req, timeout=45)
            except HTTPError as exc:
                response = exc
            with response:
                reply = json.loads(response.read(), parse_float=Decimal)
            if reply['error'] is not None:
                raise RuntimeError((method, reply['error']))
            return reply['result']
        try:
            deadline = time.monotonic() + 40
            while True:
                require(proc.poll() is None, 'isolated bitcoind exited during startup')
                try:
                    rpc('getblockcount')
                    break
                except (OSError, URLError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            exercise(rpc)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


if __name__ == '__main__':
    main()
