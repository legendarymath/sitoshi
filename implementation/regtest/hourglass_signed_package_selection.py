"""Compare R5 template policies on signed, ordinary P2PK migration payments.

Run from any directory with Bitcoin Core 28 bitcoind on PATH or in BITCOIND.
Core signs, admits and mines the transactions. Python applies the proposed R5
rule to the tagged outpoints in this fixture. All amounts are integer satoshis.
"""
import base64
import hashlib
import itertools
import json
import os
from pathlib import Path
import secrets
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from fractions import Fraction
from urllib.error import HTTPError
from urllib.request import Request, urlopen


COIN = 100_000_000
FLOW_LIMIT = COIN
TX_WEIGHT_BUDGET = 3_996_000
ORDER = ('parent', 'child', 'solo60', 'solo40')
DEST = Path(__file__).resolve().parents[2] / 'benchmarks/hourglass_signed_package_selection.json'


def sats(amount):
    value = Decimal(amount) * COIN
    assert value == value.to_integral_value()
    return int(value)


def fresh_regtest_wif():
    order = int('FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141', 16)
    scalar = 1 + secrets.randbelow(order - 1)
    payload = b'\xef' + scalar.to_bytes(32, 'big') + b'\x01'
    digest = hashlib.sha256(hashlib.sha256(payload).digest()).digest()
    number = int.from_bytes(payload + digest[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    digits = []
    while number:
        number, remainder = divmod(number, 58)
        digits.append(alphabet[remainder])
    return ''.join(reversed(digits))


def unsigned(outpoint, outputs):
    txid, vout = outpoint
    data = bytearray(struct.pack('<iB', 2, 1))
    data.extend(bytes.fromhex(txid)[::-1] + struct.pack('<IBI', vout, 0, 0xffffffff))
    assert 0 < len(outputs) < 253
    data.append(len(outputs))
    for amount, script_hex in outputs:
        script = bytes.fromhex(script_hex)
        assert 0 < amount and len(script) < 253
        data.extend(struct.pack('<QB', amount, len(script)) + script)
    return (data + bytes(4)).hex()


def policies(rows):
    def fits(names):
        return (sum(rows[n]['flow_sat'] for n in names) <= FLOW_LIMIT
                and sum(rows[n]['weight_WU'] for n in names) <= TX_WEIGHT_BUDGET)

    def fee(names):
        return sum(rows[n]['fee_sat'] for n in names)

    def ancestors(name, selected):
        needed = {name} - selected
        todo = list(needed)
        while todo:
            for parent in rows[todo.pop()]['parents']:
                if parent not in selected and parent not in needed:
                    needed.add(parent)
                    todo.append(parent)
        return needed

    def greedy(packages):
        selected = set()
        steps = []
        while True:
            best = None
            best_rate = None
            for name in ORDER:
                if name in selected:
                    continue
                bundle = ancestors(name, selected)
                if (not packages and len(bundle) > 1) or not fits(selected | bundle):
                    continue
                rate = Fraction(fee(bundle), sum(rows[n]['vsize'] for n in bundle))
                if best_rate is None or rate > best_rate:
                    best, best_rate = bundle, rate
            if best is None:
                return {'steps': steps, 'fee_sat': fee(selected)}
            steps.append([n for n in ORDER if n in best])
            selected.update(best)

    feasible = []
    for mask in itertools.product((False, True), repeat=len(ORDER)):
        selected = {n for n, include in zip(ORDER, mask) if include}
        if fits(selected) and all(set(rows[n]['parents']) <= selected for n in selected):
            feasible.append((fee(selected), [n for n in ORDER if n in selected]))
    optimum = max(value for value, _ in feasible)
    return {'ready_only': greedy(False), 'ancestor_package': greedy(True),
            'oracle': {'subsets_examined': 2 ** len(ORDER), 'feasible_subsets': len(feasible),
                       'fee_sat': optimum, 'winners': [ns for value, ns in feasible if value == optimum]}}


def experiment(rpc):
    assert rpc('getblockchaininfo')['chain'] == 'regtest'
    version = rpc('getnetworkinfo')['subversion']
    rpc('createwallet', 'bench')

    def wallet(method, *params):
        return rpc(method, *params, wallet=True)

    address = wallet('getnewaddress', '', 'bech32')
    payment_script = wallet('getaddressinfo', address)['scriptPubKey']
    rpc('generatetoaddress', 101, address)
    coin = next(u for u in wallet('listunspent') if sats(u['amount']) > 5 * COIN)
    wif = fresh_regtest_wif()
    desc = rpc('getdescriptorinfo', 'pk(' + wif + ')')['descriptor'].split('#')[0]
    assert desc.startswith('pk(') and desc.endswith(')')
    pubkey = bytes.fromhex(desc[3:-1])
    assert len(pubkey) == 33 and pubkey[0] in (2, 3)
    tagged_script = '21' + pubkey.hex() + 'ac'
    initial = 150_000_000
    funding = unsigned((coin['txid'], coin['vout']), [(initial, tagged_script)] * 3 +
                       [(sats(coin['amount']) - 3 * initial - 2_000, payment_script)])
    signed = wallet('signrawtransactionwithwallet', funding)
    assert signed['complete']
    funding_id = rpc('sendrawtransaction', signed['hex'])
    snapshot_hash = rpc('generatetoaddress', 1, address)[0]
    tagged = {}
    for index in range(3):
        out = rpc('gettxout', funding_id, index)
        assert out['confirmations'] == 1 and out['scriptPubKey']['hex'] == tagged_script
        tagged[(funding_id, index)] = sats(out['value'])
    snapshot_tags = dict(tagged)
    rows, labels = {}, {}

    def admit(name, prevout, flow, requested_fee):
        input_sat = tagged.pop(prevout)
        tx = unsigned(prevout, [(flow - requested_fee, payment_script), (input_sat - flow, tagged_script)])
        sig = rpc('signrawtransactionwithkey', tx, [wif])
        assert sig['complete']
        decoded = rpc('decoderawtransaction', sig['hex'])
        txid = rpc('sendrawtransaction', sig['hex'])
        assert txid == decoded['txid']
        entry = rpc('getmempoolentry', txid)
        vin, = decoded['vin']
        assert (vin['txid'], vin['vout']) == prevout
        credit = 0
        for output in decoded['vout']:
            if output['scriptPubKey']['hex'] == tagged_script:
                amount = sats(output['value'])
                tagged[(txid, output['n'])] = amount
                credit += amount
        fee = input_sat - sum(sats(o['value']) for o in decoded['vout'])
        debit = max(0, input_sat - credit)
        assert fee == requested_fee == sats(entry['fees']['base']) and debit == flow
        assert (decoded['weight'], decoded['vsize']) == (entry['weight'], entry['vsize'])
        parents = [labels[t] for t in entry['depends']]
        assert parents == (['parent'] if name == 'child' else [])
        labels[txid] = name
        rows[name] = {'txid': txid, 'prevout': list(prevout), 'tagged_input_sat': input_sat,
                      'tagged_change_sat': credit, 'flow_sat': debit, 'fee_sat': fee,
                      'weight_WU': entry['weight'], 'vsize': entry['vsize'], 'parents': parents}
        return txid

    parent = admit('parent', (funding_id, 0), 60_000_000, 1_200)
    admit('child', (parent, 1), 40_000_000, 12_000)
    admit('solo60', (funding_id, 1), 60_000_000, 4_200)
    admit('solo40', (funding_id, 2), 40_000_000, 1_800)
    result = policies(rows)
    first = [n for step in result['ancestor_package']['steps'] for n in step]
    assert result['oracle']['winners'] == [first] == [['parent', 'child']]
    assert result['ready_only']['fee_sat'] == rows['solo60']['fee_sat'] + rows['solo40']['fee_sat']
    assert result['ready_only']['fee_sat'] < result['ancestor_package']['fee_sat'] == result['oracle']['fee_sat']
    blocks = []
    confirmed_tags = dict(snapshot_tags)
    for names in (first, [n for n in ORDER if n not in first]):
        ids = [rows[n]['txid'] for n in names]
        blockhash = rpc('generateblock', address, ids)['hash']
        block = rpc('getblock', blockhash, 2)
        assert [tx['txid'] for tx in block['tx'][1:]] == ids
        block_debit = 0
        for tx in block['tx'][1:]:
            vin, = tx['vin']
            amount = confirmed_tags.pop((vin['txid'], vin['vout']))
            change = 0
            for out in tx['vout']:
                if out['scriptPubKey']['hex'] == tagged_script:
                    value = sats(out['value'])
                    confirmed_tags[(tx['txid'], out['n'])] = value
                    change += value
            block_debit += max(0, amount - change)
        assert block_debit == sum(rows[n]['flow_sat'] for n in names) == FLOW_LIMIT
        stats = rpc('getblockstats', blockhash, ['totalfee'])
        assert stats['totalfee'] == sum(rows[n]['fee_sat'] for n in names)
        blocks.append({'hash': blockhash, 'payments': names, 'flow_sat': block_debit,
                       'weight_including_coinbase_WU': block['weight'], 'fees_sat': stats['totalfee']})
    assert not rpc('getrawmempool') and confirmed_tags == tagged
    for (txid, vout), amount in confirmed_tags.items():
        out = rpc('gettxout', txid, vout)
        assert sats(out['value']) == amount and out['scriptPubKey']['hex'] == tagged_script
    return {'proposal': 'sit-bip-0401-exposed-key-rate-limit', 'revision': 'R5', 'bitcoin_core': version,
            'activation_snapshot_hash': snapshot_hash, 'block_flow_limit_sat': FLOW_LIMIT,
            'template_tx_weight_budget_WU': TX_WEIGHT_BUDGET, 'payments': rows, 'first_block_selection': result,
            'first_block_fee_gain_sat': blocks[0]['fees_sat'] - result['ready_only']['fee_sat'],
            'confirmed_blocks': blocks, 'two_block_fees_sat': sum(b['fees_sat'] for b in blocks),
            'scope': 'One fixed wallet workload. Both selection policies apply the same R5 limit in Python. Core supplies signed transaction fees, weights, dependencies and confirmations. The exact oracle covers this four-payment queue. Miner adoption and general fee-market performance remain open.'}


def run():
    with tempfile.TemporaryDirectory(prefix='sitoshi-package-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(tmp) / 'regtest/.cookie'
        def rpc(method, *params, wallet=False):
            endpoint = 'http://127.0.0.1:' + str(port) + ('/wallet/bench' if wallet else '/')
            auth = base64.b64encode(cookie.read_bytes().strip()).decode()
            body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
            req = Request(endpoint, data=body, headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(req, timeout=60) as response:
                    reply = json.load(response, parse_float=Decimal)
            except HTTPError as exc:
                with exc:
                    raise RuntimeError(method + ' ' + exc.read().decode()) from exc
            if reply['error']:
                raise RuntimeError(method + ' ' + str(reply['error']))
            return reply['result']

        proc = subprocess.Popen([os.environ.get('BITCOIND', 'bitcoind'), '-regtest', '-datadir=' + tmp,
                                 '-rpcport=' + str(port), '-listen=0', '-discover=0', '-dnsseed=0',
                                 '-printtoconsole=0', '-fallbackfee=0.0001'])
        try:
            deadline = time.monotonic() + 45
            while True:
                if proc.poll() is not None:
                    raise RuntimeError('Private regtest node exited during startup')
                try:
                    rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            return experiment(rpc)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with Python assertions enabled')
    receipt = run()
    DEST.parent.mkdir(exist_ok=True, parents=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DEST.parent, delete=False) as output:
        json.dump(receipt, output, indent=2)
        output.write('\n')
    os.replace(output.name, DEST)
    print(json.dumps(receipt, indent=2))
    print('PASS benchmarks/hourglass_signed_package_selection.json')
