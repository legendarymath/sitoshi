"""Check the proposed S22 enrollment boundary on confirmed Core Taproot prevouts.

The trusted fixtures are two disposable seeds and a fixed derivation convention.
The restored worker gets those seeds, the unsigned spend and raw funding history.
It uses only stateless Core RPCs. Core wallet signing is a separate, counted step.
"""
import base64
import hashlib
import hmac
import json
import os
import secrets
import shutil
import socket
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.request
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_seed_restored_funding_origin.json'
WINDOW = 1024
WALLETS = ('s22alice', 's22bob')
ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def rpc(method, args=(), wallet=None):
    port = os.environ['S22_REGTEST_PORT']
    cookie = Path(os.environ['S22_REGTEST_DIR'], 'regtest', '.cookie').read_bytes()
    url = 'http://127.0.0.1:' + port + ('/wallet/' + wallet if wallet else '/')
    data = json.dumps({'jsonrpc': '1.0', 'id': 's22', 'method': method, 'params': args}).encode()
    auth = 'Basic ' + base64.b64encode(cookie).decode()
    req = urllib.request.Request(url, data, {'Authorization': auth, 'Content-Type': 'application/json'})
    try:
        response = urllib.request.urlopen(req, timeout=90)
    except urllib.error.HTTPError as exc:
        response = exc
    with response:
        reply = json.load(response, parse_float=Decimal)
    if reply['error']:
        raise RuntimeError(f'{method} failed: {reply["error"]["code"]}')
    return reply['result']


def master_tprv(seed_hex):
    key = hmac.digest(b'Bitcoin seed', bytes.fromhex(seed_hex), 'sha512')
    scalar = int.from_bytes(key[:32], 'big')
    check(0 < scalar < 0xfffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141, 'invalid BIP32 master')
    payload = bytes.fromhex('04358394') + bytes(9) + key[32:] + b'\x00' + key[:32]
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    n = int.from_bytes(payload + checksum, 'big')
    digits = []
    while n:
        n, digit = divmod(n, 58)
        digits.append(ALPHABET[digit])
    return ''.join(reversed(digits))


def branches(seed, install_wallet=None):
    result = []
    requests = []
    for branch in (0, 1):
        expression = f'tr({master_tprv(seed)}/{branch}/*)'
        info = rpc('getdescriptorinfo', [expression])
        public = info['descriptor']
        addresses = rpc('deriveaddresses', [public, [0, WINDOW - 1]])
        check(len(set(addresses)) == WINDOW, 'descriptor range')
        result.append(addresses)
        if install_wallet:
            requests.append({'desc': expression + '#' + info['checksum'], 'timestamp': 'now', 'active': True, 'internal': bool(branch), 'range': [0, WINDOW - 1]})
    if install_wallet:
        receipts = rpc('importdescriptors', [requests], install_wallet)
        check(len(receipts) == 2 and all(r['success'] for r in receipts), 'wallet descriptor import')
    check(set(result[0]).isdisjoint(result[1]), 'receive and change overlap')
    return result


def output_address(output):
    return output['scriptPubKey'].get('address')


def outpoint(tx, address):
    matches = [v['n'] for v in tx['vout'] if output_address(v) == address]
    check(len(matches) == 1, 'expected one fixture output at address')
    return {'txid': tx['txid'], 'vout': matches[0]}


def unsigned(inputs, addresses, amount):
    return rpc('createrawtransaction', [inputs, [{address: amount} for address in addresses]])


def confirmed(txid):
    tx = rpc('getrawtransaction', [txid, True])
    check(tx['txid'] == txid and rpc('getblockheader', [tx['blockhash']])['confirmations'] > 0, 'fixture is outside active chain')
    return tx


def collect(inputs):
    history = {}
    for inp in inputs:
        funding = confirmed(inp['txid'])
        history[funding['txid']] = funding['hex']
        for parent in funding['vin']:
            check('txid' in parent, 'coinbase enrollment outside fixture')
            if parent['txid'] not in history:
                history[parent['txid']] = confirmed(parent['txid'])['hex']
    return history


class EvidenceError(ValueError):
    pass


def review(raw, history, owned):
    spend = rpc('decoderawtransaction', [raw])
    decoded = {}

    def resolve(txid):
        if txid not in history:
            raise EvidenceError('missing transaction')
        if txid not in decoded:
            tx = rpc('decoderawtransaction', [history[txid]])
            if tx['txid'] != txid:
                raise EvidenceError('transaction ID mismatch')
            decoded[txid] = tx
        return decoded[txid]

    def prevout(inp):
        if 'txid' not in inp:
            raise EvidenceError('no funding outpoint')
        outputs = resolve(inp['txid'])['vout']
        index = inp['vout']
        if not 0 <= index < len(outputs) or outputs[index]['n'] != index:
            raise EvidenceError('output index')
        return outputs[index]

    rows = []
    for inp in spend['vin']:
        try:
            address = output_address(prevout(inp))
            owners = [name for name, scripts in owned.items() if address in scripts]
            if len(owners) != 1:
                raise EvidenceError('unknown or ambiguous deposit')
            name = owners[0]
            origins = [output_address(prevout(parent)) for parent in resolve(inp['txid'])['vin']]
            positions = [i for i, origin in enumerate(origins) if origin in owned[name]]
            rows.append({'wallet': name, 'owned_funding_vin': positions, 'decision': 'self-funded deposit' if positions else 'eligible'})
        except EvidenceError as exc:
            rows.append({'decision': str(exc)})
    return rows


def restored_worker():
    request = json.load(sys.stdin)
    owned = {}
    for wallet, seed in request['seeds'].items():
        receive, change = branches(seed)
        owned[wallet] = set(receive + change)
    print(json.dumps(review(request['raw'], request['history'], owned)))


def restored(raw, history, seeds):
    run = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--restored'], input=json.dumps({'raw': raw, 'history': history, 'seeds': seeds}), text=True, capture_output=True, timeout=120)
    check(run.returncode == 0, 'restored worker failed: ' + run.stderr[-500:])
    return json.loads(run.stdout)


def guarded_sign(raw, history, seeds, owned):
    live = review(raw, history, owned)
    fresh = restored(raw, history, seeds)
    check(live == fresh, 'live and seed-restored decisions differ')
    calls = {wallet: 0 for wallet in WALLETS}
    receipt = {'inputs': fresh, 'signing_calls': calls, 'distinct_history_transactions': len(history), 'raw_history_bytes': sum(len(h) // 2 for h in history.values())}
    if not fresh or any(row['decision'] != 'eligible' for row in fresh):
        return receipt, None
    check({r['wallet'] for r in fresh} == set(WALLETS), 'joint fixture must use both wallets')
    for i, wallet in enumerate(WALLETS):
        calls[wallet] += 1
        signed = rpc('signrawtransactionwithwallet', [raw], wallet)
        check(signed['complete'] == (i == len(WALLETS) - 1), 'unexpected partial signature state')
        raw = signed['hex']
    return receipt, raw


def sats(value):
    amount = Decimal(value) * 100000000
    check(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


def experiment():
    check(rpc('getblockchaininfo')['chain'] == 'regtest', 'expected regtest')
    rpc('createwallet', ['s22source'])
    miner = rpc('getnewaddress', ['', 'bech32m'], 's22source')
    mine = lambda n: rpc('generatetoaddress', [n, miner])
    mine(101)
    seeds = {w: secrets.token_hex(32) for w in WALLETS}
    layouts = {}
    for wallet in WALLETS:
        rpc('createwallet', [wallet, False, True])
        layouts[wallet] = branches(seeds[wallet], wallet)
    a, b = WALLETS
    owned = {w: set(layouts[w][0] + layouts[w][1]) for w in WALLETS}
    check(owned[a].isdisjoint(owned[b]), 'fixture wallets overlap')
    deposits = [layouts[a][0][0], layouts[b][0][-1]]
    changes = [layouts[a][1][-1], layouts[b][1][0]]
    funding_id = rpc('sendmany', ['', dict.fromkeys(deposits, '1.00000000')], 's22source')
    mine(1)
    funding = confirmed(funding_id)
    inputs = [outpoint(funding, addr) for addr in deposits]
    raw = unsigned(inputs, changes, '0.99999000')
    history = collect(inputs)
    receipts = {}
    missing = history.copy()
    del missing[funding['vin'][0]['txid']]
    wrong = dict(history, **{funding_id: history[funding['vin'][0]['txid']]})
    for label, evidence, expected in [('missing_origin', missing, 'missing transaction'), ('wrong_funding_bytes', wrong, 'transaction ID mismatch')]:
        result, signed = guarded_sign(raw, evidence, seeds, owned)
        check(signed is None and [r['decision'] for r in result['inputs']] == [expected, expected] and sum(result['signing_calls'].values()) == 0, label)
        receipts[label] = result
    receipts['external_funding'], signed = guarded_sign(raw, history, seeds, owned)
    positive = receipts['external_funding']
    check([r['wallet'] for r in positive['inputs']] == list(WALLETS) and list(positive['signing_calls'].values()) == [1, 1], 'positive controls')
    sweep_id = rpc('sendrawtransaction', [signed])
    block = mine(1)[0]
    sweep = confirmed(sweep_id)
    check(sweep['blockhash'] == block and sweep_id == rpc('decoderawtransaction', [raw])['txid'], 'settled sweep identity')
    check(all(len(i.get('txinwitness', [])) == 1 and len(i['txinwitness'][0]) == 128 for i in sweep['vin']), 'expected two default Taproot key-path signatures')
    fee = sum(sats(funding['vout'][i['vout']]['value']) for i in inputs) - sum(sats(o['value']) for o in sweep['vout'])
    check(fee == 2000, 'settled fee')
    siblings = [outpoint(sweep, addr) for addr in changes]
    child_history = collect(siblings)
    for label, order in [('change_ab', siblings), ('change_ba', siblings[::-1])]:
        candidate = unsigned(order, deposits, '0.99998000')
        result, signature = guarded_sign(candidate, child_history, seeds, owned)
        check(signature is None and sum(result['signing_calls'].values()) == 0, 'change enrollment reached wallet')
        expected = [(a, [0]), (b, [1])]
        if label == 'change_ba':
            expected.reverse()
        check([(r['wallet'], r['owned_funding_vin']) for r in result['inputs']] == expected and all(r['decision'] == 'self-funded deposit' for r in result['inputs']), 'funding input recognition')
        receipts[label] = result
    return {'schema': 'sitoshi/s22-core-funding-origin/1', 'core_version': rpc('getnetworkinfo')['version'], 'branch_width': WINDOW, 'funding_txid': funding_id, 'sweep_txid': sweep_id, 'blockhash': block, 'settled_fee_sat': fee, 'settled_weight_wu': sweep['weight'], 'trials': receipts, 'scope': 'S22 fresh enrollment only. Isolated unpruned Core node supplied active-chain evidence. Restored workers used disposable seeds, test tr(master/branch/index) paths and stateless Core RPCs. Existing lineages can authorize change under separate rules. This run covers neither the complete R7 ML-DSA signer nor physical device recovery.'}


def binary():
    candidate = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if candidate:
        return candidate
    for root in [Path('/workspace/sitoshi'), Path('/workspace'), Path('/opt')]:
        if root.is_dir():
            for path in root.glob('**/bin/bitcoind'):
                if os.access(path, os.X_OK):
                    return str(path)
    raise RuntimeError('bitcoind executable unavailable')


def main():
    exe = binary()
    with tempfile.TemporaryDirectory(prefix='sitoshi-s22-core-') as directory:
        with socket.socket() as listener:
            listener.bind(('127.0.0.1', 0))
            port = str(listener.getsockname()[1])
        os.environ.update(S22_REGTEST_PORT=port, S22_REGTEST_DIR=directory)
        node = subprocess.Popen([exe, '-regtest', '-datadir=' + directory, '-rpcport=' + port, '-rpcbind=127.0.0.1', '-listen=0', '-connect=0', '-txindex=1', '-fallbackfee=0.0002', '-printtoconsole=0'])
        try:
            deadline = time.monotonic() + 60
            while True:
                check(node.poll() is None, 'isolated bitcoind exited during startup')
                try:
                    rpc('getblockcount')
                    break
                except (OSError, RuntimeError):
                    check(time.monotonic() < deadline, 'regtest RPC startup timeout')
                    time.sleep(0.1)
            data = experiment()
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=45)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
    data['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    data['verify_cmd'] = 'python3 implementation/regtest/sweep_seed_restored_funding_origin.py'
    with tempfile.NamedTemporaryFile(mode='w', dir=DATASET.parent, delete=False) as out:
        json.dump(data, out, sort_keys=True, indent=2)
        out.write('\n')
    os.replace(out.name, DATASET)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(), 'core_version': data['core_version'], 'settled_fee_sat': data['settled_fee_sat'], 'settled_weight_wu': data['settled_weight_wu'], 'trials': data['trials']}, sort_keys=True))


if __name__ == '__main__':
    if sys.argv[1:] == ['--restored']:
        restored_worker()
    else:
        main()
