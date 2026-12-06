"""Check the public BIP-86 payment adapter for the private SR-1H account relation.

Run from any directory with Python 3.8+, bitcoind and bitcoin-cli on PATH.
Uses an isolated regtest wallet. Only public fixtures leave the temporary datadir.
The research statement digest must become an authenticated public input of a proof.
"""
import contextlib
import copy
import hashlib
import hmac
import json
import os
import platform
import re
import socket
import statistics
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sr1h_bip86_funded_payment_binding.json'
P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
ACCOUNT_INDEX = 0x80000000


def check(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def tagged(tag, data):
    prefix = sha(tag.encode('ascii'))
    return sha(prefix + prefix + data)


def be(value, size=32):
    return value.to_bytes(size, 'big')


def le(value, size):
    return value.to_bytes(size, 'little')


def compact_script(hex_script):
    script = bytes.fromhex(hex_script)
    check(len(script) < 253, 'fixture requires a short script')
    return bytes([len(script)]) + script


def lift(x, parity):
    check(0 <= x < P, 'field coordinate')
    rhs = (x**3 + 7) % P
    y = pow(rhs, (P + 1) // 4, P)
    check(y*y % P == rhs, 'invalid curve point')
    return x, y if y % 2 == parity else P-y


def plus(a, b):
    if a is None or b is None:
        return b if a is None else a
    x, y = a
    u, v = b
    if x == u:
        if (y+v) % P == 0:
            return None
        slope = 3*x*x * pow(2*y, -1, P) % P
    else:
        slope = (v-y) * pow(u-x, -1, P) % P
    xx = (slope*slope-x-u) % P
    return xx, (slope*(x-xx)-y) % P


def mul(k, a=G):
    result = None
    while k:
        if k & 1:
            result = plus(result, a)
        a = plus(a, a)
        k >>= 1
    return result


def compressed(point):
    return bytes([2 + point[1] % 2]) + be(point[0])


def account_node(encoded):
    number = 0
    for ch in encoded:
        number = number*58 + ALPHABET.index(ch)
    data = bytes(len(encoded)-len(encoded.lstrip('1'))) + be(number, (number.bit_length()+7)//8)
    check(len(data) == 82 and sha(sha(data[:-4]))[:4] == data[-4:], 'xpub checksum')
    check(data[:4].hex() == '043587cf' and data[4] == 3, 'regtest account xpub')
    check(data[9:13] == be(ACCOUNT_INDEX, 4) and data[45] in (2, 3), 'account child or prefix')
    return lift(int.from_bytes(data[46:78], 'big'), data[45] % 2), data[13:45]


def child(node, index):
    point, chain = node
    check(0 <= index < 2**31, 'public derivation index')
    digest = hmac.digest(chain, compressed(point) + be(index, 4), 'sha512')
    offset = int.from_bytes(digest[:32], 'big')
    check(offset < N, 'invalid child offset')
    result = plus(point, mul(offset))
    check(result is not None, 'infinite child')
    return result, digest[32:]


def output_for(branch, index):
    internal, _ = child(branch, index)
    x = be(internal[0])
    tweak = int.from_bytes(tagged('TapTweak', x), 'big')
    check(tweak < N, 'invalid TapTweak')
    output = plus(lift(internal[0], 0), mul(tweak))
    check(output is not None, 'infinite output')
    return '5120' + be(output[0]).hex(), (internal[1] % 2, output[1] % 2)


def sighash(tx, prev):
    # BIP-341 SIGHASH_DEFAULT, single input and output, key path, no annex.
    check(tx['txid'] == prev['txid'] and tx['vout'] == prev['vout'], 'outpoint mismatch')
    outpoint = bytes.fromhex(tx['txid'])[::-1] + le(tx['vout'], 4)
    output = le(tx['pay_sat'], 8) + compact_script(tx['pay_script'])
    preimage = (b'\x00' + le(tx['version'], 4) + le(tx['locktime'], 4) + sha(outpoint)
                + sha(le(prev['amount_sat'], 8)) + sha(compact_script(prev['script']))
                + sha(le(tx['sequence'], 4)) + sha(output) + b'\x00' + le(0, 4))
    return tagged('TapSighash', b'\x00' + preimage)


def schnorr_ok(x, msg, sig):
    if len(sig) != 64:
        return False
    r, s = int.from_bytes(sig[:32], 'big'), int.from_bytes(sig[32:], 'big')
    if r >= P or s >= N:
        return False
    e = int.from_bytes(tagged('BIP0340/challenge', sig[:32] + be(x) + msg), 'big') % N
    point = plus(mul(s), mul((-e) % N, lift(x, 0)))
    return point is not None and point[1] % 2 == 0 and point[0] == r


def statement(account, index, prev, tx, genesis, derived_script):
    check(derived_script == prev['script'], 'selected prevout does not match derivation')
    # Fixed-length tuple. Genesis is serialized in Bitcoin internal byte order.
    fields = (genesis + be(ACCOUNT_INDEX, 4) + compressed(account[0]) + account[1]
              + be(0, 4) + be(index, 4) + sighash(tx, prev))
    return tagged('Sitoshi/SR1H/BIP86/public-payment/v1', fields)


@contextlib.contextmanager
def regtest():
    with tempfile.TemporaryDirectory(prefix='sr1h-bip86-') as datadir:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        opts = ['-regtest', '-datadir=' + datadir, '-rpcport=' + str(port)]
        with tempfile.TemporaryFile() as log:
            node = subprocess.Popen(['bitcoind', *opts, '-listen=0', '-connect=0', '-dnsseed=0',
                                     '-discover=0', '-listenonion=0', '-server=1', '-printtoconsole=1'], stdout=log, stderr=log)
            def rpc(method, *args, wallet=False, wait=False):
                cmd = ['bitcoin-cli', *opts, '-rpcconnect=127.0.0.1']
                if wait:
                    cmd.extend(['-rpcwait', '-rpcwaittimeout=30'])
                if wallet:
                    cmd.append('-rpcwallet=bench')
                cmd += [method] + [a if isinstance(a, str) else json.dumps(a) for a in args]
                res = subprocess.run(cmd, text=True, capture_output=True, timeout=60)
                if res.returncode:
                    raise RuntimeError(method + ': ' + res.stderr.strip())
                raw = res.stdout.strip()
                if raw.startswith(('{', '[')):
                    return json.loads(raw, parse_float=Decimal)
                return raw
            try:
                rpc('getblockchaininfo', wait=True)
                rpc('createwallet', 'bench')
                yield rpc
            finally:
                if node.poll() is None:
                    try:
                        rpc('stop')
                        node.wait(timeout=20)
                    except (RuntimeError, subprocess.TimeoutExpired):
                        node.terminate()
                        try:
                            node.wait(timeout=10)
                        except subprocess.TimeoutExpired:
                            node.kill()
                            node.wait()


def sats(value):
    amount = Decimal(value) * 100000000
    check(amount == amount.to_integral_value(), 'nonintegral satoshi')
    return int(amount)


def select_coins(rpc, account):
    branch = child(account, 0)
    coins = []
    found = set()
    for _ in range(128):
        addr = rpc('getnewaddress', '', 'bech32m', wallet=True)
        info = rpc('getaddressinfo', addr, wallet=True)
        path = info['hdkeypath'].replace("'", 'h').split('/')
        check(path[:-1] == ['m', '86h', '1h', '0h', '0'], 'unexpected wallet path')
        index = int(path[-1])
        script, parity = output_for(branch, index)
        check(info['scriptPubKey'] == script, 'Core address mismatch')
        if parity in found:
            continue
        block = rpc('generatetoaddress', 1, addr)[0]
        coinbase = rpc('getblock', block, 2)['tx'][0]
        outputs = [v for v in coinbase['vout'] if v['scriptPubKey']['hex'] == script]
        check(len(outputs) == 1, 'funding output')
        coins.append({'index': index, 'parity': list(parity), 'block': block,
                      'txid': coinbase['txid'], 'vout': outputs[0]['n']})
        found.add(parity)
        if len(found) == 4:
            break
    check(len(coins) == 4, 'incomplete parity coverage')
    mining_addr = rpc('getnewaddress', '', 'bech32', wallet=True)
    rpc('generatetoaddress', 101, mining_addr)
    return coins


def signed_payment(rpc, prev, recipient):
    amount = format(Decimal(prev['amount_sat'] - 10000) / 100000000, '.8f')
    inputs = [{'txid': prev['txid'], 'vout': prev['vout'], 'sequence': 4294967293}]
    raw = rpc('createrawtransaction', inputs, [{recipient: amount}])
    signed = rpc('signrawtransactionwithwallet', raw, wallet=True)
    check(signed['complete'], 'wallet signing')
    tx = rpc('decoderawtransaction', signed['hex'])
    check(len(tx['vin']) == len(tx['vout']) == 1, 'transaction arity')
    vin, vout = tx['vin'][0], tx['vout'][0]
    witness = vin['txinwitness']
    check(vin['scriptSig']['hex'] == '' and len(witness) == 1 and len(witness[0]) == 128, 'key-path default witness')
    accepted = rpc('testmempoolaccept', [signed['hex']])[0]
    check(accepted['allowed'], 'stock mempool policy: ' + str(accepted))
    fields = {'txid': vin['txid'], 'vout': vin['vout'], 'sequence': vin['sequence'],
              'version': tx['version'], 'locktime': tx['locktime'], 'pay_sat': sats(vout['value']),
              'pay_script': vout['scriptPubKey']['hex']}
    msg = sighash(fields, prev)
    sig = bytes.fromhex(witness[0])
    x = int(prev['script'][4:], 16)
    check(schnorr_ok(x, msg, sig), 'independent signature verification')
    return {'raw': signed['hex'], 'fields': fields, 'signature': sig.hex(), 'sighash': msg.hex(), 'core_allowed': True}


def check_bindings(account, coin, genesis):
    prev, payments = coin['prevout'], coin['payments']
    index = coin['index']
    script, _ = output_for(child(account, 0), index)
    x = int(script[4:], 16)
    for pay in payments:
        pay['statement'] = statement(account, index, prev, pay['fields'], genesis, script).hex()
    first, second = payments
    check(first['fields']['pay_script'] != second['fields']['pay_script'], 'duplicate recipient')
    check(first['statement'] != second['statement'], 'payment statement collision')
    for source, target in ((first, second), (second, first)):
        check(not schnorr_ok(x, bytes.fromhex(target['sighash']), bytes.fromhex(source['signature'])), 'cross-payment signature')
    original = first['fields']
    sig = bytes.fromhex(first['signature'])
    controls = []
    for field in ('pay_sat', 'sequence', 'locktime', 'version'):
        altered = dict(original, **{field: original[field] ^ 1})
        check(not schnorr_ok(x, sighash(altered, prev), sig), 'changed ' + field)
        check(statement(account, index, prev, altered, genesis, script).hex() != first['statement'], field + ' statement')
        controls.append(field)
    altered_prev = dict(prev, amount_sat=prev['amount_sat']-1)
    check(not schnorr_ok(x, sighash(original, altered_prev), sig), 'prevout amount')
    controls.append('prevout_amount')
    wrong_account = (account[0], bytes([account[1][0] ^ 1]) + account[1][1:])
    flipped = ((account[0][0], P-account[0][1]), account[1])
    candidates = [('account_chain', wrong_account, 0, index), ('account_parity', flipped, 0, index),
                  ('branch', account, 1, index), ('address_index', account, 0, index+1)]
    for name, node, branch, address_index in candidates:
        derived, _ = output_for(child(node, branch), address_index)
        try:
            statement(node, address_index, prev, original, genesis, derived)
        except ValueError as exc:
            check(str(exc) == 'selected prevout does not match derivation', name)
        else:
            raise ValueError('accepted unrelated ' + name)
        controls.append(name)
    try:
        sighash(dict(original, vout=original['vout']+1), prev)
    except ValueError as exc:
        check(str(exc) == 'outpoint mismatch', 'outpoint error')
    else:
        raise ValueError('accepted mismatched selected outpoint')
    return controls + ['selected_outpoint', 'signature_swap_both_directions']


def timed_panel(account, coins, genesis):
    # One payment per distinct coin. Shared mode pays for branch construction once per panel.
    expected = [coin['payments'][0]['statement'] for coin in coins]
    def panel(share):
        shared = child(account, 0) if share else None
        out = []
        for coin in coins:
            branch = shared if share else child(account, 0)
            script, _ = output_for(branch, coin['index'])
            digest = statement(account, coin['index'], coin['prevout'], coin['payments'][0]['fields'], genesis, script)
            out.append(digest.hex())
        return out
    check(panel(False) == panel(True) == expected, 'panel warmup')
    samples = []
    for trial in range(8):
        row = {'trial': trial, 'first': 'shared' if trial % 2 else 'direct'}
        for share in ((True, False) if trial % 2 else (False, True)):
            start = time.thread_time_ns()
            result = panel(share)
            elapsed = time.thread_time_ns() - start
            check(result == expected, 'timed statement mismatch')
            row['shared_ns' if share else 'direct_ns'] = elapsed
        samples.append(row)
    return {'paired_trials': samples, 'payments_per_panel': len(coins),
            'median_paired_shared_over_direct': statistics.median(r['shared_ns']/r['direct_ns'] for r in samples)}


def main():
    with regtest() as rpc:
        core = rpc('getnetworkinfo')['subversion']
        descriptors = rpc('listdescriptors', wallet=True)['descriptors']
        xpubs = []
        for rec in descriptors:
            if rec.get('active') and not rec.get('internal'):
                match = re.fullmatch(r'tr\((?:\[[^\]]+\])?([1-9A-HJ-NP-Za-km-z]+)/0/\*\)#[a-z0-9]+', rec['desc'])
                if match:
                    xpubs.append(match.group(1))
        check(len(xpubs) == 1, 'expected one active external BIP-86 descriptor')
        account = account_node(xpubs[0])
        genesis_display = rpc('getblockhash', 0)
        genesis = bytes.fromhex(genesis_display)[::-1]
        coins = select_coins(rpc, account)
        recipients = [rpc('getnewaddress', '', 'bech32', wallet=True) for _ in range(2)]
        for coin in coins:
            observed = rpc('gettxout', coin['txid'], coin['vout'])
            check(observed['coinbase'] and observed['confirmations'] >= 101, 'mature regtest UTXO')
            prev = {'txid': coin['txid'], 'vout': coin['vout'], 'script': observed['scriptPubKey']['hex'],
                    'amount_sat': sats(observed['value'])}
            coin['prevout'] = prev
            coin['payments'] = [signed_payment(rpc, prev, address) for address in recipients]
            coin['negative_controls_passed'] = check_bindings(account, coin, genesis)
    cpu = min(os.sched_getaffinity(0))
    os.sched_setaffinity(0, {cpu})
    timing = timed_panel(account, coins, genesis)
    record = {'schema': 1, 'status': 'PASS', 'proposal': 'sit-bip-0501-scalar-public-seed-recovery',
              'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'core': core, 'python': platform.python_version(),
              'platform': platform.platform(), 'pinned_cpu': cpu, 'genesis_display_hex': genesis_display,
              'fixture_account_tpub': xpubs[0], 'account_path': "m/86'/1'/0'", 'coins': coins, 'timing': timing,
              'scope': 'Stock Core checked each conventional spend separately against the same unspent coin. Public-path timing uses Python affine arithmetic and excludes signatures, RPC and proof checking. The candidate statement requires authenticated inclusion in a disclosure-safe PQ proof. A public account xpub links its descendant addresses.'}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    blob = (json.dumps(record, indent=2, sort_keys=True) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as tmp:
        name = tmp.name
        try:
            tmp.write(blob)
            tmp.flush()
            os.fsync(tmp.fileno())
        except BaseException:
            tmp.close()
            os.unlink(name)
            raise
    try:
        os.replace(name, DATASET)
    finally:
        if os.path.exists(name):
            os.unlink(name)
    print(json.dumps({'status': 'PASS', 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': sha(blob).hex(),
                      'funded_parity_pairs': [c['parity'] for c in coins], 'core_accepted_payments': sum(len(c['payments']) for c in coins),
                      'median_paired_shared_over_direct': timing['median_paired_shared_over_direct']}))


if __name__ == '__main__':
    main()
