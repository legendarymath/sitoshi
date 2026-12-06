"""Measure confirmed-coin discovery for a known, finite epoch namespace on private regtest."""
import base64
import hashlib
import hmac
import json
import os
import platform
import shutil
import socket
import statistics
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen


WIDTHS = (64, 256, 1024)
PAID = (0, 1, 5, 31, 63, 255, 1023)
REPEATS = 5
COIN = 100_000_000
AMOUNT_SAT = 1_000_000
SEED = hashlib.sha512(b'Sitoshi public regtest fixture / bounded epochs / v1').digest()
LINEAGE = hashlib.sha256(b'Sitoshi public regtest fixture / known lineage / v1').digest()
B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
BECH = 'qpzry9x8gf2tvdw0s3jn54khce6mua7l'
ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'r87_bounded_epoch_utxo_recovery.json'


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def private_descriptor(seed, lineage):
    wallet_seed = hmac.digest(seed, b'bounded-epoch-regtest-v1' + lineage, 'sha512')
    master = hmac.digest(b'Bitcoin seed', wallet_seed, 'sha512')
    secret, chain_code = master[:32], master[32:]
    order = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
    check(0 < int.from_bytes(secret, 'big') < order, 'invalid fixture master scalar')
    payload = bytes.fromhex('04358394') + bytes(9) + chain_code + bytes(1) + secret
    check(len(payload) == 78, 'extended key length')
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    value = int.from_bytes(payload + checksum, 'big')
    digits = []
    while value:
        value, digit = divmod(value, 58)
        digits.append(B58[digit])
    return 'tr(' + ''.join(reversed(digits)) + '/0/*)'


def core_v1_program(address):
    # Input comes from Core deriveaddresses. The independent funding check below
    # requires Core's mined scriptPubKey to match the recovered 32-byte program.
    hrp, data = address.rsplit('1', 1)
    check(hrp == 'bcrt' and data[0] == BECH[1] and len(data) == 59, 'regtest v1 address')
    acc = 0
    for char in data[1:-6]:
        acc = (acc << 5) | BECH.index(char)
    check(acc & 15 == 0, 'nonzero witness-program padding')
    return (acc >> 4).to_bytes(32, 'big')


def scripts_for(public_addresses):
    tag = hashlib.sha256(b'TapLeaf').digest()
    tr, mr = [], []
    for address in public_addresses:
        xonly = core_v1_program(address)
        leaf = b'\x20' + xonly + b'\xac'
        tapleaf = hashlib.sha256(tag + tag + b'\xc0' + bytes([len(leaf)]) + leaf).hexdigest()
        tr.append('5120' + xonly.hex())
        mr.append('5220' + tapleaf)
    return {'p2tr': tr, 'p2mr': mr}


class Node:
    def __init__(self, directory):
        self.directory = directory
        self.cookie = directory / 'regtest' / '.cookie'
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            self.port = sock.getsockname()[1]
        binary = shutil.which('bitcoind')
        check(binary is not None, 'bitcoind missing')
        self.process = subprocess.Popen([
            binary, '-regtest', '-server=1', '-listen=0', '-connect=0', '-discover=0',
            '-listenonion=0', '-acceptnonstdtxn=1', '-fallbackfee=0.0002',
            '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={self.port}',
            f'-datadir={directory}', '-printtoconsole=0',
        ], stdout=subprocess.DEVNULL)
        self.auth = None

    def call(self, method, params=(), wallet=None):
        if self.auth is None:
            self.auth = 'Basic ' + base64.b64encode(self.cookie.read_bytes().strip()).decode()
        path = '' if wallet is None else '/wallet/' + wallet
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': params}).encode()
        req = Request(f'http://127.0.0.1:{self.port}' + path, body,
                      {'Authorization': self.auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(req, timeout=45) as response:
                answer = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            with exc:
                detail = exc.read().decode(errors='replace')
            raise RuntimeError(f'{method} failed: {detail[:500]}') from exc
        if answer.get('error'):
            raise RuntimeError(f'{method} failed: {answer["error"]}')
        return answer['result']

    def ready(self):
        deadline = time.monotonic() + 25
        while time.monotonic() < deadline:
            check(self.process.poll() is None, 'private bitcoind exited during startup')
            try:
                info = self.call('getblockchaininfo')
            except (OSError, RuntimeError):
                self.auth = None
                time.sleep(0.1)
                continue
            check(info['chain'] == 'regtest', 'wrong chain')
            return
        raise TimeoutError('private regtest RPC startup')

    def close(self):
        if self.process.poll() is None:
            try:
                self.call('stop')
            except (OSError, RuntimeError):
                self.process.terminate()
            try:
                self.process.wait(timeout=10)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()


def timed(fn, *args):
    start = time.perf_counter_ns()
    result = fn(*args)
    return result, time.perf_counter_ns() - start


def point(row):
    return (row['txid'], row['vout'], row['scriptPubKey'], int(row['amount'] * COIN))


def scan(node, objects, expected, tip):
    reply, elapsed = timed(node.call, 'scantxoutset', ['start', objects])
    check(reply['success'] and reply['bestblock'] == tip, 'scan incomplete or tip changed')
    actual = [point(row) for row in reply['unspents']]
    check(len(actual) == len(expected) and set(actual) == expected, 'unexpected recovered outpoints')
    return elapsed, reply['txouts']


def gap_restore(history, width):
    found = []
    unpaid = 0
    for epoch in range(width):
        if epoch in history:
            found.append(epoch)
            unpaid = 0
        else:
            unpaid += 1
            if unpaid == 3:
                return found, epoch
    return found, width - 1


def run(node):
    rpc = node.call
    rpc('createwallet', {'wallet_name': 'miner', 'descriptors': True})
    mining = rpc('getnewaddress', wallet='miner')
    rpc('generatetoaddress', [101, mining])
    desc = private_descriptor(SEED, LINEAGE)
    public = rpc('getdescriptorinfo', [desc])['descriptor']
    addresses = rpc('deriveaddresses', [public, [0, max(WIDTHS) - 1]])
    scripts = scripts_for(addresses)
    check(len(set(scripts['p2tr'] + scripts['p2mr'])) == 2 * max(WIDTHS), 'duplicate candidate script')
    targets = {}
    for i in PAID:
        targets[addresses[i]] = '0.01000000'
        addr = rpc('decodescript', [scripts['p2mr'][i]])['address']
        targets[addr] = '0.01000000'
    check(len(targets) == 2 * len(PAID), 'duplicate funding address')
    fund_txid = rpc('sendmany', ['', targets], wallet='miner')
    tip = rpc('generatetoaddress', [1, mining])[0]
    block = rpc('getblock', [tip, 2])
    funding = next(tx for tx in block['tx'] if tx['txid'] == fund_txid)
    by_script = {v['scriptPubKey']['hex']: (fund_txid, v['n'], v['scriptPubKey']['hex'],
                 int(v['value'] * COIN)) for v in funding['vout']}
    truth = {}
    for kind, candidates in scripts.items():
        truth[kind] = {i: by_script[s] for i, s in enumerate(candidates) if s in by_script}
        check(set(truth[kind]) == set(PAID), 'mined funding history differs from fixture')
        check(all(p[3] == AMOUNT_SAT for p in truth[kind].values()), 'funding amount mismatch')

    # Reconstruction uses only the public fixture seed, known lineage and width.
    # Funding labels and mined outpoints are used exclusively by the test oracle.
    restored = private_descriptor(SEED, LINEAGE)
    public = rpc('getdescriptorinfo', [restored])['descriptor']
    rows = []
    final_objects = {}
    for width in WIDTHS:
        def prepare_tr():
            return [{'desc': public, 'range': [0, width - 1]}]

        def prepare_mr():
            addrs = rpc('deriveaddresses', [public, [0, width - 1]])
            return ['raw(' + s + ')' for s in scripts_for(addrs)['p2mr']]

        objects, prep = {}, {}
        for kind, prepare in [('p2tr', prepare_tr), ('p2mr', prepare_mr)]:
            objects[kind], prep[kind] = timed(prepare)
        expected = {k: {p for i, p in truth[k].items() if i < width} for k in objects}
        samples = {k: [] for k in objects}
        scanned = set()
        for repeat in range(REPEATS):
            order = ('p2tr', 'p2mr') if repeat % 2 == 0 else ('p2mr', 'p2tr')
            for kind in order:
                elapsed, count = scan(node, objects[kind], expected[kind], tip)
                samples[kind].append(elapsed)
                scanned.add(count)
        check(len(scanned) == 1, 'UTXO count changed within panel')
        for kind in objects:
            ideal_gap, last = gap_restore(set(truth[kind]), width)
            funded = sorted(i for i in truth[kind] if i < width)
            check(ideal_gap == [0, 1] and last == 4 and funded[-1] == width - 1, 'gap or boundary control')
            rows.append({'width': width, 'output_type': kind, 'utxos_examined_by_core': scanned.pop() if len(scanned) > 1 else next(iter(scanned)),
                         'descriptor_count': len(objects[kind]), 'preparation_ns': prep[kind],
                         'scan_rpc_wall_ns': samples[kind], 'median_scan_rpc_wall_ns': statistics.median(samples[kind]),
                         'funded_epochs_in_range': funded, 'recovered_sats': sum(p[3] for p in expected[kind]),
                         'historical_gap_found': ideal_gap, 'historical_gap_stopped_at': last})
        final_objects = objects

    rpc('createwallet', {'wallet_name': 'restored', 'blank': True, 'descriptors': True})
    checksum = rpc('getdescriptorinfo', [restored])['checksum']
    imported = rpc('importdescriptors', [[{'desc': restored + '#' + checksum, 'timestamp': 'now',
                                           'range': [0, max(WIDTHS) - 1], 'active': False}]], wallet='restored')
    check(imported[0]['success'], 'restored private descriptor import')
    recovered = rpc('scantxoutset', ['start', final_objects['p2tr']])
    check(recovered['success'] and recovered['bestblock'] == tip, 'spend input scan')
    inputs = [{'txid': u['txid'], 'vout': u['vout']} for u in recovered['unspents']]
    check({point(u) for u in recovered['unspents']} == set(truth['p2tr'].values()), 'spend inputs mismatch')
    total_sats = sum(point(u)[3] for u in recovered['unspents'])
    fee_sats = 10000
    destination = rpc('getnewaddress', wallet='miner')
    raw = rpc('createrawtransaction', [inputs, {destination: f'{Decimal(total_sats - fee_sats) / COIN:.8f}'}])
    signed = rpc('signrawtransactionwithwallet', [raw], wallet='restored')
    check(signed['complete'], 'seed-restored wallet did not sign every control input')
    spend_id = rpc('sendrawtransaction', [signed['hex']])
    next_tip = rpc('generatetoaddress', [1, mining])[0]
    check(spend_id in rpc('getblock', [next_tip, 1])['tx'], 'restored spend missing from block')
    scan(node, final_objects['p2tr'], set(), next_tip)
    scan(node, final_objects['p2mr'], set(truth['p2mr'].values()), next_tip)
    return {'status': 'PASS', 'core': rpc('getnetworkinfo')['subversion'], 'platform': platform.platform(),
            'fixture': 'one known lineage, one candidate script per epoch per family, confirmed coins only',
            'fixture_seed_hex': SEED.hex(), 'known_lineage_hex': LINEAGE.hex(), 'funding_txid': fund_txid,
            'funding_block': tip, 'control_spend_txid': spend_id, 'control_inputs_spent': len(inputs),
            'control_fee_sats': fee_sats, 'reference_outpoints': {k: list(v.values()) for k, v in truth.items()},
            'rows': rows, 'post_spend_unspent': {'p2tr': 0, 'p2mr': len(truth['p2mr'])},
            'scope': 'Sparse fixture tests recovery coverage independently of the R8.7 issuance policy. The historical gap comparator uses complete mined funding history. BIP-360 output discovery is tested on stock Core; spending is tested only for P2TR. The fixed range needs an enforced issuance ceiling and independent discovery of every lineage. RPC wall times describe this small private chainstate.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-epoch-scan-') as temp:
        node = Node(Path(temp))
        try:
            node.ready()
            result = run(node)
        finally:
            node.close()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False, encoding='utf-8') as out:
        path = out.name
        json.dump(result, out, indent=2, allow_nan=False)
        out.write('\n')
    try:
        os.replace(path, DATASET)
    finally:
        Path(path).unlink(missing_ok=True)
    print(json.dumps({'status': result['status'], 'dataset': str(DATASET.relative_to(ROOT)),
                      'control_inputs_spent': result['control_inputs_spent'], 'rows': result['rows']}))


if __name__ == '__main__':
    main()
