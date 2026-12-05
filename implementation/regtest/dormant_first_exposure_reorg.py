"""Check DR-1 R2 first-exposure indexing on competing Bitcoin Core regtest branches."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import socket
import subprocess
import tempfile
from contextlib import contextmanager
from decimal import Decimal


SOURCE = 'implementation/regtest/dormant_first_exposure_reorg.py'
DATASET = 'benchmarks/dormant_first_exposure_reorg.json'
VERIFY = f'python3 {SOURCE} --output {DATASET}'
MARKER = 'sponsor_marker'
BASE58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def hash160(data):
    return hashlib.new('ripemd160', hashlib.sha256(data).digest()).digest()


def fixture_wif(scalar):
    # Publicly known regtest fixtures. The 0xef prefix selects test networks.
    payload = b'\xef' + scalar.to_bytes(32, 'big') + b'\x01'
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    number = int.from_bytes(payload + checksum, 'big')
    encoded = ''
    while number:
        number, digit = divmod(number, 58)
        encoded = BASE58[digit] + encoded
    return encoded


@contextmanager
def private_core():
    with tempfile.TemporaryDirectory(prefix='sitoshi-dr1-index-') as directory:
        with socket.socket() as port:
            port.bind(('127.0.0.1', 0))
            rpc_port = port.getsockname()[1]
        common = ['-regtest', f'-datadir={directory}', f'-rpcport={rpc_port}']
        daemon = subprocess.Popen([os.environ.get('BITCOIND', 'bitcoind'), *common,
                                   '-listen=0', '-connect=0', '-discover=0', '-server=1',
                                   '-printtoconsole=0', '-disablewallet=1'])
        cli = [os.environ.get('BITCOIN_CLI', 'bitcoin-cli'), *common]

        def rpc(method, *args):
            params = [x if isinstance(x, str) else json.dumps(x) for x in args]
            result = subprocess.run(cli + [method, *params], text=True, capture_output=True,
                                    timeout=90, check=False)
            check(result.returncode == 0, f'{method}: {result.stderr.strip()}')
            output = result.stdout.strip()
            try:
                return json.loads(output)
            except ValueError:
                return output

        try:
            subprocess.run(cli + ['-rpcwait', '-rpcwaittimeout=45', 'getblockcount'],
                           check=True, capture_output=True, timeout=50)
            yield rpc
        finally:
            if daemon.poll() is None:
                try:
                    subprocess.run(cli + ['stop'], capture_output=True, timeout=5)
                    daemon.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    daemon.kill()
                    daemon.wait()


def address(rpc, descriptor):
    canonical = rpc('getdescriptorinfo', descriptor)['descriptor']
    return rpc('deriveaddresses', canonical)[0]


def fund(rpc, destination):
    block_hash = rpc('generatetoaddress', 1, destination)[0]
    coinbase = rpc('getblock', block_hash, 2)['tx'][0]
    outputs = [out for out in coinbase['vout'] if out['scriptPubKey'].get('address') == destination]
    check(len(outputs) == 1, 'ambiguous coinbase destination')
    out = outputs[0]
    return {'txid': coinbase['txid'], 'vout': out['n'], 'amount': out['value'],
            'scriptPubKey': out['scriptPubKey']['hex']}


def signed_spend(rpc, coin, key, destination, redeem=None, marker=None):
    amount = Decimal(str(coin['amount'])) - Decimal('0.00002000')
    outputs = [{destination: format(amount, '.8f')}]
    if marker is not None:
        outputs.append({'data': marker})
    raw = rpc('createrawtransaction', [{'txid': coin['txid'], 'vout': coin['vout']}], outputs)
    prevout = dict(coin)
    if redeem is not None:
        prevout['redeemScript'] = redeem
    signed = rpc('signrawtransactionwithkey', raw, [key], [prevout])
    check(signed['complete'], 'incomplete fixture signature')
    return signed['hex'], rpc('decoderawtransaction', signed['hex'])['txid']


def read_disclosure(vin):
    # Decode the three compressed-key templates exercised by this fixture.
    prev = bytes.fromhex(vin['prevout']['scriptPubKey']['hex'])
    script = bytes.fromhex(vin['scriptSig']['hex'])
    witness = vin.get('txinwitness', [])
    if len(prev) == 25 and prev.startswith(bytes.fromhex('76a914')) and prev.endswith(b'\x88\xac'):
        check(not witness and len(script) >= 35, 'unexpected P2PKH unlocking data')
        sig_len = script[0]
        check(1 <= sig_len <= 75 and len(script) == sig_len + 35 and script[1 + sig_len] == 33,
              'unexpected P2PKH push framing')
        key = script[-33:]
        check(hash160(key) == prev[3:-2], 'P2PKH prevout mismatch')
        encoding = 'p2pkh'
    else:
        check(len(witness) == 2, 'unexpected witness stack')
        key = bytes.fromhex(witness[1])
        program = b'\x00\x14' + hash160(key)
        if prev == program:
            check(not script, 'unexpected native scriptSig')
            encoding = 'p2wpkh'
        else:
            check(script == b'\x16' + program and prev == b'\xa9\x14' + hash160(program) + b'\x87',
                  'nested witness prevout mismatch')
            encoding = 'p2sh-p2wpkh'
    check(len(key) == 33 and key[0] in (2, 3), 'unexpected fixture public key')
    return encoding, hash160(key).hex()


class ExposureIndex:
    def __init__(self, anchor, height):
        self.anchor = anchor
        self.height = height
        self.blocks = []
        self.first = {}

    def sync(self, rpc, marker_txid, fixtures):
        tip = rpc('getblockcount')
        check(tip >= self.height and rpc('getblockhash', self.height) == self.anchor,
              'reorg crosses fixture anchor')
        stats = {'connected_blocks': 0, 'disconnected_blocks': 0, 'serialized_block_bytes_read': 0}
        while self.blocks:
            height = self.height + len(self.blocks)
            block_hash, inserted = self.blocks[-1]
            if height <= tip and rpc('getblockhash', height) == block_hash:
                break
            self.blocks.pop()
            for item in inserted:
                del self.first[item]
            stats['disconnected_blocks'] += 1
        for height in range(self.height + len(self.blocks) + 1, tip + 1):
            block_hash = rpc('getblockhash', height)
            block = rpc('getblock', block_hash, 3)
            prior = self.blocks[-1][0] if self.blocks else self.anchor
            check(block['previousblockhash'] == prior, 'active branch changed during read')
            inserted = []
            for tx in block['tx'][1:]:
                check(len(tx['vin']) == 1, 'unexpected fixture input count')
                encoding, key_hash = read_disclosure(tx['vin'][0])
                check((encoding, key_hash) == fixtures[tx['txid']], 'decoded exposure differs from fixture')
                items = [key_hash]
                if tx['txid'] == marker_txid:
                    items.append(MARKER)
                for item in items:
                    if item not in self.first:
                        self.first[item] = height
                        inserted.append(item)
            self.blocks.append((block_hash, inserted))
            stats['connected_blocks'] += 1
            stats['serialized_block_bytes_read'] += block['size']
        return stats


def scan_fixture(rpc, anchor_height, marker_txid, fixtures):
    # Independent oracle uses mined txids and known funding keys. It does not
    # call the input decoder or consume incremental index state.
    first = {}
    reads = 0
    total_bytes = 0
    for height in range(anchor_height + 1, rpc('getblockcount') + 1):
        block = rpc('getblock', rpc('getblockhash', height), 1)
        reads += 1
        total_bytes += block['size']
        for txid in block['tx'][1:]:
            first.setdefault(fixtures[txid][1], height)
            if txid == marker_txid:
                first.setdefault(MARKER, height)
    return first, {'blocks_read': reads, 'serialized_block_bytes_read': total_bytes}


def benchmark(rpc):
    owner, sponsor = fixture_wif(1), fixture_wif(2)
    pubs = []
    for key in (owner, sponsor):
        descriptor = rpc('getdescriptorinfo', f'wpkh({key})')['descriptor'].split('#')[0]
        check(descriptor.startswith('wpkh(') and descriptor.endswith(')'), 'unexpected descriptor')
        pubs.append(bytes.fromhex(descriptor[5:-1]))
    owner_hash, sponsor_hash = [hash160(pub).hex() for pub in pubs]
    check(owner_hash != sponsor_hash, 'funding keys must be distinct')
    pub = pubs[0].hex()
    destinations = {'p2pkh': address(rpc, f'pkh({pub})'),
                    'p2wpkh': address(rpc, f'wpkh({pub})'),
                    'p2sh-p2wpkh': address(rpc, f'sh(wpkh({pub}))'),
                    MARKER: address(rpc, f'wpkh({pubs[1].hex()})')}
    coins = {name: fund(rpc, addr) for name, addr in destinations.items()}
    payout = destinations[MARKER]
    rpc('generatetoaddress', 100, payout)
    height = rpc('getblockcount')
    anchor = rpc('getbestblockhash')
    index = ExposureIndex(anchor, height)
    raw, txids, fixtures = {}, {}, {}
    digest = hashlib.sha256(b'Sitoshi DR-1 R2 exposure-index fixture').hexdigest()
    for name, coin in coins.items():
        sponsored = name == MARKER
        raw[name], txids[name] = signed_spend(
            rpc, coin, sponsor if sponsored else owner, payout,
            redeem='0014' + owner_hash if name == 'p2sh-p2wpkh' else None,
            marker=digest if sponsored else None)
        fixtures[txids[name]] = ('p2wpkh', sponsor_hash) if sponsored else (name, owner_hash)
    check(len(fixtures) == len(coins), 'duplicate fixture txid')
    rows = []

    def mine(*names):
        block_hash = rpc('generateblock', payout, [raw[name] for name in names])['hash']
        actual = rpc('getblock', block_hash, 1)['tx'][1:]
        check(actual == [txids[name] for name in names], 'block order or membership mismatch')
        return block_hash

    def observe(label, marker_offset, exposure_offset, eligible):
        stats = index.sync(rpc, txids[MARKER], fixtures)
        oracle, scan_stats = scan_fixture(rpc, height, txids[MARKER], fixtures)
        check(index.first == oracle, f'{label}: index and independent scan disagree')
        marker_height = index.first[MARKER]
        first = index.first.get(owner_hash)
        actual_offset = None if first is None else first - height
        decision = first is None or first > marker_height
        check((marker_height - height, actual_offset, decision) ==
              (marker_offset, exposure_offset, eligible), f'{label}: unexpected chain decision')
        rows.append({'checkpoint': label, 'tip': rpc('getbestblockhash'), 'marker_height': marker_height,
                     'owner_first_exposure_height': first, 'passes_exposure_predicate': decision,
                     'incremental': stats, 'full_suffix_scan': scan_stats})

    a1 = mine(MARKER, 'p2pkh')
    observe('A: disclosure follows marker in same block', 1, 1, False)
    a2 = mine('p2sh-p2wpkh')
    observe('A: second encoding discloses same key', 1, 1, False)
    rpc('invalidateblock', a2)
    observe('A: disconnect repeat disclosure', 1, 1, False)
    rpc('invalidateblock', a1)
    b1 = mine(MARKER)
    observe('B: same marker reconfirms with no owner disclosure', 1, None, True)
    mine('p2wpkh')
    observe('B: native witness first discloses owner key after marker', 1, 2, True)
    rpc('invalidateblock', b1)
    mine('p2sh-p2wpkh')
    mine(MARKER)
    observe('C: index catches up after nested disclosure and later marker', 2, 1, False)
    check(rows[-1]['incremental']['disconnected_blocks'] == 2, 'missed two-block replacement')
    return {'schema': 'sitoshi/dormant-first-exposure-reorg/1', 'result': 'PASS',
            'core_version': rpc('getnetworkinfo')['version'], 'anchor_hash': anchor, 'anchor_height': height,
            'fixture_txids': txids, 'protected_key_hash': owner_hash, 'sponsor_key_hash': sponsor_hash,
            'checkpoints': rows, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'verify_cmd': VERIFY,
            'scope': 'The anchor prefix contains only coinbases paying hashed keys. The index covers confirmed compressed-key spends in the three fixture templates. A sponsor-funded OP_RETURN marker supplies commitment inclusion height. The decision tests only FirstExposure > marker height, treating absence as infinity. Full CR-R4 validation, opening age, off-chain disclosures and mainnet indexing cost require separate evidence. Byte counts sum Core-reported serialized block sizes for block bodies read by each index strategy over the fixture suffix. RPC framing, header lookups and test-harness checks are excluded.'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with private_core() as rpc:
        report = benchmark(rpc)
    document = json.dumps(report, indent=2, sort_keys=True) + '\n'
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent,
                                         delete=False) as staged:
            staged.write(document)
        os.replace(staged.name, args.output)
    print(document, end='')


if __name__ == '__main__':
    main()
