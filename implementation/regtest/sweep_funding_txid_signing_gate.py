"""Test the funding-txid lookup at two Bitcoin Core wallet signing boundaries."""
import base64
import hashlib
import json
import os
import shutil
import socket
import sqlite3
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_funding_txid_signing_gate.json'
SAT = Decimal(100_000_000)
FIXTURE_FEE = 3_855
WALLETS = ('left', 'right')


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sats(value):
    scaled = Decimal(str(value)) * SAT
    check(scaled == scaled.to_integral_value(), 'fractional satoshi')
    return int(scaled)


def amount(value):
    return format(Decimal(value) / SAT, '.8f')


def binary(name):
    override = os.environ.get(name.upper().replace('-', '_'))
    if override:
        return override
    found = shutil.which(name)
    if found:
        return found
    for parent in (ROOT, ROOT.parent, Path('/opt'), Path('/usr/local')):
        for pattern in ('bin/' + name, 'bitcoin*/bin/' + name):
            for path in sorted(parent.glob(pattern)):
                if path.is_file() and os.access(path, os.X_OK):
                    return str(path)
    raise FileNotFoundError(name)


class Core:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.args = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        self.cli = binary('bitcoin-cli')
        self.node = subprocess.Popen([binary('bitcoind'), *self.args, '-server=1', '-listen=0',
                                      '-discover=0', '-fallbackfee=0.0002', '-printtoconsole=0'],
                                     stdout=subprocess.DEVNULL)

    def rpc(self, method, *args, wallet=None, wait=False):
        command = [self.cli, *self.args]
        if wait:
            command.extend(['-rpcwait', '-rpcwaittimeout=60'])
        if wallet:
            command.append('-rpcwallet=' + wallet)
        command.append(method)
        command.extend(arg if isinstance(arg, str) else json.dumps(arg) for arg in args)
        result = subprocess.run(command, capture_output=True, text=True, timeout=90)
        if result.returncode:
            raise RuntimeError(f'{method}: {result.stderr.strip()}')
        output = result.stdout.strip()
        try:
            return json.loads(output, parse_float=Decimal)
        except ValueError:
            return output

    def close(self):
        if self.node.poll() is None:
            try:
                self.rpc('stop')
            finally:
                try:
                    self.node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    self.node.kill()
                    self.node.wait()


def create_index(path):
    with sqlite3.connect(path) as db:
        db.execute('CREATE TABLE roots (txid BLOB NOT NULL CHECK(length(txid)=32), vout INTEGER NOT NULL CHECK(vout BETWEEN 0 AND 4294967295), PRIMARY KEY(txid,vout)) WITHOUT ROWID')


def enroll_confirmed(core, path, outpoints):
    receipts = []
    with sqlite3.connect(path) as db:
        for txid, vout in outpoints:
            coin = core.rpc('gettxout', txid, vout, False)
            check(coin and coin['confirmations'] > 0, 'enrollment requires a confirmed live output')
            check(coin['scriptPubKey']['type'] == 'witness_v1_taproot', 'unexpected input type')
            db.execute('INSERT INTO roots VALUES (?,?)', (bytes.fromhex(txid), vout))
            receipts.append({'txid': txid, 'vout': vout, 'value_sat': sats(coin['value']),
                             'script': coin['scriptPubKey']['hex'], 'block_tip': coin['bestblock']})
    return receipts


class FundingRefusal(Exception):
    pass


def sign(core, index, packet, wallet, receipts, calls):
    decoded = core.rpc('decodepsbt', packet)
    tx = decoded['tx']
    txid = bytes.fromhex(tx['txid'])
    # Take the same SQLite write reservation required by an enrollment writer.
    # Keep it until the signing RPC returns. Each invocation reopens the store.
    with sqlite3.connect(index, timeout=10) as db:
        db.execute('BEGIN IMMEDIATE')
        if db.execute('SELECT 1 FROM roots WHERE txid=? LIMIT 1', (txid,)).fetchone():
            raise FundingRefusal(tx['txid'])
        check(len(tx['vin']) == len(decoded['inputs']) == len(receipts), 'input count')
        for vin, metadata, receipt in zip(tx['vin'], decoded['inputs'], receipts, strict=True):
            key = (vin['txid'], vin['vout'])
            check(key == (receipt['txid'], receipt['vout']), 'unreviewed prevout')
            check(db.execute('SELECT 1 FROM roots WHERE txid=? AND vout=?',
                             (bytes.fromhex(key[0]), key[1])).fetchone(), 'input enrollment missing')
            prevout = metadata['witness_utxo']
            check(vin['scriptSig']['hex'] == '' and prevout['scriptPubKey']['type'] == 'witness_v1_taproot',
                  'native Taproot inputs required')
            check(prevout['scriptPubKey']['hex'] == receipt['script'] and
                  sats(prevout['amount']) == receipt['value_sat'], 'prevout receipt mismatch')
        fee = sum(r['value_sat'] for r in receipts) - sum(sats(out['value']) for out in tx['vout'])
        check(fee == FIXTURE_FEE, 'fee differs from fixture approval')
        calls[wallet] += 1
        result = core.rpc('walletprocesspsbt', packet, True, 'DEFAULT', True, False, wallet=wallet)
    return result['psbt']


def run(core, scratch):
    rpc = core.rpc
    version = rpc('getnetworkinfo', wait=True)['version']
    check(rpc('getblockchaininfo')['chain'] == 'regtest', 'regtest required')
    for wallet in ('miner', *WALLETS):
        rpc('createwallet', wallet)
    mine_to = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 101, mine_to)
    addresses = [rpc('getnewaddress', '', 'bech32m', wallet=w) for w in WALLETS]
    funding = rpc('sendmany', '', {address: '1.00000000' for address in addresses}, wallet='miner')
    funding_block = rpc('generatetoaddress', 1, mine_to)[0]
    parent = rpc('getrawtransaction', funding, True, funding_block)
    outpoints = []
    for address in addresses:
        matches = [out['n'] for out in parent['vout'] if out['scriptPubKey'].get('address') == address]
        check(len(matches) == 1, 'funding output identification')
        outpoints.append((funding, matches[0]))

    spend_index = scratch / 'spending-wallet.sqlite'
    create_index(spend_index)
    receipts = enroll_confirmed(core, spend_index, outpoints)
    value = sum(r['value_sat'] for r in receipts)
    destinations = [rpc('getnewaddress', '', 'bech32m', wallet='miner') for _ in range(2)]
    outputs = [{destinations[0]: amount(value // 2)}, {destinations[1]: amount(value - value // 2 - FIXTURE_FEE)}]
    packet = rpc('createpsbt', [{'txid': t, 'vout': n} for t, n in outpoints], outputs)
    unsigned = rpc('utxoupdatepsbt', packet)
    check(not rpc('finalizepsbt', unsigned)['complete'], 'unsigned control unexpectedly complete')
    calls = dict.fromkeys(WALLETS, 0)
    partial = sign(core, spend_index, unsigned, 'left', receipts, calls)
    check(partial != unsigned and not rpc('finalizepsbt', partial)['complete'], 'first signer control')
    signed = sign(core, spend_index, partial, 'right', receipts, calls)
    final = rpc('finalizepsbt', signed)
    check(final['complete'], 'both signatures required')
    raw = final['hex']
    wire = rpc('decoderawtransaction', raw)
    txid = wire['txid']
    for psbt in (unsigned, partial, signed):
        check(rpc('decodepsbt', psbt)['tx']['txid'] == txid, 'transaction identity changed')
    check(wire['hash'] != txid and all(len(vin['txinwitness']) == 1 for vin in wire['vin']), 'Taproot witnesses')
    check(rpc('testmempoolaccept', [raw])[0]['allowed'], 'admission failed')
    check(rpc('sendrawtransaction', raw) == txid, 'broadcast transaction identity')
    block = rpc('generatetoaddress', 1, mine_to)[0]
    mined = rpc('getrawtransaction', txid, True, block)
    check(mined['hash'] == wire['hash'] and mined['confirmations'] > 0, 'confirmation mismatch')
    confirmed_inputs = [parent['vout'][n] for _, n in outpoints]
    confirmed_fee = sum(sats(o['value']) for o in confirmed_inputs) - sum(sats(o['value']) for o in mined['vout'])
    check(confirmed_fee == FIXTURE_FEE, 'confirmed fee mismatch')
    check(calls == {'left': 1, 'right': 1}, 'unexpected positive signing count')

    # A second device starts with a legitimate, confirmed enrollment at output 1.
    # Reuse archived PSBTs only to test its pre-sign lookup. Never rebroadcast.
    receiver_index = scratch / 'receiving-wallet.sqlite'
    create_index(receiver_index)
    check(mined['vout'][1]['scriptPubKey']['address'] == destinations[1], 'output order changed')
    received = enroll_confirmed(core, receiver_index, [(txid, 1)])[0]
    with sqlite3.connect(receiver_index) as db:
        rows = db.execute('SELECT hex(txid),vout FROM roots').fetchall()
        check(rows == [(txid.upper(), 1)], 'restored index must contain only output 1')
    stopped = dict.fromkeys(WALLETS, 0)
    refusals = []
    for label, psbt, wallet in [('unsigned_left', unsigned, 'left'), ('unsigned_right', unsigned, 'right'),
                               ('partial_right', partial, 'right')]:
        try:
            sign(core, receiver_index, psbt, wallet, receipts, stopped)
        except FundingRefusal as exc:
            check(exc.args == (txid,), 'wrong refusal identity')
            refusals.append({'case': label, 'txid': txid, 'reason': 'funds enrolled output'})
        else:
            raise AssertionError('funding lookup allowed signature release')
    check(stopped == {'left': 0, 'right': 0}, 'refusal reached walletprocesspsbt')
    return {'schema': 'sitoshi/sweep-funding-txid-signing-gate/1', 'core_version': version,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'funding_block': funding_block, 'input_receipts': receipts, 'confirmed_block': block,
            'candidate_txid': txid, 'confirmed_wtxid': mined['hash'], 'confirmed_fee_sat': confirmed_fee,
            'weight_wu': mined['weight'], 'vsize': mined['vsize'], 'receiver_enrollment': received,
            'psbt_bytes': {k: len(base64.b64decode(v, validate=True)) for k, v in
                           [('unsigned', unsigned), ('one_signature', partial), ('two_signatures', signed)]},
            'positive_wallet_signing_calls': calls, 'refused_wallet_signing_calls': stopped, 'refusals': refusals,
            'scope': 'Two Core Taproot wallets. The positive run checks confirmed input receipts and an exact fixture fee. A separate restored index checks the historical funding packet before input review. R5 enrollment policy, concurrent writer scheduling, S17 ML-DSA signing and device persistence require separate verification.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-funding-gate-') as directory:
        scratch = Path(directory)
        core = Core(scratch)
        try:
            result = run(core, scratch)
        finally:
            core.close()
    payload = (json.dumps(result, indent=2, sort_keys=True) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        out.write(payload)
        staged = Path(out.name)
    os.replace(staged, DATASET)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(payload).hexdigest(),
                      'confirmed_fee_sat': result['confirmed_fee_sat'], 'weight_wu': result['weight_wu'],
                      'psbt_bytes': result['psbt_bytes'], 'signing_calls': result['positive_wallet_signing_calls'],
                      'refused_signing_calls': result['refused_wallet_signing_calls'], 'refusals': result['refusals']}))


if __name__ == '__main__':
    main()
