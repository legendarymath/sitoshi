"""Test an offline wallet fee budget shared by overlapping Taproot sweep choices.

The owner enrolls six confirmed outpoints, one recipient and one aggregate fee
ceiling. All candidate spends draw exclusively on those original outpoints.
Two signed transactions in this fixture can coexist precisely when their input
sets are disjoint. Enumerate the maximum compatible fee before key access.
This is a bounded host policy experiment. The native signing and mining checks
use ordinary Taproot. Turn 380 separately exercises detached ML-DSA recovery.
"""

import itertools
import json
import os
from pathlib import Path
import shutil
import socket
import sqlite3
import subprocess
import tempfile
import threading
from concurrent.futures import ThreadPoolExecutor
from decimal import Decimal


CAP = 10280
SATS = 100000000
SLOTS = 6
SEQUENCE = 0xfffffffd


def require(condition, message):
    if not condition:
        raise ValueError(message)


def satoshis(value):
    scaled = Decimal(str(value)) * SATS
    require(scaled == scaled.to_integral_value(), 'fractional satoshi')
    return int(scaled)


def executable(name):
    explicit = os.environ.get(name.upper().replace('-', '_'))
    candidates = [explicit, shutil.which(name), '/usr/local/bin/' + name]
    for root in (Path('/workspace/sitoshi'), Path('/opt')):
        for pattern in ('bitcoin*/bin/', 'tools/bitcoin*/bin/', 'bin/'):
            candidates.extend(root.glob(pattern + name))
    for path in candidates:
        if path and os.path.isfile(path) and os.access(path, os.X_OK):
            return str(path)
    raise FileNotFoundError(name)


class Core:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.args = ['-regtest', '-datadir=' + str(datadir), '-rpcport=' + str(port)]
        self.cli = executable('bitcoin-cli')
        self.process = subprocess.Popen([executable('bitcoind'), *self.args,
            '-listen=0', '-dnsseed=0', '-discover=0', '-persistmempool=0',
            '-rpcbind=127.0.0.1', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def call(self, method, *args, wallet=False, wait=False):
        options = (['-rpcwallet=surveyor'] if wallet else []) + (['-rpcwait', '-rpcwaittimeout=60'] if wait else [])
        params = [a if isinstance(a, str) else json.dumps(a, separators=(',', ':')) for a in args]
        proc = subprocess.run([self.cli, *self.args, *options, method, *params],
                              capture_output=True, text=True, timeout=90)
        if proc.returncode:
            raise RuntimeError(method + ': ' + proc.stderr.strip())
        value = proc.stdout.strip()
        if value.startswith(('{', '[')):
            return json.loads(value, parse_float=Decimal)
        return value

    def close(self):
        if self.process.poll() is None:
            try:
                self.call('stop')
            finally:
                try:
                    self.process.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    self.process.kill()
                    self.process.wait()


def maximum_fee(rows):
    # best[used] holds the largest fee attainable with exactly those inputs.
    best = {0: 0}
    for mask, fee in rows:
        require(0 < mask < 1 << SLOTS and fee >= 0, 'invalid reservation')
        for used, paid in list(best.items()):
            if used & mask == 0:
                combined = used | mask
                best[combined] = max(best.get(combined, 0), paid + fee)
    return max(best.values())


def oracle(menu):
    # Independent exhaustive oracle over lists of individual outpoints.
    peak = 0
    for count in range(1, len(menu) + 1):
        for selected in itertools.combinations(menu, count):
            slots = [slot for inputs, _ in selected for slot in inputs]
            if len(slots) == len(set(slots)):
                peak = max(peak, sum(fee for _, fee in selected))
    return peak


def connect(path):
    db = sqlite3.connect(path, timeout=20, isolation_level=None)
    db.execute('PRAGMA synchronous=FULL')
    return db


def initialize(path, enrollment):
    db = connect(path)
    try:
        db.execute('BEGIN IMMEDIATE')
        db.execute('CREATE TABLE policy (manifest TEXT NOT NULL)')
        db.execute('INSERT INTO policy VALUES (?)', (enrollment,))
        db.execute('CREATE TABLE releases (txid TEXT PRIMARY KEY, mask INTEGER NOT NULL, fee INTEGER NOT NULL)')
        db.commit()
    finally:
        db.close()


class OverBudget(Exception):
    pass


def reserve(path, enrollment, txid, mask, fee):
    db = connect(path)
    try:
        db.execute('BEGIN IMMEDIATE')
        require(db.execute('SELECT manifest FROM policy').fetchall() == [(enrollment,)], 'enrollment changed')
        rows = db.execute('SELECT mask, fee FROM releases').fetchall()
        if maximum_fee([*rows, (mask, fee)]) > CAP:
            raise OverBudget('compatible transactions exceed approved fee')
        prior = db.execute('SELECT mask, fee FROM releases WHERE txid=?', (txid,)).fetchone()
        if prior is None:
            db.execute('INSERT INTO releases VALUES (?, ?, ?)', (txid, mask, fee))
        else:
            require(prior == (mask, fee), 'reservation identity')
        db.commit()
    finally:
        # Closing rolls back a failed transaction. A failure after commit but
        # before signing leaves a conservative reservation across restart.
        db.close()


class Wallet:
    def __init__(self, core, coins, recipient):
        self.core = core
        self.coins = coins
        self.recipient = recipient
        self.script = core.call('getaddressinfo', recipient, wallet=True)['scriptPubKey']
        self.index = {(c['txid'], c['vout']): n for n, c in enumerate(coins)}
        entries = [[c['txid'], c['vout'], satoshis(c['amount']), c['scriptPubKey']] for c in coins]
        self.enrollment = json.dumps(['regtest', CAP, self.script, entries], separators=(',', ':'))
        self.calls = []
        self.lock = threading.Lock()

    def build(self, slots, fee):
        inputs = [{'txid': self.coins[n]['txid'], 'vout': self.coins[n]['vout'], 'sequence': SEQUENCE} for n in slots]
        amount = sum(satoshis(self.coins[n]['amount']) for n in slots) - fee
        return self.core.call('createrawtransaction', inputs, [{self.recipient: format(Decimal(amount) / SATS, '.8f')}])

    def sign(self, path, raw):
        tx = self.core.call('decoderawtransaction', raw)
        require(tx['version'] == 2 and tx['locktime'] == 0, 'transaction header')
        require(len(tx['vout']) == 1 and tx['vout'][0]['scriptPubKey']['hex'] == self.script, 'recipient')
        slots = []
        for vin in tx['vin']:
            require(vin.get('scriptSig', {}).get('hex') == '' and not vin.get('txinwitness'), 'expected unsigned input')
            require(vin['sequence'] == SEQUENCE, 'input sequence')
            slots.append(self.index[(vin['txid'], vin['vout'])])
        require(slots and len(slots) == len(set(slots)), 'empty or duplicate input set')
        fee = sum(satoshis(self.coins[n]['amount']) for n in slots) - satoshis(tx['vout'][0]['value'])
        reserve(path, self.enrollment, tx['txid'], sum(1 << n for n in slots), fee)
        with self.lock:
            self.calls.append(tx['txid'])
        signed = self.core.call('signrawtransactionwithwallet', raw, [], 'DEFAULT', wallet=True)
        require(signed['complete'], 'wallet could not sign all inputs')
        decoded = self.core.call('decoderawtransaction', signed['hex'])
        require(decoded['txid'] == tx['txid'], 'signed transaction differs from review')
        require(all(len(v['txinwitness']) == 1 and len(bytes.fromhex(v['txinwitness'][0])) == 64 for v in decoded['vin']), 'expected Taproot DEFAULT key spends')
        return signed['hex']


def run(core, root):
    info = core.call('getblockchaininfo', wait=True)
    require(info['chain'] == 'regtest', 'regtest required')
    core.call('createwallet', 'surveyor')
    mining = core.call('getnewaddress', '', 'bech32m', wallet=True)
    recipient = core.call('getnewaddress', '', 'bech32m', wallet=True)
    core.call('generatetoaddress', 110, mining)
    coins = sorted(core.call('listunspent', 101, 9999999, [mining], wallet=True), key=lambda c: (c['txid'], c['vout']))[:SLOTS]
    require(len(coins) == SLOTS and all(c['spendable'] for c in coins), 'mature enrolled coins')
    wallet = Wallet(core, coins, recipient)
    cases = {'A': ((0, 1), 6000), 'B': ((1, 2), 7400), 'C': ((2, 3), 4280),
             'D': ((3, 4), 2881), 'E': ((4, 5), 2000), 'A1': ((0, 1), 6001)}
    raw = {name: wallet.build(*case) for name, case in cases.items()}
    txids = {name: core.call('decoderawtransaction', value)['txid'] for name, value in raw.items()}
    oracle_cases = 0
    for count in range(len(cases) + 1):
        for subset in itertools.combinations(cases.values(), count):
            rows = [(sum(1 << n for n in slots), fee) for slots, fee in subset]
            require(maximum_fee(rows) == oracle(subset), 'independent fee oracle mismatch')
            oracle_cases += 1

    main_db = root / 'review.sqlite'
    initialize(main_db, wallet.enrollment)
    signed = {n: wallet.sign(main_db, raw[n]) for n in ('A', 'B', 'C')}
    refusals = []
    for n in ('D', 'A1'):
        require(oracle([cases[k] for k in ('A', 'B', 'C', n)]) == CAP + 1, 'boundary fixture')
        before = len(wallet.calls)
        try:
            wallet.sign(main_db, raw[n])
        except OverBudget:
            require(len(wallet.calls) == before, 'over-budget request reached signing')
            refusals.append(n)
        else:
            raise ValueError('over-budget request accepted')

    race_db = root / 'race.sqlite'
    initialize(race_db, wallet.enrollment)
    for n in ('A', 'B'):
        wallet.sign(race_db, raw[n])
    for n in ('C', 'E'):
        require(oracle([cases[k] for k in ('A', 'B', n)]) <= CAP, 'individual race candidate must fit')
    require(oracle([cases[k] for k in ('A', 'B', 'C', 'E')]) > CAP, 'joint race must exceed cap')
    barrier = threading.Barrier(2, timeout=20)
    def attempt(n):
        barrier.wait()
        try:
            wallet.sign(race_db, raw[n])
            return n
        except OverBudget:
            return None
    before = len(wallet.calls)
    with ThreadPoolExecutor(max_workers=2) as pool:
        winners = [n for n in pool.map(attempt, ('C', 'E')) if n is not None]
    require(len(winners) == 1 and wallet.calls[before:] == [txids[winners[0]]], 'race must release exactly one request')
    db = connect(race_db)
    try:
        recovered = db.execute('SELECT txid, mask, fee FROM releases').fetchall()
    finally:
        db.close()
    permitted = ['A', 'B', *winners]
    require({r[0] for r in recovered} == {txids[n] for n in permitted}, 'reopened ledger differs from releases')
    recovered_peak = maximum_fee([(mask, fee) for _, mask, fee in recovered])
    require(recovered_peak == oracle([cases[n] for n in permitted]) <= CAP, 'recovered fee exposure')

    block = core.call('generateblock', mining, [signed['A'], signed['C']])['hash']
    mined_block = core.call('getblock', block, 1)
    mined = mined_block['tx'][1:]
    stats = core.call('getblockstats', mined_block['height'], ['blockhash', 'totalfee'])
    require(stats['blockhash'] == block, 'fee statistics refer to a different block')
    require(len(mined) == 2 and set(mined) == {txids['A'], txids['C']}, 'unexpected mined set')
    require(stats['totalfee'] == CAP, 'mined fee differs from approval ceiling')
    return {'schema': 'sitoshi/overlapping-fee-budget/1', 'core_version': core.call('getnetworkinfo')['version'],
            'enrolled_outpoints': len(coins), 'oracle_histories': oracle_cases, 'approved_budget_sat': CAP,
            'mined_transactions': len(mined), 'mined_total_fee_sat': stats['totalfee'], 'one_sat_over_refusals': refusals,
            'race_winner': winners[0], 'race_signing_calls': len(wallet.calls) - before, 'reopened_race_peak_sat': recovered_peak,
            'scope': 'One owner-approved budget, one recipient, six independent confirmed outpoints, no new funding or descendants. Core regtest enforces Taproot. This trial measures the host fee reservation before signing. Physical storage rollback and on-chain ML-DSA enforcement are outside its scope.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-overlap-') as folder:
        root = Path(folder)
        datadir = root / 'core'
        datadir.mkdir()
        core = Core(datadir)
        try:
            result = run(core, root)
        finally:
            core.close()
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
