"""Measure fixed-outpoint fee reservations across confirmation and disconnect on Core regtest."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import sqlite3
import subprocess
import tempfile
from decimal import Decimal


CAP = 10_280
COIN = 100_000_000


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for root in (Path('/workspace/sitoshi'), Path('/opt')):
        for candidate in sorted(root.glob(f'**/bin/{name}')):
            if candidate.is_file() and os.access(candidate, os.X_OK):
                return str(candidate)
    raise FileNotFoundError(name)


def amount_sat(value):
    exact = Decimal(str(value)) * COIN
    check(exact == exact.to_integral_value(), 'fractional satoshi')
    return int(exact)


def btc(sats):
    return f'{Decimal(sats) / COIN:.8f}'


class Node:
    def __init__(self, directory):
        with socket.socket() as port:
            port.bind(('127.0.0.1', 0))
            rpcport = port.getsockname()[1]
        args = ['-regtest', f'-datadir={directory}', f'-rpcport={rpcport}']
        self.cli = [binary('bitcoin-cli'), *args]
        # The fresh chain has no fee history for the wallet funding transaction.
        self.proc = subprocess.Popen([binary('bitcoind'), *args, '-fallbackfee=0.00002000', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

    def call(self, method, *params, wallet=False, wait=False):
        args = self.cli.copy()
        if wait:
            args.extend(['-rpcwait', '-rpcwaittimeout=45'])
        if wallet:
            args.append('-rpcwallet=sweep')
        args.append(method)
        args.extend(p if isinstance(p, str) else json.dumps(p) for p in params)
        result = subprocess.run(args, text=True, capture_output=True, timeout=90)
        if result.returncode:
            raise RuntimeError(f'{method}: {result.stderr.strip()}')
        value = result.stdout.strip()
        if value.startswith(('{', '[')) or method == 'getblockcount':
            return json.loads(value, parse_float=Decimal)
        return value

    def close(self):
        if self.proc.poll() is None:
            try:
                self.call('stop')
                self.proc.wait(timeout=30)
            finally:
                if self.proc.poll() is None:
                    self.proc.kill()
                    self.proc.wait()


class Journal:
    def __init__(self, path):
        self.db = sqlite3.connect(path, isolation_level=None)
        self.db.execute('PRAGMA synchronous=FULL')
        self.db.execute('CREATE TABLE IF NOT EXISTS peaks (outpoint TEXT PRIMARY KEY, fee INTEGER NOT NULL)')
        self.db.execute('CREATE TABLE IF NOT EXISTS issued (txid TEXT PRIMARY KEY, outpoint TEXT NOT NULL, fee INTEGER NOT NULL)')

    def reserve(self, outpoint, fee):
        self.db.execute('BEGIN IMMEDIATE')
        try:
            peaks = dict(self.db.execute('SELECT outpoint,fee FROM peaks'))
            peaks[outpoint] = max(peaks.get(outpoint, 0), fee)
            if sum(peaks.values()) > CAP:
                self.db.rollback()
                return False
            self.db.execute('INSERT OR REPLACE INTO peaks VALUES (?,?)', (outpoint, peaks[outpoint]))
            self.db.commit()
            return True
        except BaseException:
            self.db.rollback()
            raise

    def record(self, txid, outpoint, fee):
        self.db.execute('INSERT INTO issued VALUES (?,?,?)', (txid, outpoint, fee))

    def view(self, node, funding_height):
        # The isolated miner is idle while this bounded active-chain scan runs.
        tip = node.call('getbestblockhash')
        mined = set()
        for height in range(funding_height + 1, node.call('getblockcount') + 1):
            block = node.call('getblock', node.call('getblockhash', height), 1)
            mined.update(block['tx'][1:])
        check(tip == node.call('getbestblockhash'), 'chain moved during scan')
        settled = {}
        for txid, outpoint, fee in self.db.execute('SELECT txid,outpoint,fee FROM issued'):
            if txid in mined:
                check(outpoint not in settled, 'two confirmed spends of an outpoint')
                settled[outpoint] = fee
        peaks = dict(self.db.execute('SELECT outpoint,fee FROM peaks'))
        check(all(fee <= peaks[k] for k, fee in settled.items()), 'issued fee above reservation')
        paid = sum(settled.values())
        live = sum(v for k, v in peaks.items() if k not in settled)
        rollback = sum(peaks[k] - fee for k, fee in settled.items())
        headroom = CAP - sum(peaks.values())
        check(paid + live + rollback + headroom == CAP and headroom >= 0, 'fee accounting')
        return dict(confirmed_sat=paid, unconfirmed_reserve_sat=live, disconnect_reserve_sat=rollback, available_sat=headroom)


def approve(node, journal, deposit, recipient, fee):
    txid, index, value = deposit
    check(0 < fee < value, 'fee range')
    outpoint = f'{txid}:{index}'
    raw = node.call('createrawtransaction', [{'txid': txid, 'vout': index, 'sequence': 4294967293}], [{recipient: btc(value - fee)}])
    if not journal.reserve(outpoint, fee):
        return None
    signed = node.call('signrawtransactionwithwallet', raw, wallet=True)
    check(signed['complete'], 'incomplete Taproot spend')
    tx = node.call('decoderawtransaction', signed['hex'])
    check(len(tx['vin']) == len(tx['vout']) == 1, 'transaction shape')
    vin, vout = tx['vin'][0], tx['vout'][0]
    check((vin['txid'], vin['vout']) == (txid, index), 'signed prevout')
    check(vout['scriptPubKey']['address'] == recipient and value - amount_sat(vout['value']) == fee, 'signed payment')
    check(len(vin['txinwitness']) == 1 and len(bytes.fromhex(vin['txinwitness'][0])) == 64, 'Taproot DEFAULT signature')
    journal.record(tx['txid'], outpoint, fee)
    return tx['txid'], signed['hex']


def mined_fee(node, block_hash, expected_txid):
    block = node.call('getblock', block_hash, 1)
    check(block['tx'][1:] == [expected_txid], 'mined transaction identity')
    stats = node.call('getblockstats', block['height'], ['blockhash', 'totalfee'])
    check(stats['blockhash'] == block_hash, 'stats belong to another block')
    return stats['totalfee']


def run(node, path):
    check(node.call('getblockchaininfo', wait=True)['chain'] == 'regtest', 'wrong network')
    version = node.call('getnetworkinfo')['subversion']
    node.call('createwallet', 'sweep')
    def address():
        return node.call('getnewaddress', '', 'bech32m', wallet=True)
    miner, first, second, recipient = (address() for _ in range(4))
    node.call('generatetoaddress', 101, miner)
    funding = node.call('sendmany', '', {first: '0.01000000', second: '0.01000000'}, wallet=True)
    funding_block = node.call('generatetoaddress', 1, miner)[0]
    info = node.call('getblock', funding_block, 1)
    check(funding in info['tx'], 'funding missing')
    raw = node.call('gettransaction', funding, wallet=True)['hex']
    funded = node.call('decoderawtransaction', raw)
    deposits = {o['scriptPubKey'].get('address'): (funding, o['n'], amount_sat(o['value'])) for o in funded['vout']}
    a, b = deposits[first], deposits[second]
    check(a[1] != b[1] and a[2] == b[2] == 1_000_000, 'funding outputs')
    height = info['height']
    states = {}
    journal = Journal(path)
    def observe(label, paid, live, margin, available):
        value = journal.view(node, height)
        expected = dict(confirmed_sat=paid, unconfirmed_reserve_sat=live, disconnect_reserve_sat=margin, available_sat=available)
        check(value == expected, f'{label}: {value} != {expected}')
        states[label] = value
    try:
        low = approve(node, journal, a, recipient, 2_000)
        high = approve(node, journal, a, recipient, 8_280)
        check(low and high and low[0] != high[0], 'same-outpoint approval identities')
        for candidate in (low, high):
            verdict = node.call('testmempoolaccept', [candidate[1]])[0]
            check(verdict['allowed'] and verdict['txid'] == candidate[0], 'candidate admission on funded chain')
        observe('before_confirmation', 0, 8_280, 0, 2_000)
        check(node.call('sendrawtransaction', low[1]) == low[0], 'first broadcast')
        first_block, extension = node.call('generatetoaddress', 2, miner)
        first_fee = mined_fee(node, first_block, low[0])
        check(first_fee == 2_000 and node.call('getblockheader', first_block)['confirmations'] == 2, 'first settlement')
        observe('at_two_confirmations', 2_000, 0, 6_280, 2_000)
        check(approve(node, journal, b, recipient, 2_001) is None, 'one sat above remaining budget')
        other = approve(node, journal, b, recipient, 2_000)
        check(other is not None, 'exact remaining budget')
        observe('second_deposit_approved', 2_000, 2_000, 6_280, 0)
        node.call('invalidateblock', first_block)
        check(node.call('getbestblockhash') == funding_block, 'disconnect depth')
        journal.db.close()
        journal = Journal(path)
        observe('reopened_after_disconnect', 0, 10_280, 0, 0)
        check(approve(node, journal, b, recipient, 2_001) is None, 'reservation after restart')
        node.call('reconsiderblock', first_block)
        check(node.call('getbestblockhash') == extension, 'original chain restoration')
        observe('after_reconfirmation', 2_000, 2_000, 6_280, 0)
        check(node.call('sendrawtransaction', other[1]) == other[0], 'second broadcast')
        second_block = node.call('generatetoaddress', 1, miner)[0]
        second_fee = mined_fee(node, second_block, other[0])
        check(second_fee == 2_000, 'second settlement')
        observe('both_confirmed', 4_000, 0, 6_280, 0)
        check(journal.db.execute('SELECT count(*) FROM issued').fetchone()[0] == 3, 'unexpected issuance count')
    finally:
        journal.db.close()
    return {'schema': 'sitoshi/sweep-confirmation-fee-accounting/1', 'chain': 'regtest', 'core': version, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'cap_sat': CAP, 'disconnected_blocks': [first_block, extension], 'funding_block': funding_block, 'final_block': second_block, 'signed_txids': {'a_low': low[0], 'a_high': high[0], 'b': other[0]}, 'core_mined_fees_sat': [first_fee, second_fee], 'states': states, 'scope': 'Host SQLite journal, one fixed outpoint per deposit and a lifetime budget. Core checks Taproot signatures. The more expensive signed alternative is held offline. Partial overlap, ML-DSA enforcement, device storage rollback and budget renewal require separate evidence.'}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-confirm-fee-') as directory:
        node = Node(directory)
        try:
            report = run(node, Path(directory) / 'journal.sqlite')
        finally:
            node.close()
    result = json.dumps(report, sort_keys=True, indent=2) + '\n'
    if args.output:
        with tempfile.NamedTemporaryFile('w', encoding='utf-8', dir=args.output.parent, delete=False) as out:
            out.write(result)
            temporary = Path(out.name)
        try:
            os.replace(temporary, args.output)
        finally:
            temporary.unlink(missing_ok=True)
    print(result, end='')


if __name__ == '__main__':
    main()
