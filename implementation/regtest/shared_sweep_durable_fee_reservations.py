"""Measure crash recovery and concurrent fee reservations for whole-cohort RBF.

Each enrolled cohort spends a fixed, disjoint set of confirmed deposits to one
reviewed script. Versions within a cohort conflict, so at most its highest
reserved fee can confirm. Distinct cohorts can confirm together. The shared
budget is a wallet fixture policy. This tests the reservation boundary in front
of Core signing. ML-DSA verification and device storage are separate layers.
"""
import argparse
import hashlib
import json
import multiprocessing as mp
import os
from pathlib import Path
import shutil
import socket
import sqlite3
import subprocess
import tempfile
from contextlib import closing
from decimal import Decimal


SAT = Decimal(100_000_000)
CAP = 10_280
BASE = 2_000
HIGH = CAP - BASE
CRASH_AFTER_SIGN = 73


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for root in map(Path, ('/workspace/sitoshi', '/workspace', '/opt', '/usr/local')):
        for pattern in ('bin/' + name, 'bitcoin*/bin/' + name, 'bitcoin*/src/' + name):
            for path in sorted(root.glob(pattern)):
                if path.is_file() and os.access(path, os.X_OK):
                    return str(path)
    raise FileNotFoundError(name)


def rpc(cli, method, *args):
    params = [a if isinstance(a, str) else json.dumps(a) for a in args]
    result = subprocess.run([*cli, method, *params], capture_output=True, text=True, timeout=90)
    if result.returncode:
        raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
    value = result.stdout.strip()
    if method in {'getnewaddress', 'createrawtransaction', 'sendmany', 'sendrawtransaction'}:
        return value
    try:
        return json.loads(value, parse_float=Decimal)
    except json.JSONDecodeError:
        return value


def sats(value):
    amount = Decimal(value) * SAT
    check(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


def btc(amount):
    return format(Decimal(amount) / SAT, 'f')


def enroll(db, funding, addresses, destination_script):
    by_address = {o['scriptPubKey'].get('address'): o for o in funding['vout']}
    groups = {}
    with closing(sqlite3.connect(db)) as conn, conn:
        conn.executescript('''
            CREATE TABLE policy(cap INTEGER NOT NULL, destination TEXT NOT NULL);
            CREATE TABLE cohort(name TEXT PRIMARY KEY, peak INTEGER NOT NULL CHECK(peak >= 0));
            CREATE TABLE deposit(txid TEXT, vout INTEGER, name TEXT NOT NULL, amount INTEGER NOT NULL,
                                 PRIMARY KEY(txid, vout));
        ''')
        conn.execute('INSERT INTO policy VALUES (?, ?)', (CAP, destination_script))
        for name, group in addresses.items():
            conn.execute('INSERT INTO cohort VALUES (?, 0)', (name,))
            groups[name] = []
            for address in group:
                out = by_address[address]
                amount = sats(out['value'])
                check(amount == 1_000_000, 'unexpected confirmed deposit amount')
                point = (funding['txid'], out['n'])
                conn.execute('INSERT INTO deposit VALUES (?, ?, ?, ?)', (*point, name, amount))
                groups[name].append({'txid': point[0], 'vout': point[1], 'sequence': 0xfffffffd})
    return groups


def reserve(db, tx):
    points = [(i['txid'], i['vout']) for i in tx['vin']]
    check(len(points) == len(set(points)) and points, 'duplicate or missing inputs')
    with closing(sqlite3.connect(db, timeout=30)) as conn, conn:
        conn.execute('PRAGMA synchronous=FULL')
        conn.execute('BEGIN IMMEDIATE')
        cap, destination = conn.execute('SELECT cap, destination FROM policy').fetchone()
        check(len(tx['vout']) == 1 and tx['vout'][0]['scriptPubKey']['hex'] == destination,
              'unreviewed destination')
        deposits = {(t, v): (n, a) for t, v, n, a in conn.execute('SELECT * FROM deposit')}
        check(all(p in deposits for p in points), 'unenrolled deposit')
        name = deposits[points[0]][0]
        check(set(points) == {p for p, (n, _) in deposits.items() if n == name},
              'request must spend one complete enrolled cohort')
        fee = sum(deposits[p][1] for p in points) - sats(tx['vout'][0]['value'])
        check(fee >= 0, 'negative fee')
        peaks = dict(conn.execute('SELECT name, peak FROM cohort'))
        peaks[name] = max(peaks[name], fee)
        if sum(peaks.values()) > cap:
            return {'allowed': False, 'cohort': name, 'fee_sat': fee, 'reason': 'shared fee cap'}
        conn.execute('UPDATE cohort SET peak=? WHERE name=?', (peaks[name], name))
        return {'allowed': True, 'cohort': name, 'fee_sat': fee}


def request(db, cli, raw, barrier=None, crash=False):
    decoded = rpc(cli, 'decoderawtransaction', raw)
    if barrier is not None:
        barrier.wait(timeout=40)
    decision = reserve(db, decoded)
    if decision['allowed']:
        signed = rpc(cli, 'signrawtransactionwithwallet', raw, [], 'DEFAULT')
        check(signed['complete'], 'Core could not sign the complete sweep')
        if crash:
            os._exit(CRASH_AFTER_SIGN)
        decision['signed'] = signed['hex']
    return decision


def competitor(db, cli, raw, barrier, queue):
    queue.put(request(db, cli, raw, barrier))


def race(ctx, db, cli, replacements):
    barrier = ctx.Barrier(len(replacements))
    queue = ctx.Queue()
    workers = [ctx.Process(target=competitor, args=(db, cli, raw, barrier, queue))
               for raw in replacements.values()]
    try:
        for worker in workers:
            worker.start()
        # Drain signed transaction bytes before joining the queue writers.
        results = [queue.get(timeout=100) for _ in workers]
        for worker in workers:
            worker.join(timeout=10)
            check(worker.exitcode == 0, 'replacement worker failed')
        return results
    finally:
        for worker in workers:
            if worker.pid is not None and worker.is_alive():
                worker.terminate()
                worker.join()
        queue.close()
        queue.join_thread()


def peaks(db):
    with closing(sqlite3.connect(db)) as conn:
        return dict(conn.execute('SELECT name, peak FROM cohort ORDER BY name'))


def exercise(base_cli, db):
    check(rpc(base_cli, 'getblockchaininfo')['chain'] == 'regtest', 'regtest required')
    rpc(base_cli, 'createwallet', 'sweeps')
    cli = [*base_cli, '-rpcwallet=sweeps']
    miner = rpc(cli, 'getnewaddress', '', 'bech32m')
    rpc(cli, 'generatetoaddress', 101, miner)
    addresses = {name: [rpc(cli, 'getnewaddress', '', 'bech32m') for _ in range(8)] for name in ('A', 'B')}
    funding_id = rpc(cli, 'sendmany', '', {a: '0.01000000' for group in addresses.values() for a in group})
    rpc(cli, 'generatetoaddress', 1, miner)
    funded = rpc(cli, 'gettransaction', funding_id)
    check(funded['confirmations'] == 1, 'funding did not confirm')
    funding = rpc(cli, 'decoderawtransaction', funded['hex'])
    check(funding['txid'] == funding_id, 'funding identity mismatch')
    recipient = rpc(cli, 'getnewaddress', '', 'bech32m')
    groups = enroll(db, funding, addresses, rpc(cli, 'getaddressinfo', recipient)['scriptPubKey'])

    def unsigned(name, fee):
        total = 1_000_000 * len(groups[name])
        return rpc(cli, 'createrawtransaction', groups[name], {recipient: btc(total - fee)})

    ctx = mp.get_context('spawn')
    originals = {name: unsigned(name, BASE) for name in groups}
    interrupted = ctx.Process(target=request, args=(db, cli, originals['A'], None, True))
    interrupted.start()
    interrupted.join(timeout=95)
    if interrupted.is_alive():
        interrupted.terminate()
        interrupted.join()
        raise RuntimeError('signing worker timed out before crash point')
    check(interrupted.exitcode == CRASH_AFTER_SIGN, 'crash point after signing was not reached')
    recovered = peaks(db)
    check(recovered == {'A': BASE, 'B': 0}, 'lost the committed reservation on restart')
    over = request(db, cli, unsigned('B', HIGH + 1))
    check(over.get('reason') == 'shared fee cap' and 'signed' not in over, 'restart lost the one-satoshi boundary')
    original_ids = {}
    for name, raw in originals.items():
        original_ids[name] = rpc(cli, 'sendrawtransaction', request(db, cli, raw)['signed'])
    check(set(rpc(cli, 'getrawmempool')) == set(original_ids.values()), 'original mempool mismatch')

    results = race(ctx, db, cli, {name: unsigned(name, HIGH) for name in groups})
    winners = [r for r in results if r['allowed']]
    losers = [r for r in results if not r['allowed']]
    check(len(winners) == len(losers) == 1, 'two concurrent requests did not yield one authorization')
    win, lose = winners[0], losers[0]
    check({win['cohort'], lose['cohort']} == set(groups) and lose.get('reason') == 'shared fee cap'
          and 'signed' not in lose, 'wrong concurrent refusal')
    # An older, smaller request may be retried after restart. Its signature does
    # not revoke a higher-fee version that a caller might still broadcast.
    check(request(db, cli, originals[win['cohort']])['allowed'], 'lower-fee retry refused')
    state = peaks(db)
    check(state == {win['cohort']: HIGH, lose['cohort']: BASE}, 'retry released reserved exposure')
    extra = request(db, cli, unsigned(lose['cohort'], BASE + 1))
    check(extra.get('reason') == 'shared fee cap' and 'signed' not in extra, 'retry freed an extra satoshi')
    replacement_id = rpc(cli, 'sendrawtransaction', win['signed'])
    expected = {replacement_id, original_ids[lose['cohort']]}
    check(set(rpc(cli, 'getrawmempool')) == expected, 'unexpected transactions after replacement')
    fees = {t: sats(rpc(cli, 'getmempoolentry', t)['fees']['base']) for t in expected}
    check(fees[replacement_id] == HIGH and fees[original_ids[lose['cohort']]] == BASE, 'Core fee mismatch')
    block_id = rpc(cli, 'generatetoaddress', 1, miner)[0]
    block = rpc(cli, 'getblock', block_id)
    check(len(block['tx']) == 3 and set(block['tx'][1:]) == expected, 'unexpected mined transactions')
    stats = rpc(cli, 'getblockstats', block['height'], ['blockhash', 'totalfee'])
    check(stats['blockhash'] == block_id, 'block statistics refer to a different block')
    mined_fee = stats['totalfee']
    check(mined_fee == sum(fees.values()) == sum(state.values()) == CAP, 'block and ledger disagree')
    return {'schema': 'sitoshi/0103-durable-fee-reservations/1', 'chain': 'regtest',
            'core': rpc(cli, 'getnetworkinfo')['subversion'], 'funding_txid': funding_id,
            'inputs_per_cohort': {n: len(g) for n, g in groups.items()}, 'shared_fixture_cap_sat': CAP,
            'crash_exit_after_core_signed': interrupted.exitcode, 'recovered_peaks_sat': recovered,
            'refused_after_restart_fee_sat': over['fee_sat'], 'concurrent_decisions': [
                {k: v for k, v in row.items() if k != 'signed'} for row in sorted(results, key=lambda r: r['cohort'])],
            'peaks_after_lower_fee_retry_sat': state, 'refused_after_retry_fee_sat': extra['fee_sat'],
            'block': block_id, 'mined_fee_by_txid_sat': fees, 'core_block_totalfee_sat': mined_fee,
            'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            'scope': 'Host SQLite process-crash recovery, disjoint pre-enrolled input sets and Core Taproot DEFAULT signing. ML-DSA transcript validation, partial cohort overlap, storage rollback and device power failure are outside this fixture.'}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix='sitoshi-sweep-ledger-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        options = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        cli = [binary('bitcoin-cli'), *options]
        node = subprocess.Popen([binary('bitcoind'), *options, '-server=1', '-listen=0', '-connect=0',
                                 '-fallbackfee=0.0002', '-printtoconsole=0'])
        try:
            rpc([*cli, '-rpcwait', '-rpcwaittimeout=45'], 'getblockchaininfo')
            report = exercise(cli, str(Path(directory) / 'fees.sqlite'))
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
    data = json.dumps(report, sort_keys=True, indent=2) + '\n'
    if args.output:
        with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=args.output.parent, delete=False) as tmp:
            tmp.write(data)
        os.replace(tmp.name, args.output)
    print(data, end='')


if __name__ == '__main__':
    main()
