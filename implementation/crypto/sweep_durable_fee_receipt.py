"""Exercise durable offline approvals for one fixed-set SIT-BIP-0103 sweep.

The review entry point models a trusted user decision. The release entry point
is host-callable. The detached ML-DSA message is local to this experiment.
Bitcoin Core supplies real deposits and independently checks the final spend.
"""
import hashlib
import json
import multiprocessing as mp
import os
import socket
import sqlite3
import subprocess
import tempfile
from contextlib import closing, contextmanager
from decimal import Decimal
from pathlib import Path

import oqs

CAP = 10280
ALG = 'ML-DSA-44'
EXIT = 73
SAT = Decimal(100000000)


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def encode(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':')).encode('ascii')


def at_boundary(selected, actual):
    if selected == actual:
        os._exit(EXIT)


@contextmanager
def regtest(directory):
    with socket.socket() as port_picker:
        port_picker.bind(('127.0.0.1', 0))
        port = port_picker.getsockname()[1]
    flags = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
    node = subprocess.Popen(['bitcoind', *flags, '-server=1', '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-printtoconsole=0', '-fallbackfee=0.0002'], stdout=subprocess.DEVNULL)
    def rpc(*args):
        return subprocess.check_output(['bitcoin-cli', *flags, '-rpcwait', '-rpcwaittimeout=20', *args], text=True, timeout=60).strip()
    try:
        rpc('getblockcount')
        yield rpc
    finally:
        if node.poll() is None:
            try:
                rpc('stop')
            finally:
                try:
                    node.wait(timeout=20)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


def fixtures(rpc, public_key):
    rpc('createwallet', 'surveyor')
    def address():
        return rpc('getnewaddress', '', 'bech32m')
    miner = address()
    rpc('generatetoaddress', '101', miner)
    addresses = [address() for _ in range(8)]
    txid = rpc('sendmany', '', json.dumps(dict.fromkeys(addresses, 0.01)))
    rpc('generatetoaddress', '1', miner)
    raw = json.loads(rpc('gettransaction', txid))['hex']
    parent = json.loads(rpc('decoderawtransaction', raw), parse_float=Decimal)
    check(parent['txid'] == txid, 'funding transaction identity')
    deposits = {}
    for output in parent['vout']:
        script = output['scriptPubKey']
        if script.get('address') in addresses:
            outpoint = bytes.fromhex(txid)[::-1] + output['n'].to_bytes(4, 'little')
            deposits[outpoint.hex()] = [int(output['value'] * SAT), script['hex']]
    check(len(deposits) == 8 and len({v[1] for v in deposits.values()}) == 8, 'distinct funded Taproot deposits')
    recipient = json.loads(rpc('getaddressinfo', address()))['scriptPubKey']
    policy = dict(genesis=rpc('getblockhash', '0'), cap=CAP, recipient=recipient, deposits=deposits, pk=public_key.hex())
    return policy, miner


def enroll(path, policy):
    # Only provisioning creates a database. Opening a missing ledger fails.
    with path.open('xb'):
        pass
    with closing(sqlite3.connect(path)) as db:
        db.execute('PRAGMA synchronous=FULL')
        db.execute('CREATE TABLE policy (id INTEGER PRIMARY KEY CHECK(id=1), body BLOB NOT NULL, peak INTEGER NOT NULL)')
        db.execute('CREATE TABLE review (digest BLOB PRIMARY KEY, sig BLOB)')
        db.execute('INSERT INTO policy VALUES (1, ?, 0)', (encode(policy),))
        db.commit()


def connect(path):
    db = sqlite3.connect(path.as_uri() + '?mode=rw', uri=True, isolation_level=None, timeout=15)
    db.execute('PRAGMA synchronous=FULL')
    return db


def candidate(db, request):
    order, recipient, payout = request
    body, = db.execute('SELECT body FROM policy WHERE id=1').fetchone()
    p = json.loads(body)
    deposits = p['deposits']
    if len(order) != len(deposits) or set(order) != set(deposits):
        raise ValueError('deposit set')
    if recipient != p['recipient']:
        raise ValueError('recipient')
    if type(payout) is not int or payout <= 0:
        raise ValueError('payout')
    fee = sum(v[0] for v in deposits.values()) - payout
    if not 0 <= fee <= p['cap']:
        raise ValueError('fee cap')
    # This enrolled profile has eight native inputs, empty scriptSigs,
    # sequence 0xfffffffd, one P2TR output, version 2 and locktime zero.
    inputs = b''.join(bytes.fromhex(op) + bytes.fromhex('00fdffffff') for op in order)
    script = bytes.fromhex(recipient)
    check(len(order) == 8 and len(script) == 34 and script[:2] == bytes.fromhex('5120'), 'enrolled wire profile')
    raw = bytes.fromhex('02000000') + bytes([len(order)]) + inputs + b'\x01' + payout.to_bytes(8, 'little') + bytes([len(script)]) + script + bytes(4)
    # The policy hash binds genesis, signer, trusted prevout values and
    # scripts, and the enrolled ceiling. The raw bytes bind the input order.
    digest = sha(b'Sitoshi/0103/durable-host-receipt/v1\x00' + sha(body) + raw)
    return raw, digest, fee, bytes.fromhex(p['pk'])


def owner_review(path, request, stop=None):
    with closing(connect(path)) as db:
        db.execute('BEGIN IMMEDIATE')
        _, digest, fee, _ = candidate(db, request)
        db.execute('INSERT OR IGNORE INTO review(digest) VALUES (?)', (digest,))
        # Every authorized version spends the same eight outpoints. At most
        # one can confirm, so maximum fee bounds this family's exposure.
        db.execute('UPDATE policy SET peak=max(peak, ?) WHERE id=1', (fee,))
        at_boundary(stop, 'before_review_commit')
        db.commit()
        at_boundary(stop, 'after_review_commit')


def release(path, request, secret, calls, stop=None):
    with closing(connect(path)) as db:
        db.execute('BEGIN IMMEDIATE')
        raw, digest, _, pk = candidate(db, request)
        row = db.execute('SELECT sig FROM review WHERE digest=?', (digest,)).fetchone()
        if row is None:
            raise ValueError('fresh review required')
        sig = row[0]
        if sig is None:
            with oqs.Signature(ALG, secret_key=secret) as signer:
                with calls.open('ab', buffering=0) as audit:
                    audit.write(digest)
                sig = signer.sign(digest)
        with oqs.Signature(ALG) as verifier:
            check(verifier.verify(digest, sig, pk), 'signature under enrolled key')
        if row[0] is None:
            db.execute('UPDATE review SET sig=? WHERE digest=?', (sig, digest))
        at_boundary(stop, 'before_receipt_commit')
        db.commit()
        at_boundary(stop, 'after_receipt_commit')
    return raw, sig


def crash(function, *args):
    proc = mp.get_context('fork').Process(target=function, args=args)
    proc.start()
    proc.join(25)
    if proc.is_alive():
        proc.kill()
        proc.join()
    check(proc.exitcode == EXIT, 'child failed to reach requested exit boundary')


def refused(reason, function, *args):
    try:
        function(*args)
    except ValueError as error:
        check(str(error) == reason, f'unexpected refusal: {error}')
        return
    raise AssertionError(f'accepted request requiring refusal: {reason}')


def state(path, request):
    with closing(connect(path)) as db:
        _, digest, _, _ = candidate(db, request)
        row = db.execute('SELECT sig IS NOT NULL FROM review WHERE digest=?', (digest,)).fetchone()
        peak, = db.execute('SELECT peak FROM policy').fetchone()
        return (None if row is None else bool(row[0])), peak


def race_release(barrier, queue, *args):
    barrier.wait(timeout=15)
    _, sig = release(*args)
    queue.put(sha(sig).hex())


def run(root, rpc):
    with oqs.Signature(ALG) as signer:
        pk = signer.generate_keypair()
        sk = signer.export_secret_key()
    policy, miner = fixtures(rpc, pk)
    path, calls = root / 'approvals.sqlite', root / 'provider.calls'
    enroll(path, policy)
    calls.touch()
    order = sorted(policy['deposits'])
    total = sum(v[0] for v in policy['deposits'].values())
    def request(fee):
        return order, policy['recipient'], total - fee
    parent, replacement = request(2000), request(CAP)
    owner_review(path, parent)
    parent_raw, old_sig = release(path, parent, sk, calls)
    def core_sign(raw):
        signed = json.loads(rpc('signrawtransactionwithwallet', raw.hex()))
        check(signed['complete'], 'Core wallet signing')
        return signed['hex']
    initial_txid = rpc('sendrawtransaction', core_sign(parent_raw))

    crash(owner_review, path, replacement, 'before_review_commit')
    check(state(path, replacement) == (None, 2000), 'uncommitted review survived exit')
    refused('fresh review required', release, path, replacement, sk, calls)
    crash(owner_review, path, replacement, 'after_review_commit')
    check(state(path, replacement) == (False, CAP), 'durable review and fee ceiling')
    crash(release, path, replacement, sk, calls, 'before_receipt_commit')
    check(state(path, replacement) == (False, CAP), 'uncommitted signature visible')
    crash(release, path, replacement, sk, calls, 'after_receipt_commit')
    check(state(path, replacement) == (True, CAP), 'committed receipt missing')
    before = calls.stat().st_size
    raw, sig = release(path, replacement, sk, calls)
    check(calls.stat().st_size == before, 'recovery signed again after receipt commit')
    with closing(connect(path)) as db, oqs.Signature(ALG) as verifier:
        _, digest, _, _ = candidate(db, replacement)
        check(verifier.verify(digest, sig, pk) and not verifier.verify(digest, old_sig, pk), 'fresh receipt binding')

    reordered = (list(reversed(order)), replacement[1], replacement[2])
    refused('fresh review required', release, path, reordered, sk, calls)
    for action, args in [(owner_review, ()), (release, (sk, calls))]:
        refused('fee cap', action, path, request(CAP + 1), *args)
        refused('deposit set', action, path, (order[1:] + order[1:2], replacement[1], replacement[2]), *args)
        refused('recipient', action, path, (order, policy['deposits'][order[0]][1], replacement[2]), *args)
    check(calls.stat().st_size == before, 'refusal reached provider')

    # A new review at a lower fee must preserve the maximum already exposed.
    concurrent = request(CAP - 1)
    owner_review(path, concurrent)
    ctx = mp.get_context('fork')
    barrier, queue = ctx.Barrier(4), ctx.Queue()
    workers = [ctx.Process(target=race_release, args=(barrier, queue, path, concurrent, sk, calls)) for _ in range(4)]
    try:
        for worker in workers:
            worker.start()
        hashes = [queue.get(timeout=25) for _ in workers]
        for worker in workers:
            worker.join(10)
        check(all(w.exitcode == 0 for w in workers), 'concurrent release failure')
    finally:
        for worker in workers:
            if worker.is_alive():
                worker.kill()
                worker.join()
        queue.close()
    check(len(set(hashes)) == 1 and calls.stat().st_size == before + 32, 'concurrent releases must share one provider call')
    check(state(path, concurrent) == (True, CAP), 'lower fee erased earlier exposure')

    signed = core_sign(raw)
    decoded = json.loads(rpc('decoderawtransaction', signed))
    expected_txid = sha(sha(raw))[::-1].hex()
    check(decoded['txid'] == expected_txid, 'Core signed different stripped bytes')
    txid = rpc('sendrawtransaction', signed)
    mempool = json.loads(rpc('getrawmempool'))
    check(txid == expected_txid and initial_txid not in mempool and txid in mempool, 'Core replacement')
    block = json.loads(rpc('generatetoaddress', '1', miner))[0]
    check(txid in json.loads(rpc('getblock', block))['tx'], 'mined replacement')
    fee = -json.loads(rpc('gettransaction', txid), parse_float=Decimal)['fee'] * SAT
    check(fee == CAP, 'Core fee reconciliation')
    with closing(connect(path)) as db:
        check(db.execute('PRAGMA integrity_check').fetchone() == ('ok',), 'SQLite integrity')
    return dict(schema='sitoshi/0103/durable-host-fee-receipt/1', crash_boundaries_passed=4, concurrent_releases=len(hashes), concurrent_provider_calls=(calls.stat().st_size-before)//32, recovered_receipt_bytes=len(sig), final_peak_sat=state(path, replacement)[1], mined_replacement_fee_sat=int(fee), replacement_vbytes=decoded['vsize'], rejected_requests_reaching_provider=0, sqlite=sqlite3.sqlite_version, liboqs=oqs.oqs_version(), source_sha256=sha(Path(__file__).read_bytes()).hex(), scope='One enrolled deposit set, one recipient, host SQLite process exits and detached host ML-DSA approvals. Core enforces Taproot. Device power loss, storage rollback, overlapping input families and on-chain dual-signature enforcement are outside this trial.')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(prefix='sitoshi-durable-sweep-') as temp:
        root = Path(temp).resolve()
        chain = root / 'core'
        chain.mkdir()
        with regtest(chain) as rpc:
            print(json.dumps(run(root, rpc), sort_keys=True), flush=True)
