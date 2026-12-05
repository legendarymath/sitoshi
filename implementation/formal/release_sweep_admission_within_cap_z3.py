"""Replay the honest RB7R fee fixture and test an independently approved absolute cap."""
import argparse
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path

from z3 import And, Exists, Ints, Solver, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.5.pdf'
PUBLIC_SHA = 'a2b4eecabc563b9d50d2738589db2390c55da209c84bac4a76f4d4de0c53ec85'
SAT = Decimal(100000000)
CAP = 4000
ARCHIVED_QUOTE = 4862
PROBES = (3671, 3672, CAP, CAP + 1, ARCHIVED_QUOTE)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def satoshis(value):
    scaled = Decimal(value) * SAT
    require(scaled == scaled.to_integral_value(), 'fractional satoshi in RPC amount')
    return int(scaled)


def btc(amount):
    return format(Decimal(amount) / SAT, '.8f')


def prove_change_interval():
    funding, recipient, min_change, required_fee, cap, change = Ints('funding recipient min_change required_fee cap change')
    fee = funding - recipient - change
    feasible = Exists([change], And(change >= min_change, fee >= required_fee, fee <= cap))
    criterion = And(required_fee <= cap, funding >= recipient + min_change + required_fee)
    solver = Solver()
    solver.set(timeout=10000)
    solver.add(funding >= 0, recipient >= 0, min_change >= 0, required_fee >= 0, cap >= 0)
    solver.add(feasible != criterion)
    require(solver.check() == unsat, 'change-output affordability equivalence did not verify')
    return 'unsat'


def replay_external():
    import sys
    source = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    run = subprocess.run([sys.executable, str(source)], cwd=ROOT, capture_output=True, text=True, check=True, timeout=45)
    rows = json.loads(run.stdout)
    for wait in (2, 6, 12):
        bound = [r for r in rows if r['wait_blocks'] == wait and r['key_recovery_delay_blocks'] == 0 and r['bind_every_spend']]
        actual = {(r['query'], r['result']) for r in bound}
        require(actual == {('committed_destination', 'sat'), ('different_destination', 'unsat')}, f'migration binding replay at {wait} blocks: {actual}')
    return source.name


def read_fixture(rpc):
    def address():
        return rpc('getnewaddress', '', 'bech32m', wallet=True)

    rpc('createwallet', 'release_probe')
    rpc('generatetoaddress', 110, address())
    coins = rpc('listunspent', 101, wallet=True)[:6]
    require(len(coins) == 6, 'need six mature funding outputs')
    values = {}
    for coin in coins:
        key = (coin['txid'], coin['vout'])
        confirmed = rpc('gettxout', *key, False)
        require(confirmed and confirmed['confirmations'] >= 101, 'missing mature prevout')
        values[key] = satoshis(confirmed['value'])
    inputs = [{'txid': txid, 'vout': index, 'sequence': 4294967293} for txid, index in values]
    recipient, change_address = address(), address()
    payment = 100000000

    def sign(ins, outputs):
        raw = rpc('createrawtransaction', ins, outputs)
        signed = rpc('signrawtransactionwithwallet', raw, wallet=True)
        require(signed['complete'], 'wallet did not complete every input signature')
        return signed['hex']

    def sweep(ins, fee):
        total = sum(values[(i['txid'], i['vout'])] for i in ins)
        return sign(ins, [{recipient: btc(payment)}, {change_address: btc(total - payment - fee)}])

    def review(raw):
        decoded = rpc('decoderawtransaction', raw)
        keys = [(i['txid'], i['vout']) for i in decoded['vin']]
        require(len(keys) == len(set(keys)) and set(keys) == set(values), 'unexpected sweep inputs')
        amounts = {o['scriptPubKey']['address']: satoshis(o['value']) for o in decoded['vout']}
        require(len(decoded['vout']) == 2 and set(amounts) == {recipient, change_address}, 'unexpected outputs')
        require(amounts[recipient] == payment and amounts[change_address] > 0, 'payment or change mismatch')
        fee = sum(values[k] for k in keys) - sum(amounts.values())
        require(fee >= 0, 'negative fee')
        return fee, decoded['vsize']

    # Sign all alternatives while their six confirmed prevouts are available.
    original = sweep(inputs[:2], 424)
    candidates = {fee: sweep(inputs, fee) for fee in PROBES}
    parent_id = rpc('sendrawtransaction', original)
    parent = rpc('decoderawtransaction', original)
    pay_index = next(o['n'] for o in parent['vout'] if o['scriptPubKey']['address'] == recipient)
    child = sign([{'txid': parent_id, 'vout': pay_index, 'sequence': 4294967293}], [{address(): btc(payment - 2806)}])
    child_id = rpc('sendrawtransaction', child)
    parent_entry = rpc('getmempoolentry', parent_id)
    child_entry = rpc('getmempoolentry', child_id)
    package = (parent_entry['vsize'], satoshis(parent_entry['fees']['base']), child_entry['vsize'], satoshis(child_entry['fees']['base']))
    require(package == (212, 424, 111, 2806), f'archive fixture differs: {package}')
    require(parent_entry['descendantcount'] == 2 and parent_entry['descendantsize'] == 323 and satoshis(parent_entry['fees']['descendant']) == 3230, 'receiver package differs')

    results = []
    for proposed_fee, raw in candidates.items():
        fee, vsize = review(raw)
        require((fee, vsize) == (proposed_fee, 442), 'signed candidate differs from requested fixture')
        entry = rpc('testmempoolaccept', [raw])[0]
        require(entry['allowed'] == (fee >= 3672), f'unexpected admission at {fee} sat: {entry}')
        if entry['allowed']:
            require(satoshis(entry['fees']['base']) == fee, 'receiver fee differs from wallet readback')
        results.append({'signed_fee_sat': fee, 'receiver_accepted': entry['allowed'], 'within_wallet_cap': fee <= CAP})

    def submit(raw):
        actual_fee, _ = review(raw)
        if actual_fee > CAP:
            return None
        return rpc('sendrawtransaction', raw)

    require(submit(candidates[CAP + 1]) is None, 'over-cap transaction was submitted')
    require(set(rpc('getrawmempool')) == {parent_id, child_id}, 'wallet withholding changed the receiver package')
    submitted = submit(candidates[CAP])
    entry = rpc('getmempoolentry', submitted)
    require(set(rpc('getrawmempool')) == {submitted} and satoshis(entry['fees']['base']) == CAP, 'receiver did not retain the exact-cap replacement')
    return results


def core_replay():
    daemon = shutil.which('bitcoind')
    cli = shutil.which('bitcoin-cli')
    require(daemon and cli, 'bitcoind and bitcoin-cli must be on PATH')
    with tempfile.TemporaryDirectory(prefix='sitoshi-release-cap-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        process = subprocess.Popen([daemon, *flags, '-server=1', '-listen=0', '-connect=0', '-printtoconsole=0'])
        try:
            def rpc(method, *args, wallet=False):
                options = ['-rpcwallet=release_probe'] if wallet else []
                encoded = [arg if isinstance(arg, str) else json.dumps(arg) for arg in args]
                run = subprocess.run([cli, *flags, '-rpcwait', '-rpcwaittimeout=30', *options, method, *encoded], text=True, capture_output=True, timeout=60)
                require(run.returncode == 0, f'{method}: {run.stderr.strip()}')
                raw = run.stdout.strip()
                return json.loads(raw, parse_float=Decimal) if raw.startswith(('{', '[')) else raw

            version = rpc('getnetworkinfo')['subversion']
            require(version == '/Satoshi:28.0.0/', f'expected archived Core version, got {version}')
            return version, read_fixture(rpc)
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def update_draft():
    marker = '// release-sweep-admission-within-cap-z3'
    note = '''// release-sweep-admission-within-cap-z3
== A wallet fee cap on the growing sweep
In Turn 747 the signer displayed 4,862 sat for a 442 vB replacement. The receiving Bitcoin Core 28 node held the original sweep and the wallet's own child. In a fresh replay with that package, the receiver refused a signed replacement paying 3,671 sat and admitted one paying 3,672 sat. With a separately approved 4,000 sat limit, the wallet submitted a newly signed 4,000 sat replacement. It withheld the 4,001 sat alternative after checking the signed outputs against the six confirmed input values. The receiver would have accepted that alternative.

The display can exceed a user's budget even when a payment within that budget clears the selected receiver. This measurement applies to the recorded mempool state and transaction size. A change to the signed outputs requires a fresh signature. The v0.6 fee display remains under Red-Team review.
'''
    before = DRAFT.read_bytes()
    newline = '\r\n' if b'\r\n' in before else '\n'
    addition = note.replace('\n', newline).encode('utf-8')
    if marker.encode() in before:
        require(before.count(marker.encode()) == 1 and addition in before, 'existing archive entry differs')
        return 'present'
    candidate = before + (newline * 2).encode() + addition
    with tempfile.TemporaryDirectory(dir=DRAFT.parent, prefix='.cap-review-') as staging:
        # Place the compilation input alongside the draft so its relative paths resolve identically.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='cap-review-', suffix='.typ', delete=False) as handle:
            private_source = Path(handle.name)
        try:
            private_source.write_bytes(candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(private_source), str(Path(staging) / 'private.pdf')], cwd=ROOT, check=True, timeout=90)
            require(DRAFT.read_bytes() == before, 'draft changed during private build')
            shutil.copymode(DRAFT, private_source)
            os.replace(private_source, DRAFT)
        finally:
            private_source.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    require(hashlib.sha256(PUBLIC.read_bytes()).hexdigest() == PUBLIC_SHA, 'public v0.5 checksum mismatch')
    external = replay_external()
    proof = prove_change_interval()
    version, rows = core_replay()
    draft = update_draft() if args.update_draft else 'read-only run'
    print(json.dumps({'result': 'PASS', 'core': version, 'external_z3_replay': external, 'change_interval_counterexample': proof, 'archived_signer_quote_sat': ARCHIVED_QUOTE, 'wallet_cap_sat': CAP, 'receiver_probes': rows, 'submitted_fee_sat': CAP, 'draft': draft, 'public_v05_sha256': PUBLIC_SHA, 'public_pdf_created': False, 'scope': 'Honest single receiver, fixed package, confirmed prevouts, fixed payment and signer-owned change. The Z3 equivalence covers integer affordability. The admission results are Core observations.'}))


if __name__ == '__main__':
    main()
