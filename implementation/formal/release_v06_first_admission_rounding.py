"""Measure the Core 28 first-admission boundary cited in the Turn 733 freeze.

Use ordinary confirmed Taproot inputs on a private regtest chain. Reuse the
same signed bytes across restarts. Only testmempoolaccept sees the candidates.
Run without --update-draft for a read-only repository replay.
"""
import argparse
import hashlib
import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path

from z3 import Int, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
RATES = (5604, 5605, 5606, 5607)
FEES = tuple(range(2234, 2240))
SIZE = 399
QUOTE = 2236
COIN = 100_000_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def amount(sats):
    return format(Decimal(sats) / COIN, '.8f')


def binary(name):
    path = shutil.which(name)
    if not path:
        raise RuntimeError(f'{name} is required on the Core pod')
    return path


def rpc_port():
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        return sock.getsockname()[1]


@contextmanager
def receiver(datadir, rate):
    port = rpc_port()
    common = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
    cli = [binary('bitcoin-cli'), *common, '-rpcclienttimeout=30']
    proc = subprocess.Popen([binary('bitcoind'), *common, '-server=1', '-listen=0',
                             '-connect=0', '-discover=0', '-printtoconsole=0',
                             '-fallbackfee=0.00020000', f'-minrelaytxfee={amount(rate)}'],
                            stdout=subprocess.DEVNULL)
    def rpc(method, *args, wallet=False):
        prefix = cli + (['-rpcwallet=rounding'] if wallet else [])
        params = [x if isinstance(x, str) else json.dumps(x) for x in args]
        raw = subprocess.check_output([*prefix, method, *params], text=True, timeout=40).strip()
        if raw.startswith(('{', '[')):
            return json.loads(raw, parse_float=Decimal)
        return raw
    try:
        subprocess.run([*cli, '-rpcwait', '-rpcwaittimeout=35', 'getblockcount'],
                       check=True, stdout=subprocess.DEVNULL, timeout=40)
        info = rpc('getnetworkinfo')
        require(info['version'] == 280000, f'expected Bitcoin Core 28.0, got {info["subversion"]}')
        pool = rpc('getmempoolinfo')
        for key in ('minrelaytxfee', 'mempoolminfee'):
            require(pool[key] * COIN == rate, f'{key} differs from the requested {rate} sat/kvB')
        yield rpc
    finally:
        if proc.poll() is None:
            try:
                subprocess.run([*cli, 'stop'], check=True, stdout=subprocess.DEVNULL,
                               stderr=subprocess.DEVNULL, timeout=8)
                proc.wait(timeout=20)
            except (subprocess.SubprocessError, OSError):
                proc.kill()
                proc.wait()


def signed_payments(rpc):
    rpc('createwallet', 'rounding')
    def address():
        return rpc('getnewaddress', '', 'bech32m', wallet=True)
    mining = address()
    rpc('generatetoaddress', 101, mining)
    deposits = [address() for _ in range(6)]
    funding = rpc('sendmany', '', {addr: '0.01000000' for addr in deposits}, wallet=True)
    rpc('generatetoaddress', 1, mining)
    coins = rpc('listunspent', 1, 9999999, deposits, wallet=True)
    require(len(coins) == 6 and {x['address'] for x in coins} == set(deposits), 'funding outputs missing')
    require(all(x['txid'] == funding and x['amount'] * COIN == 1_000_000 for x in coins), 'funding mismatch')
    inputs = [{'txid': funding, 'vout': x['vout']} for x in sorted(coins, key=lambda x: x['vout'])]
    dest = address()
    payments = {}
    for fee in FEES:
        raw = rpc('createrawtransaction', inputs, [{dest: amount(6_000_000 - fee)}])
        signed = rpc('signrawtransactionwithwallet', raw, wallet=True)
        require(signed['complete'], 'incomplete wallet signature')
        tx = rpc('decoderawtransaction', signed['hex'])
        require(tx['vsize'] == SIZE and len(tx['vout']) == 1, 'fixture size or output count changed')
        require(6_000_000 - tx['vout'][0]['value'] * COIN == fee, 'serialized fee mismatch')
        payments[fee] = signed['hex']
    return payments


def measure(rpc, payments):
    require(rpc('getrawmempool') == [], 'first admission requires an empty mempool')
    results = {}
    for fee, raw in payments.items():
        row, = rpc('testmempoolaccept', [raw])
        results[fee] = row['allowed']
        if row['allowed']:
            require(row['vsize'] == SIZE and row['fees']['base'] * COIN == fee, 'Core fee or policy size mismatch')
        else:
            reason = row.get('reject-reason', '')
            require(reason in ('min relay fee not met', 'mempool min fee not met'), f'unrelated refusal: {reason}')
    accepted = [f for f in FEES if results[f]]
    require(bool(accepted) and not results[FEES[0]], 'fee window does not bracket the threshold')
    low = min(accepted)
    require(all(results[f] == (f >= low) for f in FEES), 'nonmonotone admission results')
    require(rpc('getrawmempool') == [], 'candidate entered the mempool')
    return low


def rounding_models():
    rate = Int('integer_sat_per_kvb')
    rows = {}
    for name, offset in [('floor', 0), ('ceiling', 999)]:
        fee = (rate * SIZE + offset) / 1000
        first = ((QUOTE + 1) * 1000 - offset + SIZE - 1) // SIZE
        below = Solver()
        below.add(rate >= 0, rate < first, fee > QUOTE)
        at = Solver()
        at.add(rate == first, fee > QUOTE)
        require(below.check() == unsat and at.check() == sat, f'{name} boundary proof failed')
        rows[name] = {'first_refusal_rate': first,
                      'minimum_fees': [(r * SIZE + offset) // 1000 for r in RATES]}
    return rows


def update_draft(note, temp):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    marker = '// release-v06-first-admission-rounding'
    block = f'{marker}\n== First admission of the 399 vB sweep\n{note}\n'
    original = draft.read_bytes()
    block_bytes = block.encode('utf-8')
    if marker.encode() in original:
        require(original.count(marker.encode()) == 1 and block_bytes in original, 'existing archival note differs')
        return
    fragment = temp / 'rounding-note.typ'
    fragment.write_bytes(block_bytes)
    subprocess.run([binary('typst'), 'compile', str(fragment), str(temp / 'rounding-note.pdf')], check=True)
    candidate = original + b'\n\n' + block_bytes
    with tempfile.NamedTemporaryFile(dir=draft.parent, delete=False) as handle:
        staged = Path(handle.name)
    try:
        staged.write_bytes(candidate)
        shutil.copymode(draft, staged)
        require(draft.read_bytes() == original, 'working specification changed during verification')
        os.replace(staged, draft)
    finally:
        staged.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    external = 'implementation/formal/migration_destination_binding_z3.py'
    subprocess.run([sys.executable, '-B', str(ROOT / external)], cwd=ROOT, check=True, timeout=40)
    models = rounding_models()
    with tempfile.TemporaryDirectory(prefix='sitoshi-first-admission-') as work:
        temp = Path(work)
        data = temp / 'node'
        data.mkdir()
        payments = None
        thresholds = []
        for rate in RATES:
            with receiver(data, rate) as rpc:
                if payments is None:
                    payments = signed_payments(rpc)
                thresholds.append(measure(rpc, payments))
        matches = [name for name, result in models.items() if result['minimum_fees'] == thresholds]
        require(len(matches) == 1, f'Core thresholds {thresholds} do not identify one model: {models}')
        model = matches[0]
        boundary = models[model]['first_refusal_rate']
        require(boundary in RATES and boundary - 1 in RATES, 'first refusal was not tested on both sides')
        require(thresholds[RATES.index(boundary - 1)] <= QUOTE < thresholds[RATES.index(boundary)], 'unbracketed refusal')
        note = (f'Turn 733 used a ceiling calculation to place the first fee floor above a 2,236 sat quote at 5,605 sat/kvB. '
                f'On Bitcoin Core 28.0, a fresh six-input Taproot payment of 399 vB paying 2,236 sat passed first admission '
                f'at {boundary - 1:,} sat/kvB and was refused at {boundary:,} sat/kvB. At configured floors of '
                f'5,604, 5,605, 5,606 and 5,607 sat/kvB, the measured minimum fees were {", ".join(f"{x:,}" for x in thresholds)} sat, '
                f'respectively. Each minimum passed and one satoshi less failed on the same signed fixtures across restarts. '
                'The mempool was empty and all six inputs were confirmed. A resident original or a child requires the separate replacement checks.')
        if args.update_draft:
            update_draft(note, temp)
        print(json.dumps({'result': 'PASS', 'core_version': '28.0', 'external_z3_exit_0': external,
                          'rates_sat_per_kvb': RATES, 'minimum_fees_sat': thresholds,
                          'z3_models': models, 'observed_model': model, 'first_refusal_sat_per_kvb': boundary,
                          'quote_fixture_sha256': hashlib.sha256(bytes.fromhex(payments[QUOTE])).hexdigest(),
                          'draft_update_requested': args.update_draft, 'public_pdf_created': False}))


if __name__ == '__main__':
    main()
