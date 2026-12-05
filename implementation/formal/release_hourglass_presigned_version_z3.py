"""Check the wallet effect of the proposed Hourglass version marker on isolated Core regtest."""
import argparse
from collections import Counter
from contextlib import contextmanager
from decimal import Decimal
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import struct
import subprocess
import sys
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]
PUBLIC = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION = '5e52846b6dcae9cdd4c455185051b600c8bf197b82948f9f26730b4ecaa2e59d'
# The public generator point and scalar 1 are a disposable regtest fixture.
PUB = '0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798'
SCRIPT = bytes.fromhex('21' + PUB + 'ac')
FEE = 10000


def require(ok, message):
    if not ok:
        raise RuntimeError(str(message))


def sha(data):
    return hashlib.sha256(data).hexdigest()


def fixture_wif():
    payload = b'\xef' + (1).to_bytes(32, 'big') + b'\x01'
    checksum = hashlib.sha256(hashlib.sha256(payload).digest()).digest()[:4]
    n = int.from_bytes(payload + checksum, 'big')
    encoded = ''
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    while n:
        n, digit = divmod(n, 58)
        encoded = alphabet[digit] + encoded
    return encoded


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for base in (Path('/opt'), Path('/workspace'), ROOT.parent):
        for path in sorted(base.glob('bitcoin*/bin/' + name)):
            if path.is_file() and os.access(path, os.X_OK):
                return str(path)
    raise RuntimeError('Missing binary: ' + name)


@contextmanager
def node(datadir, standard):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    flags = ['-regtest', '-datadir=' + str(datadir), '-rpcport=' + str(port)]
    daemon = [binary('bitcoind'), *flags, '-listen=0', '-connect=0', '-disablewallet=1', '-persistmempool=0', '-printtoconsole=0', '-acceptnonstdtxn=' + ('0' if standard else '1')]
    cli = [binary('bitcoin-cli'), *flags]
    process = subprocess.Popen(daemon)

    def rpc(method, *args):
        values = [arg if isinstance(arg, str) else json.dumps(arg) for arg in args]
        raw = subprocess.check_output([*cli, method, *values], text=True, timeout=90).strip()
        try:
            return json.loads(raw, parse_float=Decimal)
        except ValueError:
            return raw

    try:
        subprocess.run([*cli, '-rpcwait', '-rpcwaittimeout=45', 'getblockcount'], check=True, capture_output=True, timeout=55)
        require(rpc('getnetworkinfo')['version'] == 280000, 'This receipt targets Bitcoin Core 28.0')
        require(rpc('getblockchaininfo')['chain'] == 'regtest', 'Expected private regtest')
        yield rpc
    finally:
        if process.poll() is None:
            try:
                rpc('stop')
                process.wait(timeout=25)
            finally:
                if process.poll() is None:
                    process.kill()
                    process.wait()


def unsigned(version, prev_id, index, output_sat):
    # One input with an empty scriptSig and final sequence. One compressed P2PK output.
    raw = struct.pack('<iB', version, 1) + bytes.fromhex(prev_id)[::-1]
    raw += struct.pack('<IBI', index, 0, 0xffffffff)
    raw += struct.pack('<BQB', 1, output_sat, len(SCRIPT)) + SCRIPT + bytes(4)
    return raw.hex()


def sign(rpc, raw):
    signed = rpc('signrawtransactionwithkey', raw, [fixture_wif()], [], 'ALL')
    require(signed['complete'], signed.get('errors', 'signature incomplete'))
    return signed['hex']


def probe(rpc, raw):
    row, = rpc('testmempoolaccept', [raw])
    return {'allowed': row['allowed'], 'reason': row.get('reject-reason', '')}


def failed_script(row):
    return not row['allowed'] and any(word in row['reason'].lower() for word in ('script', 'signature'))


def wallet_fixture(datadir):
    rows = {}
    with node(datadir, standard=True) as rpc:
        descriptor = rpc('getdescriptorinfo', 'pk(' + PUB + ')')['descriptor']
        first = rpc('generatetodescriptor', 101, descriptor)[0]
        coinbase = rpc('getblock', first, 2)['tx'][0]
        output, = [out for out in coinbase['vout'] if out['scriptPubKey']['hex'] == SCRIPT.hex()]
        balance = int(output['value'] * 100000000)
        parents = {v: sign(rpc, unsigned(v, coinbase['txid'], output['n'], balance - FEE)) for v in (2, 4)}
        ids = {v: rpc('decoderawtransaction', raw)['txid'] for v, raw in parents.items()}
        require(ids[2] != ids[4], 'Expected distinct parent outpoints')
        rows['standard_parent_v2'] = probe(rpc, parents[2])
        rows['standard_parent_v4'] = probe(rpc, parents[4])
        require(rows['standard_parent_v2']['allowed'], rows)
        require(not rows['standard_parent_v4']['allowed'] and 'version' in rows['standard_parent_v4']['reason'].lower(), rows)

    with node(datadir, standard=False) as rpc:
        rows['permissive_parent_v4'] = probe(rpc, parents[4])
        rows['relabel_without_signing'] = probe(rpc, '04000000' + parents[2][8:])
        require(rows['permissive_parent_v4']['allowed'] and failed_script(rows['relabel_without_signing']), rows)
        require(rpc('sendrawtransaction', parents[2]) == ids[2], 'Old parent submission failed')
        old_child = sign(rpc, unsigned(4, ids[2], 0, balance - 2 * FEE))
        rows['v4_child_with_original_parent'] = probe(rpc, old_child)
        require(rows['v4_child_with_original_parent']['allowed'], rows)

    with node(datadir, standard=False) as rpc:
        require(rpc('getrawmempool') == [], 'Prior branch retained in mempool')
        require(rpc('sendrawtransaction', parents[4]) == ids[4], 'Replacement parent submission failed')
        rows['original_child_with_replacement_parent'] = probe(rpc, old_child)
        missing = rows['original_child_with_replacement_parent']
        require(not missing['allowed'] and 'missing' in missing['reason'].lower(), rows)
        raw = bytes.fromhex(old_child)
        require(raw[:5] == bytes.fromhex('0400000001') and raw[5:37] == bytes.fromhex(ids[2])[::-1], 'Unexpected child framing')
        repointed = raw[:5] + bytes.fromhex(ids[4])[::-1] + raw[37:]
        rows['repoint_child_keep_signature'] = probe(rpc, repointed.hex())
        fresh = sign(rpc, unsigned(4, ids[4], 0, balance - 2 * FEE))
        rows['repoint_child_and_sign'] = probe(rpc, fresh)
        require(failed_script(rows['repoint_child_keep_signature']) and rows['repoint_child_and_sign']['allowed'], rows)
    return rows


def dependency_proof():
    # Topological numbering covers every acyclic four-transaction queue up to relabeling.
    # A seed requires a version edit. A changed version or previous outpoint changes
    # txid and requires fresh SIGHASH_ALL authorization in this fixed P2PK model.
    n = 4
    seed = z3.Bools('v0 v1 v2 v3')
    changed = z3.Bools('c0 c1 c2 c3')
    signed = z3.Bools('s0 s1 s2 s3')
    edge = {(p, i): z3.Bool(f'e{p}_{i}') for i in range(n) for p in range(i)}

    def obligations(ids, sigs):
        rules = []
        for i in range(n):
            inputs = [z3.And(edge[p, i], ids[p]) for p in range(i)]
            rules.append(z3.Implies(z3.Or(seed[i], *inputs), z3.And(ids[i], sigs[i])))
        return z3.And(*rules)

    reachable = list(seed)
    for _ in range(n - 1):
        reachable = [z3.Or(reachable[i], *[z3.And(edge[p, i], reachable[p]) for p in range(i)]) for i in range(n)]
    missing = z3.Or(*[z3.And(reachable[i], z3.Not(signed[i])) for i in range(n)])
    queries = {'reachable_transaction_keeps_old_signature': z3.And(obligations(changed, signed), missing), 'editing_exactly_reachable_set_violates_obligation': z3.Not(obligations(reachable, reachable))}
    answers = {}
    for name, query in queries.items():
        solver = z3.Solver()
        solver.add(query)
        answer = solver.check()
        require(answer == z3.unsat, (name, str(answer)))
        answers[name] = str(answer)
    return answers


def prior_results():
    migration = ROOT / 'implementation/formal/migration_destination_binding_z3.py'
    out = subprocess.check_output([sys.executable, str(migration)], cwd=ROOT, timeout=90)
    require(sha(out) == MIGRATION, 'External destination-binding replay differs from Turn 114')
    # Exact maximum untagged revenue alongside each full-allowance candidate.
    fees = Counter()
    for capacity in range(10000, 10250):
        revenue_small = 7750 + 500 * ((capacity - 155) // 250)
        filler_wallet = 500 * ((capacity - 2321) // 250)
        fees[1 + revenue_small - filler_wallet] += 1
    require(fees == {11751: 84, 12251: 166}, fees)
    pdf = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.1.pdf'
    require(sha(pdf.read_bytes()) == PUBLIC, 'Public v0.1 digest mismatch')
    require(any(line.split() and line.split()[0] == PUBLIC and Path(line.split()[-1].lstrip('*')).name == pdf.name for line in (pdf.parent / 'SHA256SUMS.txt').read_text().splitlines()), 'Release manifest mismatch')
    return {'migration_stdout_sha256': MIGRATION, 'turn114_capacities_by_strict_fee_sat': dict(fees), 'v01_sha256': PUBLIC}


NOTE = '''

== Wallet signatures under the proposed Hourglass version marker

The Turn 111 marker would require version 4 for a tagged spend. In a Bitcoin Core 28.0 regtest fixture, a bare P2PK parent passed standard mempool policy at version 2. The separately signed version-4 parent failed the version policy check and passed with nonstandard transactions enabled. Editing the version while retaining the old signature failed script validation.

The child already used version 4. Replacing its parent changed the outpoint it spent. Core accepted the original child alongside its original parent. With only the replacement parent available, Core reported a missing input. Updating the outpoint and keeping the original signature failed script validation. Signing the updated child passed. A wallet preparing this migration therefore needs signing access for the affected descendants as well as the marked parent.

For four transactions with arbitrary acyclic dependencies, Z3 checked that the minimum set requiring new signatures consists of the transactions whose versions change and all their descendants. The model fixes the payment graph and outputs, uses single-input P2PK signing semantics for each affected input with SIGHASH_ALL, and assumes distinct transaction IDs and signature digests for the edits. The Core fixture exercises one parent-child edge. Peer propagation, miner behavior and activation remain open.

The Turn 114 fee calculation also reproduced across 250 capacities. With whole 250 vB fillers paying 500 sat, the wallet's strict winning fee was 11,751 sat at 84 capacities and 12,251 sat at 166.
'''


def archive(record):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    marker = b'== Wallet signatures under the proposed Hourglass version marker'
    note = NOTE.encode()
    if marker in original:
        require(original.count(marker) == 1 and note.strip() in original, 'Archival entry differs; review before editing')
        candidate = original
    else:
        candidate = original.rstrip() + note
    with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as tmp:
        source = Path(tmp.name)
        tmp.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as scratch:
            pdf = Path(scratch) / 'preview.pdf'
            if shutil.which('typst'):
                subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)], check=True, timeout=90)
            else:
                import typst
                typst.compile(str(source), output=str(pdf), root=str(ROOT))
            require(pdf.read_bytes().startswith(b'%PDF-'), 'Archival render failed')
        if record and candidate != original:
            require(draft.read_bytes() == original, 'Archival source changed during render; retry against latest')
            os.chmod(source, draft.stat().st_mode & 0o777)
            os.replace(source, draft)
        return {'rendered_source_sha256': sha(candidate), 'archival_entry_present': note.strip() in draft.read_bytes()}
    finally:
        source.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record', action='store_true', help='Record the rendered entry after all checks pass')
    args = parser.parse_args()
    report = {'replays': prior_results(), 'z3_version': z3.get_version_string(), 'z3': dependency_proof()}
    with tempfile.TemporaryDirectory(prefix='sitoshi-version-wallet-') as scratch:
        report['core_28_regtest'] = wallet_fixture(Path(scratch))
    report['archive'] = archive(args.record)
    print(json.dumps(report, indent=2))
    print('PASS signed parent and child controls, version policy, dependency proof, prior receipts and archival render')


if __name__ == '__main__':
    main()
