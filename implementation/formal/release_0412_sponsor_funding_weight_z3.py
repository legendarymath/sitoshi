"""Replay SIT-BIP-0412 and price one additional sponsor funding transaction."""
import argparse
import hashlib
import json
import os
import re
import shutil
import socket
import subprocess
import sys
import tempfile
from decimal import Decimal
from pathlib import Path

from z3 import Int, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
PUBLICATION = Path('implementation/crypto/dormant_witness_backed_fee_ladder.py')
FUNDING_RULE = Path('implementation/formal/release_dormant_commit_fee_key_scope_z3.py')
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARKER = '// release-0412-funding-weight-v1'
VERIFY = 'python3 implementation/formal/release_0412_sponsor_funding_weight_z3.py'
TURN_872_SHA = 'b24947877555ef792b53efffa56a64b2b6b5ceb30161e7dce8bfea68726f02b6'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def replay(work):
    # Earlier release checks can stage draft text. Give both replays a private tree.
    tree = work / 'replay'
    for name in ('implementation', 'specs', 'benchmarks'):
        shutil.copytree(ROOT / name, tree / name, ignore=shutil.ignore_patterns('__pycache__'))
    hashes = {}
    for path in (FUNDING_RULE, PUBLICATION):
        digest = hashlib.sha256((tree / path).read_bytes()).hexdigest()
        hashes[path.as_posix()] = digest
        if path == PUBLICATION:
            require(digest == TURN_872_SHA, 'Publication fixture differs from Turn 872')
        run = subprocess.run([sys.executable, str(path)], cwd=tree, text=True,
                             stdout=subprocess.PIPE, timeout=300, check=True)
    # The publication harness can print a human-readable line next to its JSON.
    decoder = json.JSONDecoder()
    rows = {}
    for match in re.finditer(r'\{', run.stdout):
        try:
            row, _ = decoder.raw_decode(run.stdout, match.start())
        except ValueError:
            continue
        if not isinstance(row, dict) or 'packed_weight_WU' not in row:
            continue
        n = row['rungs']
        require(n in (2, 9) and n not in rows, 'Unexpected or duplicate fixture row')
        require(row['recovered_digests'] == n and row['equal_total_fee_sat'] == 1000 * n,
                'Publication readback or matched-fee control changed')
        rows[n] = row
    require(set(rows) == {2, 9}, 'Missing publication fixture')
    nine = rows[9]
    # W = 3 * stripped bytes + wire bytes. Fresh witness signatures can change both W and wire bytes.
    for layout, old_weight, old_wire in [('packed', 978, 555), ('chain', 5937, 2238)]:
        require(nine[layout + '_weight_WU'] - nine[layout + '_wire_B'] == old_weight - old_wire,
                'Nine-rung stripped serialization differs from Turn 872: ' + layout)
    return rows, hashes


def measure_funding(datadir):
    daemon = shutil.which('bitcoind')
    require(daemon, 'bitcoind is required')
    cli = shutil.which('bitcoin-cli') or str(Path(daemon).with_name('bitcoin-cli'))
    datadir.mkdir()
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    common = ['-regtest', '-datadir=' + str(datadir), '-rpcport=' + str(port)]
    node = subprocess.Popen([daemon, *common, '-server=1', '-listen=0', '-connect=0',
                             '-discover=0', '-acceptnonstdtxn=0', '-printtoconsole=0'])

    def rpc(method, *args):
        return subprocess.check_output([cli, *common, '-rpcwait', '-rpcwaittimeout=30',
                                       method, *args], text=True, timeout=60).strip()

    try:
        version = json.loads(rpc('getnetworkinfo'))['version']
        rpc('createwallet', 'funding')
        source = rpc('getnewaddress', '', 'bech32')
        change = rpc('getnewaddress', '', 'bech32')
        pubkey = json.loads(rpc('getaddressinfo', source))['pubkey']
        descriptor = json.loads(rpc('getdescriptorinfo', 'wsh(pk(' + pubkey + '))'))['descriptor']
        destination = json.loads(rpc('deriveaddresses', descriptor))[0]
        rpc('generatetoaddress', '102', source)
        coin = json.loads(rpc('listunspent', '101'), parse_float=Decimal)[0]
        require(bytes.fromhex(coin['scriptPubKey'])[:2] == bytes([0, 20]), 'Funding input must be P2WPKH')
        inputs = [{'txid': coin['txid'], 'vout': coin['vout']}]
        outputs = [{destination: '1.00000000'}, {change: format(coin['amount'] - Decimal('1.00002000'), '.8f')}]
        raw = rpc('createrawtransaction', json.dumps(inputs), json.dumps(outputs))
        signed = json.loads(rpc('signrawtransactionwithwallet', raw))
        require(signed['complete'], 'Funding signature missing')
        probe = json.loads(rpc('testmempoolaccept', json.dumps([signed['hex']])))[0]
        require(probe['allowed'], 'Funding transaction failed standard relay')
        txid = rpc('sendrawtransaction', signed['hex'])
        block = json.loads(rpc('generatetoaddress', '1', source))[0]
        tx, = [t for t in json.loads(rpc('getblock', block, '2'))['tx'] if t['txid'] == txid]
        require(len(tx['vin']) == 1 and tx['vin'][0]['scriptSig']['hex'] == '', 'Unexpected funding input')
        require([v['scriptPubKey']['type'] for v in tx['vout']] == ['witness_v0_scripthash', 'witness_v0_keyhash'],
                'Unexpected funding outputs')
        signature, key = map(bytes.fromhex, tx['vin'][0]['txinwitness'])
        require(len(key) == 33 and 9 <= len(signature) <= 73, 'Unexpected witness encoding')
        # Marker and flag, item count, two one-byte item lengths, and the compressed key.
        fixed_witness = 2 + 1 + 2 + len(key)
        stripped = tx['size'] - fixed_witness - len(signature)
        require(stripped == 125 and tx['weight'] == 4 * stripped + fixed_witness + len(signature),
                'Funding serialization does not match mined weight')
        return {'core_version': version, 'funding_txid': txid, 'mined_block': block,
                'stripped_B': stripped, 'fixed_witness_B': fixed_witness,
                'signature_including_hashtype_B': len(signature), 'weight_WU': tx['weight']}
    finally:
        if node.poll() is None:
            node.terminate()
        try:
            node.wait(timeout=30)
        except subprocess.TimeoutExpired:
            node.kill()
            node.wait()


def funding_budget(row, funding):
    packed, chain = row['packed_weight_WU'], row['chain_weight_WU']
    saving = chain - packed
    sig = Int('funding_signature_bytes')
    overhead = Int('additional_setup_weight')
    fixed = 4 * funding['stripped_B'] + funding['fixed_witness_B']
    solver = Solver()

    def check(*constraints):
        solver.push()
        solver.add(*constraints)
        result = solver.check()
        solver.pop()
        require(result in (sat, unsat), 'Z3 did not decide a linear bound')
        return result

    require(saving > 0, 'Publication alone did not save weight')
    require(check(overhead >= 0, (packed + overhead < chain) != (overhead <= saving - 1)) == unsat,
            'Strict setup budget failed')
    bounds = (sig >= 9, sig <= 73, overhead == fixed + sig)
    actual = funding['signature_including_hashtype_B']
    require(check(*bounds, sig == actual, overhead == funding['weight_WU']) == sat,
            'Mined funding transaction falls outside the model')
    positive = check(*bounds, packed + overhead < chain)
    nonpositive = check(*bounds, packed + overhead >= chain)
    return {'rungs': row['rungs'], 'packed_publication_WU': packed, 'chain_publication_WU': chain,
            'equal_publication_fee_sat': row['equal_total_fee_sat'],
            'max_extra_setup_for_strict_saving_WU': saving - 1,
            'net_saving_with_mined_setup_WU': saving - funding['weight_WU'],
            'net_saving_range_over_signature_length_envelope_WU': [saving - fixed - 73, saving - fixed - 9],
            'z3_strict_budget_counterexample': 'unsat', 'z3_mined_setup_witness': 'sat',
            'z3_positive_saving_in_length_envelope': str(positive),
            'z3_nonpositive_saving_in_length_envelope': str(nonpositive)}


def archive(rows, funding):
    original = DRAFT.read_bytes()
    if MARKER.encode() in original:
        return 'entry already present'
    lines = [MARKER, '== Funding a witness-backed reserve ladder',
             'Turn 872 compared two publications from funded sponsor outputs. This replay charges the packed layout one additional funding transaction and assumes the separate chain already has its funding. A sponsor that already holds the packed funding output pays only the publication weight.',
             f"The additional transaction mined on Bitcoin Core regtest used {funding['weight_WU']:,} WU. It spent one native P2WPKH input, created one P2WSH output and returned P2WPKH change. The funding fixture used a single-key witness script. Its 32-byte script hash gives the funding output the same serialized width as the ladder funding output."]
    for row in rows:
        margin = row['net_saving_with_mined_setup_WU']
        outcome = (f'saves {margin:,} WU' if margin > 0 else f'costs {abs(margin):,} additional WU' if margin < 0 else 'has the same weight')
        lines.append(f"For {row['rungs']} rungs the replay measured {row['packed_publication_WU']:,} WU packed and {row['chain_publication_WU']:,} WU in the chain. With the extra funding transaction, the packed layout {outcome}. The largest additional setup weight that preserves a strict saving on these publications is {row['max_extra_setup_for_strict_saving_WU']:,} WU.")
    lines.append('Fresh signatures can change the observed weights. These measurements cover sponsor publication and the specified funding transaction. Recovery validation and independent protocol review remain open.')
    candidate = original + ('\n\n' + '\n\n'.join(lines) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
        stage = Path(handle.name)
    try:
        stage.write_bytes(candidate)
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(stage), str(Path(tmp) / 'private.pdf')], check=True)
        require(DRAFT.read_bytes() == original, 'Draft changed during compilation. Retry with current text.')
        shutil.copymode(DRAFT, stage)
        os.replace(stage, DRAFT)
    finally:
        stage.unlink(missing_ok=True)
    return 'updated after private compile'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        publications, hashes = replay(work)
        funding = measure_funding(work / 'node')
    rows = [funding_budget(publications[n], funding) for n in sorted(publications)]
    print(json.dumps({'schema': 'sitoshi/0412-sponsor-funding-weight/1', 'result': 'PASS',
                      'funding': funding, 'rows': rows, 'replay_sha256': hashes,
                      'archive': archive(rows, funding) if args.archive else 'replay only',
                      'verify_cmd': VERIFY, 'scope': 'One additional setup paid only by the packed layout. The mined funding output matches P2WSH scriptPubKey width. Publication weights come from the original regtest. The DER length envelope is conservative and holds the replayed publications fixed. A complete recovery spend and network propagation are outside this measurement.'}, sort_keys=True))


if __name__ == '__main__':
    main()
