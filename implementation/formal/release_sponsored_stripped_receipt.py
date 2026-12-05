import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
BEGIN = '// BEGIN editor: sponsored stripped receipt'
END = '// END editor: sponsored stripped receipt'
VERIFY = 'python3 implementation/formal/release_sponsored_stripped_receipt.py --stage-draft'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hash256_display(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()[::-1].hex()


def archive_bound(raw_size, weight, proof_size, expected):
    stripped, witness = z3.Ints('stripped witness')
    solver = z3.Solver()
    solver.add(stripped > 0, witness > 0, raw_size == stripped + witness,
               weight == 4 * stripped + witness)
    require(solver.check() == z3.sat, 'inconsistent transaction size and weight')
    solver.add(stripped + proof_size != expected)
    require(solver.check() == z3.unsat, 'receipt length differs from expected')
    return expected


def node_test(directory):
    with socket.socket() as listener:
        listener.bind(('127.0.0.1', 0))
        port = listener.getsockname()[1]
    flags = ['-regtest', '-datadir=' + str(directory), '-rpcport=' + str(port)]
    node = subprocess.Popen(['bitcoind', *flags, '-listen=0', '-connect=0', '-dnsseed=0',
                             '-printtoconsole=0', '-server=1', '-fallbackfee=0.00002'])

    def rpc(method, *args, wallet=None):
        command = ['bitcoin-cli', *flags, '-rpcwait', '-rpcwaittimeout=45']
        if wallet is not None:
            command.append('-rpcwallet=' + wallet)
        command.append(method)
        command.extend(x if isinstance(x, str) else json.dumps(x) for x in args)
        result = subprocess.run(command, check=True, capture_output=True, text=True,
                                timeout=65).stdout.strip()
        if result.startswith(('{', '[')):
            return json.loads(result)
        return result

    def verifies(body, proof, digest):
        raw = bytes.fromhex(body)
        txid = hash256_display(raw)
        tx = rpc('decoderawtransaction', body, False)
        scripts = [out['scriptPubKey']['hex'] for out in tx['vout']]
        return (tx['txid'] == txid and scripts.count('6a20' + digest) == 1
                and rpc('verifytxoutproof', proof) == [txid])

    try:
        rpc('getblockcount')
        version = rpc('getnetworkinfo')['subversion']
        rpc('createwallet', 'sponsor')
        rpc('createwallet', 'owner')
        miner = rpc('getnewaddress', '', 'bech32', wallet='sponsor')
        marker = rpc('getnewaddress', '', 'bech32', wallet='owner')
        rpc('generatetoaddress', 105, miner)
        coins = rpc('listunspent', 101, wallet='sponsor')
        require(len(coins) >= 2, 'need two independent mature fee coins')
        digest = hashlib.sha256(b'Sitoshi public receipt framing fixture').hexdigest()
        records = {}
        rows = {}
        for index, name in enumerate(('plain', 'marked')):
            coin = coins[index]
            outputs = [{'data': digest}]
            if name == 'marked':
                outputs.append({marker: '0.00001000'})
            template = rpc('createrawtransaction', [{'txid': coin['txid'], 'vout': coin['vout']}], outputs)
            funded = rpc('fundrawtransaction', template, {'add_inputs': False, 'change_type': 'bech32m', 'fee_rate': 2}, wallet='sponsor')['hex']
            signed = rpc('signrawtransactionwithwallet', funded, wallet='sponsor')
            require(signed['complete'], 'incomplete funding signature')
            full = signed['hex']
            txid = rpc('sendrawtransaction', full)
            block = rpc('generatetoaddress', 1, miner)[0]
            proof = rpc('gettxoutproof', [txid], block)
            tx = rpc('decoderawtransaction', full)
            require(len(tx['vin']) == 1 and len(tx['vin'][0]['txinwitness']) == 2, 'P2WPKH funding witness required')
            require(hash256_display(bytes.fromhex(funded)) == txid == tx['txid'], 'stripped transaction mismatch')
            require(hash256_display(bytes.fromhex(full)) == tx['hash'] != txid, 'witness identity mismatch')
            proof_bytes = len(bytes.fromhex(proof))
            stripped = len(bytes.fromhex(funded))
            require(tx['size'] == len(bytes.fromhex(full)), 'Core raw size mismatch')
            expected = {'plain': 288, 'marked': 319}[name]
            require(stripped + proof_bytes == expected and proof_bytes == 151, 'Turn 833 receipt framing changed')
            archive_bound(tx['size'], tx['weight'], proof_bytes, expected)
            records[name] = (funded, proof)
            rows[name] = {'stripped_B': stripped, 'proof_B': proof_bytes, 'receipt_B': expected,
                          'full_transaction_B': tx['size'], 'witness_bytes_omitted': tx['size'] - stripped,
                          'weight_WU': tx['weight']}
        for name, other in [('plain', 'marked'), ('marked', 'plain')]:
            body, proof = records[name]
            require(verifies(body, proof, digest), name + ' receipt failed')
            require(not verifies(body, proof, '00' * 32), name + ' accepted a different digest')
            require(not verifies(body, records[other][1], digest), name + ' accepted a different transaction proof')
        return version, rows
    finally:
        if node.poll() is None:
            node.terminate()
            try:
                node.wait(timeout=30)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()


def stage(rows):
    original = DRAFT.read_bytes()
    text = original.decode('utf-8')
    section = f'''{BEGIN}
== What a sponsored commitment receipt establishes

A wallet can keep the stripped sponsor transaction and its transaction inclusion proof. In the paired regtest, Bitcoin Core verified both receipts against its active chain. The plain receipt used {rows['plain']['stripped_B']} bytes of transaction data and {rows['plain']['proof_B']} bytes of proof. The receipt with a 1,000 sat owner output used {rows['marked']['stripped_B']} and {rows['marked']['proof_B']} bytes respectively. Both checks rejected an exchanged proof and a changed commitment digest. These sizes cover the two serialized records. To open the commitment, the owner also needs the signed migration transfer and salt. Evidence of the exact mined funding witness requires additional data. SIT-BIP-0102 wallets still need their exact signed-child journal for unrelayed transactions.

Turn 837 also recovered the matching sponsor transaction with a saved 34-byte change script. The filter search fetched 1,355 bytes of candidate blocks across a 20-block interval. A full scan read 6,028 bytes. Recovery used the commitment digest to identify the transaction within the candidates. These figures depend on the blocks and change script in that run.

== Limits of recovery and signer evidence

Turn 832 measured 11,012,643 bytes for a proof of knowledge of the compressed public key behind a dormant P2WPKH output. In Turn 836 an account xpub holder could supply that preimage for all 42 fixture deposits using ordinary public derivation. Proofs for both payment destinations verified. Knowledge of this preimage is insufficient to authorize recovery. CR-R4 retains its previously enrolled scope.

Turn 835 measured host signing with stack and heap tracking in separate runs. Falcon-padded-512 touched 49,504 stack bytes in the untracked run, requested at most 224 live heap bytes under tracking, and had a median signing time of 0.210753 ms with tracking disabled. The corresponding figures were 54,008 bytes, 832 bytes and 0.0642505 ms for ML-DSA-44, and 9,028 bytes, zero allocator-visible live bytes and 429.015954 ms for pure SLH-DSA-SHA2-128s. Physical-signer memory, latency and leakage, and FN-DSA conformance remain open.
{END}'''
    if BEGIN in text or END in text:
        require(text.count(BEGIN) == text.count(END) == 1, 'ambiguous archive section')
        start = text.index(BEGIN)
        stop = text.index(END, start) + len(END)
        updated = text[:start] + section + text[stop:]
    else:
        updated = text.rstrip() + '\n\n' + section + '\n'
    with tempfile.TemporaryDirectory() as tmp, tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as candidate:
        path = Path(candidate.name)
        try:
            candidate.write(updated.encode('utf-8'))
            candidate.close()
            pdf = Path(tmp) / 'draft.pdf'
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], check=True)
            require(pdf.read_bytes().startswith(b'%PDF-'), 'draft compile produced no PDF')
            require(DRAFT.read_bytes() == original, 'archival draft changed during verification')
            if updated != text:
                shutil.copymode(DRAFT, path)
                os.replace(path, DRAFT)
        finally:
            path.unlink(missing_ok=True)
    return hashlib.sha256(DRAFT.read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--stage-draft', action='store_true')
    args = parser.parse_args()
    historical = {'plain': archive_bound(205, 616, 151, 288), 'marked': archive_bound(236, 740, 151, 319)}
    with tempfile.TemporaryDirectory() as tmp:
        version, rows = node_test(Path(tmp))
    retention = subprocess.run([sys.executable, str(ROOT / 'implementation/formal/release_confirmation_depth_retention_z3.py')], cwd=ROOT, capture_output=True, text=True, check=True)
    reports = [json.loads(line) for line in retention.stdout.splitlines() if line.lstrip().startswith('{') and line.rstrip().endswith('}')]
    require(any(report.get('result') == 'PASS' for report in reports), 'missing SIT-BIP-0102 retention receipt')
    draft_hash = stage(rows) if args.stage_draft else None
    print(json.dumps({'result': 'PASS', 'bitcoin_core': version, 'turn833_receipt_B': historical,
                      'fresh_receipts': rows, 'sit_bip_0102_retention_replay': 'PASS',
                      'draft_sha256': draft_hash, 'verify_cmd': VERIFY,
                      'scope': 'Active-chain txid inclusion and exact digest output. The fixture uses an opaque digest. Salt backup, reveal safety, signatures in the funding witness and enforcement of a migration rule require separate evidence.'}, sort_keys=True))


if __name__ == '__main__':
    main()
