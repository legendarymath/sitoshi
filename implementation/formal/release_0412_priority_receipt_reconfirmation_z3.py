"""Verify the active-chain height component of HP-1 with fixed transaction bytes."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile

import z3

ROOT = Path(__file__).resolve().parents[2]


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def query(label, constraints, expected):
    solver = z3.Solver()
    solver.add(*constraints)
    observed = solver.check()
    require(observed == expected, f'{label}: expected {expected}, got {observed}')
    return str(observed)


def formal_checks():
    fork, a, b, new_a, new_b = z3.Ints('fork a b new_a new_b')
    base = [fork >= 0, a >= 1, b > a]
    # A retained block keeps its height. Each displaced transaction is assumed
    # to reconfirm somewhere above the common ancestor, possibly in the same block.
    transitions = [z3.If(old <= fork, new == old, new > fork)
                   for old, new in ((a, new_a), (b, new_b))]
    history = base + transitions
    age, shift = z3.Ints('age shift')
    shifted = age - shift
    # Hold the evaluation height fixed. A positive shift means later confirmation.
    eligible = z3.And(shifted >= 144, shifted <= 2016)
    slack = z3.And(shift >= age - 2016, shift <= age - 144)
    return {
        'retained_earlier_commitment_loses_strict_priority': query('retained earlier', history + [a <= fork, new_a >= new_b], z3.unsat),
        'both_displaced_can_reverse': query('reverse', history + [a > fork, new_a > new_b], z3.sat),
        'both_displaced_can_tie': query('tie', history + [a > fork, new_a == new_b], z3.sat),
        'both_displaced_can_preserve_order': query('preserve', history + [a > fork, new_a < new_b], z3.sat),
        'migration_age_slack_counterexample': query('CR-R4 age interval', [age >= 0, shifted >= 0, eligible != slack], z3.unsat),
    }


class Node:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.options = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        self.process = None

    def __enter__(self):
        self.process = subprocess.Popen(['bitcoind', *self.options, '-listen=0', '-dnsseed=0', '-discover=0', '-listenonion=0', '-printtoconsole=0', '-fallbackfee=0.0002'], stdout=subprocess.DEVNULL)
        try:
            self.call('getblockchaininfo', wait=True)
        except BaseException:
            self.__exit__(None, None, None)
            raise
        return self

    def __exit__(self, *_):
        if self.process.poll() is None:
            try:
                self.call('stop')
            except (RuntimeError, subprocess.TimeoutExpired):
                self.process.terminate()
            try:
                self.process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait()

    def rpc(self, method, *args, wallet=False, wait=False):
        command = ['bitcoin-cli', *self.options]
        if wallet:
            command.append('-rpcwallet=priority')
        if wait:
            command.extend(['-rpcwait', '-rpcwaittimeout=25'])
        command.append(method)
        command.extend(x if isinstance(x, str) else json.dumps(x) for x in args)
        return subprocess.run(command, text=True, capture_output=True, timeout=45)

    def call(self, method, *args, **kwargs):
        proc = self.rpc(method, *args, **kwargs)
        require(proc.returncode == 0, f'{method}: {proc.stderr.strip()}')
        result = proc.stdout.strip()
        return json.loads(result) if result.startswith(('[', '{')) else result


def commitments(node, address):
    node.call('generatetoaddress', 103, address)
    coins = [coin for coin in node.call('listunspent', 101, wallet=True) if coin['amount'] == 50 and coin['spendable']]
    require(len(coins) >= 2, 'need two distinct mature regtest coinbases')
    txs = {}
    for label, coin in zip(('A', 'B'), coins):
        marker = hashlib.sha256(('0412-priority-fixture-' + label).encode()).hexdigest()
        inputs = [{'txid': coin['txid'], 'vout': coin['vout']}]
        outputs = [{'data': marker}, {address: 49.9999}]
        unsigned = node.call('createrawtransaction', inputs, outputs)
        signed = node.call('signrawtransactionwithwallet', unsigned, wallet=True)
        require(signed['complete'], f'incomplete signature for {label}')
        decoded = node.call('decoderawtransaction', signed['hex'])
        txs[label] = (signed['hex'], decoded['txid'])
    require(txs['A'][1] != txs['B'][1], 'fixture needs distinct transaction IDs')
    return txs


def mine_history(node, txs, groups):
    receipts = {}
    blocks = []
    for labels in groups:
        address = node.call('getnewaddress', wallet=True)
        block = node.call('generateblock', address, [txs[label][0] for label in labels])['hash']
        blocks.append(block)
        header = node.call('getblockheader', block)
        for label in labels:
            txid = txs[label][1]
            proof = node.call('gettxoutproof', [txid], block)
            require(node.call('verifytxoutproof', proof) == [txid], f'fresh proof failed for {label}')
            receipts[label] = {'block': block, 'height': header['height'], 'proof': proof}
    return blocks[0], receipts


def check_obsolete(node, old):
    for label, receipt in old.items():
        header = node.call('getblockheader', receipt['block'])
        require(header['confirmations'] == -1, 'receipt block still active')
        result = node.rpc('verifytxoutproof', receipt['proof'])
        require(result.returncode != 0 and 'block not found in chain' in result.stderr.lower(), f'{label}: unexpected obsolete-proof response: {result.stdout} {result.stderr}')


def replay(datadir):
    with Node(datadir) as node:
        version = node.call('getnetworkinfo')['subversion']
        node.call('createwallet', 'priority')
        txs = commitments(node, node.call('getnewaddress', wallet=True))
        base = node.call('getbestblockhash')
        histories = []
        previous = []
        rejected = 0
        for name, groups, order in [('A first', ['A', 'B'], -1), ('B first', ['B', 'A'], 1), ('same height', ['AB'], 0)]:
            first, fresh = mine_history(node, txs, groups)
            a, b = (fresh[label]['height'] for label in ('A', 'B'))
            require((a > b) - (a < b) == order, f'unexpected heights in {name}')
            for old in previous:
                check_obsolete(node, old)
                rejected += len(old)
            histories.append({'history': name, 'A_height': a, 'B_height': b})
            previous.append(fresh)
            if order:
                node.call('invalidateblock', first)
                require(node.call('getbestblockhash') == base, 'failed to return to common ancestor')
        return {'core': version, 'txids': {k: v[1] for k, v in txs.items()}, 'histories': histories, 'fresh_proofs': sum(map(len, previous)), 'obsolete_proof_checks': rejected, 'distinct_obsolete_proofs': sum(map(len, previous[:-1]))}


def update_archive(regtest):
    draft = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    original = draft.read_bytes()
    marker = '// release-0412-reconfirmation-height-v1'
    rows = ', '.join(f"({r['A_height']}, {r['B_height']})" for r in regtest['histories'])
    section = f'''{marker}
== Reserve priority after reconfirmation

Bitcoin Core {regtest['core']} mined the same two signed marker transactions on three regtest branches. Their confirmation heights, in commitment order A and B, were {rows}. Core authenticated all {regtest['fresh_proofs']} fresh proofs. It rejected {regtest['distinct_obsolete_proofs']} distinct proofs from displaced blocks across {regtest['obsolete_proof_checks']} replay checks.

A wallet using SIT-BIP-0412 HP-1 must authenticate the current confirming block for each commitment before comparing heights. If both transactions reconfirm, Z3 proves that an earlier commitment retained below or at the common ancestor keeps strict priority. If both leave the chain, the replacement branch can preserve, reverse or tie their heights. Equal heights supply no strict priority. This fixture tests inclusion and ordering. Owner authorization, equal-height policy and timely challenge inclusion remain under review.

For the CR-R4 age check, let $a$ be the original age in blocks and $d$ the shift in confirmation height at a fixed evaluation height. Z3 checked that the new age lies in the inclusive 144 through 2,016 window exactly when $a - 2016 <= d <= a - 144$.
'''
    payload = section.encode('utf-8')
    if marker.encode() in original:
        require(payload in original, 'existing archive section differs from verified replay')
        return 'already recorded'
    with tempfile.TemporaryDirectory(dir=draft.parent) as scratch:
        # Keep the candidate beside the draft so relative imports resolve identically.
        with tempfile.NamedTemporaryFile(dir=draft.parent, suffix='.typ', delete=False) as stream:
            candidate = Path(stream.name)
        try:
            candidate.write_bytes(original + b'\n\n' + payload)
            shutil.copymode(draft, candidate)
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(scratch) / 'preview.pdf')], check=True, timeout=90)
            require(draft.read_bytes() == original, 'archive changed during typesetting')
            os.replace(candidate, draft)
        finally:
            candidate.unlink(missing_ok=True)
    return 'recorded and typeset'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--update-archive', action='store_true')
    args = parser.parse_args()
    checks = formal_checks()
    with tempfile.TemporaryDirectory(prefix='release-0412-') as datadir:
        result = replay(datadir)
    result['z3'] = checks
    result['archive'] = update_archive(result) if args.update_archive else 'read-only replay'
    result['check'] = 'active-chain receipt and height rules'
    result['status'] = 'PASS'
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
