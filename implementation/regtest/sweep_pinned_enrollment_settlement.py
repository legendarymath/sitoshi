"""Replay Turn 440 with signer-owned enrollment state and Core's confirmed prevouts.

Independent wallet-policy implementation. Pin, checkpoint and approval domains are
fixture-specific. Run from the repository root with the RunPod liboqs virtualenv.
"""
import base64
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from dataclasses import dataclass, replace
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen

import oqs


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_pinned_enrollment_settlement.json'
ALGORITHM = 'ML-DSA-44'
RULE = 'prefix-floor/v1'
CAP = 10280


def check(ok, message):
    if not ok:
        raise AssertionError(message)


class Refused(ValueError):
    pass


def need(ok, reason):
    if not ok:
        raise Refused(reason)


def sha(data):
    return hashlib.sha256(data).digest()


def canonical(value):
    return json.dumps(value, separators=(',', ':'), sort_keys=True).encode('ascii')


def u64(n):
    return struct.pack('<Q', n)


def short(n):
    check(0 <= n < 253, 'fixture exceeds single-byte CompactSize range')
    return bytes([n])


def txout(output):
    amount, script = output
    return u64(amount) + short(len(script)) + script


@dataclass(frozen=True)
class Tx:
    inputs: tuple
    outputs: tuple
    version: int = 2
    locktime: int = 0

    def raw(self):
        fields = [struct.pack('<i', self.version), short(len(self.inputs))]
        for txid, index, script, sequence in self.inputs:
            fields.extend((bytes.fromhex(txid)[::-1], struct.pack('<I', index), short(len(script)), script, struct.pack('<I', sequence)))
        fields.extend((short(len(self.outputs)), b''.join(map(txout, self.outputs)), struct.pack('<I', self.locktime)))
        return b''.join(fields)

    @property
    def txid(self):
        return sha(sha(self.raw()))[::-1].hex()

    def refs(self):
        return tuple((i[0], i[1]) for i in self.inputs)


def spend(refs, outputs):
    return Tx(tuple((txid, index, b'', 0xfffffffd) for txid, index in refs), tuple(outputs))


def core_output(row):
    amount = row['value'] * Decimal(100000000)
    check(amount == int(amount), 'sub-satoshi Core amount')
    return int(amount), bytes.fromhex(row['scriptPubKey']['hex'])


def from_core(row):
    inputs = []
    for vin in row['vin']:
        if 'coinbase' in vin:
            inputs.append(('00' * 32, 0xffffffff, bytes.fromhex(vin['coinbase']), vin['sequence']))
        else:
            inputs.append((vin['txid'], vin['vout'], bytes.fromhex(vin['scriptSig']['hex']), vin['sequence']))
    tx = Tx(tuple(inputs), tuple(map(core_output, row['vout'])), row['version'], row['locktime'])
    check(tx.txid == row['txid'], 'stripped transaction differs from Core')
    return tx


def resolve(ref, parents):
    parent = parents.get(ref[0])
    need(parent is not None and parent.txid == ref[0], 'missing or mismatched funding transaction')
    need(0 <= ref[1] < len(parent.outputs), 'prevout index')
    return parent.outputs[ref[1]]


@dataclass(frozen=True)
class Pin:
    root: tuple
    amount: int
    root_script: str
    cap: int
    change: tuple
    public_key: str
    rule: str = RULE

    def digest(self):
        return sha(b'Sitoshi/regtest/pin/v1\x00' + canonical(vars(self)))


def enroll(image, pin, parents, public_key):
    # Called at trusted enrollment. All subsequent host requests must match this record.
    records = json.loads(image)
    need(pin.rule == RULE and pin.public_key == public_key.hex(), 'enrollment policy')
    need(0 < pin.cap <= pin.amount and pin.change and len(set(pin.change)) == len(pin.change), 'enrollment terms')
    amount, script = resolve(pin.root, parents)
    need((amount, script.hex()) == (pin.amount, pin.root_script), 'root output')
    roots = {tuple(record['root']) for record in records}
    protected = {h for record in records for h in record['change_hashes']}
    need(pin.root not in roots, 'already enrolled')
    for ref in parents[pin.root[0]].refs():
        _, source_script = resolve(ref, parents)
        need(ref not in roots and sha(source_script).hex() not in protected, 'enrolled lineage')
    records.append({'digest': pin.digest().hex(), 'root': pin.root, 'change_hashes': [sha(bytes.fromhex(s)).hex() for s in pin.change]})
    return canonical(records)


def checkpoint_msg(pin, parent, carry):
    return sha(b'Sitoshi/regtest/checkpoint/v1\x00' + pin.digest() + bytes.fromhex(parent.txid) + u64(carry))


def approval_msg(pin, tx, prevouts):
    return sha(b'Sitoshi/regtest/approval/v1\x00' + pin.digest() + tx.raw() + b''.join(map(txout, prevouts)))


def share(pin, parent, index, carry):
    eligible = [(i, value) for i, (value, script) in enumerate(parent.outputs) if script.hex() in pin.change]
    need(any(i == index for i, _ in eligible), 'ineligible output')
    total = sum(value for _, value in eligible)
    need(total > 0, 'empty change value')
    before = sum(value for i, value in eligible if i < index)
    after = before + parent.outputs[index][0]
    return carry * after // total - carry * before // total


def authorize(image, pin, tx, parents, receipts, signer, verifier, public_key, calls):
    # Reload the independently held image for every request, including root spends.
    need(pin.digest().hex() in {r['digest'] for r in json.loads(image)}, 'enrollment pin')
    refs = tx.refs()
    need(refs and len(set(refs)) == len(refs), 'missing or repeated input')
    prevouts = tuple(resolve(ref, parents) for ref in refs)
    budget = 0
    for ref, (amount, script) in zip(refs, prevouts):
        if ref == pin.root:
            need((amount, script.hex()) == (pin.amount, pin.root_script), 'root output')
            budget += pin.cap
            continue
        receipt = receipts.get(ref[0], b'')
        need(len(receipt) == 2428, 'missing checkpoint')
        carry = int.from_bytes(receipt[:8], 'little')
        parent = parents[ref[0]]
        need(carry <= pin.cap and verifier.verify(checkpoint_msg(pin, parent, carry), receipt[8:], public_key), 'checkpoint authentication')
        budget += share(pin, parent, ref[1], carry)
    fee = sum(v for v, _ in prevouts) - sum(v for v, _ in tx.outputs)
    need(0 <= fee <= budget <= pin.cap, 'fee budget')
    remaining = budget - fee
    msg = approval_msg(pin, tx, prevouts)
    calls['pq_sign'] += 1
    approval = signer.sign(msg)
    check(verifier.verify(msg, approval, public_key), 'spend signature self-check')
    receipt = b''
    if any(script.hex() in pin.change for _, script in tx.outputs):
        msg = checkpoint_msg(pin, tx, remaining)
        calls['pq_sign'] += 1
        receipt = u64(remaining) + signer.sign(msg)
        check(len(receipt) == 2428 and verifier.verify(msg, receipt[8:], public_key), 'checkpoint self-check')
    return fee, remaining, approval, receipt


class Core:
    def __init__(self, directory, port):
        self.cookie = Path(directory) / 'regtest/.cookie'
        self.url = f'http://127.0.0.1:{port}'

    def rpc(self, method, *params, wallet=False):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        url = self.url + ('/wallet/settlement' if wallet else '/')
        request = Request(url, data=canonical({'jsonrpc': '1.0', 'id': 'settlement', 'method': method, 'params': params}), headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
        try:
            with urlopen(request, timeout=30) as response:
                reply = json.loads(response.read(), parse_float=Decimal)
        except HTTPError as error:
            raise RuntimeError(f'{method} HTTP {error.code}: {error.read().decode()[:400]}') from error
        if reply['error']:
            raise RuntimeError(f'{method}: {reply["error"]}')
        return reply['result']

    def address(self):
        address = self.rpc('getnewaddress', '', 'bech32m', wallet=True)
        info = self.rpc('getaddressinfo', address, wallet=True)
        return address, bytes.fromhex(info['scriptPubKey'])

    def submit(self, tx):
        result = self.rpc('signrawtransactionwithwallet', tx.raw().hex(), wallet=True)
        check(result['complete'], 'incomplete Core signatures')
        check(self.rpc('sendrawtransaction', result['hex']) == tx.txid, 'broadcast txid')


def refused(results, label, reason, action, calls):
    before = dict(calls)
    try:
        action()
    except Refused as err:
        check(str(err) == reason and calls == before, f'{label}: unexpected refusal or signing call')
        results[label] = str(err)
        return
    raise AssertionError(f'{label} accepted')


def run(core, signer, verifier):
    public_key = signer.generate_keypair()
    core.rpc('createwallet', 'settlement')
    miner, miner_script = core.address()
    root_script, fresh_script, left, right, merchant = [core.address()[1] for _ in range(5)]
    blocks = core.rpc('generatetoaddress', 101, miner)
    coinbase = from_core(core.rpc('getblock', blocks[0], 2)['tx'][0])
    index = next(i for i, (_, s) in enumerate(coinbase.outputs) if s == miner_script)
    value = coinbase.outputs[index][0]
    funding = spend([(coinbase.txid, index)], [(1000000, root_script), (1000000, fresh_script), (value - 2003000, miner_script)])
    core.submit(funding)
    funding_block = core.rpc('generatetoaddress', 1, miner)[0]
    funding_rows = {t['txid']: t for t in core.rpc('getblock', funding_block, 2)['tx']}
    parents = {coinbase.txid: coinbase, funding.txid: from_core(funding_rows[funding.txid])}
    pin = Pin((funding.txid, 0), 1000000, root_script.hex(), CAP, (left.hex(), right.hex()), public_key.hex())
    image = enroll(b'[]', pin, parents, public_key)
    fresh = replace(pin, root=(funding.txid, 1), root_script=fresh_script.hex(), change=(fresh_script.hex(),))
    image = enroll(image, fresh, parents, public_key)
    check(len(json.loads(image)) == 2, 'independent enrollment')
    receipts, decisions, results, rows = {}, {}, {}, []
    calls = {'pq_sign': 0, 'wallet_sign': 0}

    def request(p, tx, evidence=None):
        record = authorize(image, p, tx, parents, receipts if evidence is None else evidence, signer, verifier, public_key, calls)
        calls['wallet_sign'] += 1
        core.submit(tx)
        decisions[tx.txid] = record

    def mine(group):
        block = core.rpc('generatetoaddress', 1, miner)[0]
        decoded = core.rpc('getblock', block, 3)
        mined = {t['txid']: t for t in decoded['tx'] if 'coinbase' not in t['vin'][0]}
        check(set(mined) == {tx.txid for _, tx in group}, 'unexpected block contents')
        for name, tx in group:
            row = mined[tx.txid]
            observed = from_core(row)
            check(observed.raw() == tx.raw(), 'confirmed transaction bytes')
            prevouts = tuple(core_output(vin['prevout']) for vin in row['vin'])
            actual_fee = sum(v for v, _ in prevouts) - sum(v for v, _ in observed.outputs)
            reviewed_fee, carry, approval, receipt = decisions[tx.txid]
            check(reviewed_fee == actual_fee, 'confirmed fee differs from review')
            check(verifier.verify(approval_msg(pin, observed, prevouts), approval, public_key), 'confirmed prevout approval')
            witnesses = [[len(bytes.fromhex(item)) for item in vin['txinwitness']] for vin in row['vin']]
            check(witnesses == [[64]] * len(tx.inputs), 'unexpected Core witness')
            parents[tx.txid] = observed
            if receipt:
                receipts[tx.txid] = receipt
            rows.append({'stage': name, 'txid': tx.txid, 'height': decoded['height'], 'reviewed_fee_sat': reviewed_fee, 'mined_fee_sat': actual_fee, 'remaining_sat': carry, 'checkpoint_bytes': len(receipt), 'approval_bytes': len(approval), 'weight_wu': row['weight'], 'witness_item_bytes': witnesses})

    split = spend([pin.root], [(300000, left), (600000, right), (98000, merchant)])
    for label, changed in [('cap', replace(pin, cap=CAP + 1)), ('root_amount', replace(pin, amount=pin.amount - 1)), ('share_rule', replace(pin, rule='other')), ('change_set', replace(pin, change=(left.hex(),)))]:
        refused(results, 'host_' + label, 'enrollment pin', lambda: request(changed, split), calls)
    request(pin, split)
    mine([('split', split)])

    def try_successor(tx):
        amount, script = tx.outputs[0]
        successor = replace(pin, root=(tx.txid, 0), amount=amount, root_script=script.hex())
        return enroll(image, successor, parents, public_key)

    refused(results, 'split_output_enrollment', 'enrolled lineage', lambda: try_successor(split), calls)
    a = spend([(split.txid, 0)], [(298840, left)])
    b = spend([(split.txid, 1)], [(597480, right)])
    request(pin, a)
    request(pin, b)
    mine([('first_sibling', a), ('second_sibling', b)])
    join_refs = [(a.txid, 0), (b.txid, 0)]
    join_value = a.outputs[0][0] + b.outputs[0][0]
    join = spend(join_refs, [(join_value - 3000, left)])
    refused(results, 'join_one_over', 'fee budget', lambda: request(pin, spend(join_refs, [(join_value - 4601, left)])), calls)
    refused(results, 'missing_sibling_receipt', 'missing checkpoint', lambda: request(pin, join, {a.txid: receipts[a.txid]}), calls)
    request(pin, join)
    mine([('join', join)])
    refused(results, 'join_output_enrollment', 'enrolled lineage', lambda: try_successor(join), calls)
    def final(fee):
        return spend([(join.txid, 0)], [(join.outputs[0][0] - fee, merchant)])
    refused(results, 'final_one_over', 'fee budget', lambda: request(pin, final(1601)), calls)
    last = final(1600)
    request(pin, last)
    mine([('final', last)])
    check([r['mined_fee_sat'] for r in rows] == [2000, 1160, 2520, 3000, 1600], 'Turn 440 fee schedule')
    check([r['remaining_sat'] for r in rows] == [8280, 1600, 3000, 1600, 0], 'Turn 440 carries')
    total = sum(r['mined_fee_sat'] for r in rows)
    check(total == CAP and calls == {'pq_sign': 9, 'wallet_sign': 5}, 'total or signing call count')
    return {'schema': 'sitoshi/regtest/pinned-enrollment-settlement/1', 'core_version': core.rpc('getnetworkinfo')['version'], 'source_sha256': sha(Path(__file__).read_bytes()).hex(), 'confirmed_spends': rows, 'mined_history_fee_sat': total, 'enrollments_accepted': len(json.loads(image)), 'refusals': results, 'signing_calls_for_refused_requests': {'pq_sign': 0, 'wallet_sign': 0}, 'signing_calls_for_approved_sweeps': calls, 'scope': 'Independent R4 policy replay with authenticated stripped parents, an out-of-band trusted enrollment image, one persistent software ML-DSA key and one Core descriptor wallet. Core enforces Taproot. The wallet verifies detached PQ approvals. Fixture-specific digests, an exactly divisible split and ordinary host memory limit the result. Draft byte interoperability, 0102 opening validation, rollback resistance and hardware custody remain untested.'}


def main():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        binary = next((str(path) for base in (Path('/workspace/sitoshi'), Path('/workspace'), Path('/opt')) for pattern in ('bin/bitcoind', 'bitcoin*/bin/bitcoind') for path in base.glob(pattern) if path.is_file()), None)
    check(binary, 'bitcoind unavailable; set BITCOIND to the installed executable')
    with tempfile.TemporaryDirectory(prefix='sitoshi-pinned-settlement-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        core = Core(directory, port)
        proc = subprocess.Popen([binary, '-regtest', f'-datadir={directory}', f'-rpcport={port}', '-server=1', '-listen=0', '-connect=0', '-discover=0', '-printtoconsole=0'])
        try:
            deadline = time.monotonic() + 60
            while True:
                check(proc.poll() is None, 'isolated bitcoind exited during startup')
                try:
                    chain = core.rpc('getblockchaininfo')['chain']
                    break
                except (OSError, URLError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.15)
            check(chain == 'regtest', 'unexpected chain')
            with oqs.Signature(ALGORITHM) as signer, oqs.Signature(ALGORITHM) as verifier:
                result = run(core, signer, verifier)
        finally:
            if proc.poll() is None:
                proc.terminate()
                try:
                    proc.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    proc.kill()
                    proc.wait()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        json.dump(result, out, indent=2, sort_keys=True)
        out.write('\n')
        temporary = Path(out.name)
    try:
        check(json.loads(temporary.read_bytes()) == result, 'dataset round trip')
        os.replace(temporary, DATASET)
    finally:
        temporary.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'sha256': sha(DATASET.read_bytes()).hex(), 'mined_fee_sat': result['mined_history_fee_sat'], 'stages': [r['stage'] for r in result['confirmed_spends']], 'refusals': result['refusals'], 'signing_calls': result['signing_calls_for_approved_sweeps']}, sort_keys=True))


if __name__ == '__main__':
    main()
