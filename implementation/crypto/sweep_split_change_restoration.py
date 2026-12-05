"""Restore a fixed enrollment's fee allowance through multiple native Taproot change outputs.

The wallet pins the genesis hash, root prevout, root allowance and change script at enrollment.
A restored signer obtains all later amounts and allowances from txid-checked stripped parents.
This fixture supports a bounded transaction format and one immutable enrollment. The measured
spends use Core key-path signatures. ML-DSA authenticates detached wallet approvals.
"""
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path

import oqs


ALG = 'ML-DSA-44'
COIN = 100_000_000
CAP = 10_280
ROOT_VALUE = 5_000_000
SEQUENCE = 0xfffffffd
MAX_MONEY = 21_000_000 * COIN


def require(condition, message):
    if not condition:
        raise ValueError(message)


def hash256(data):
    return hashlib.sha256(hashlib.sha256(data).digest()).digest()


def txid(raw):
    return hash256(raw)[::-1].hex()


def encode(inputs, outputs):
    require(1 <= len(inputs) <= 32 and 1 <= len(outputs) <= 32, 'fixture dimensions')
    data = bytearray(struct.pack('<iB', 2, len(inputs)))
    for prev, index in inputs:
        data.extend(bytes.fromhex(prev)[::-1] + struct.pack('<IBI', index, 0, SEQUENCE))
    data.append(len(outputs))
    for amount, script in outputs:
        require(len(script) == 34 and script[:2] == b'\x51\x20', 'fixture output script')
        require(0 <= amount <= MAX_MONEY, 'output amount')
        data.extend(struct.pack('<QB', amount, 34) + script)
    data.extend(bytes(4))
    return bytes(data)


def decode(raw):
    require(isinstance(raw, bytes) and 10 <= len(raw) <= 4096, 'fixture length')
    offset = 0

    def take(n):
        nonlocal offset
        require(offset + n <= len(raw), 'truncated transaction')
        part = raw[offset:offset + n]
        offset += n
        return part

    def number(n):
        return int.from_bytes(take(n), 'little')

    require(number(4) == 2, 'fixture version')
    count = number(1)
    require(1 <= count <= 32, 'fixture input count')
    inputs = []
    for _ in range(count):
        inputs.append((take(32)[::-1].hex(), number(4)))
        require(number(1) == 0 and number(4) == SEQUENCE, 'fixture input encoding')
    require(len(set(inputs)) == len(inputs), 'duplicate input')
    count = number(1)
    require(1 <= count <= 32, 'fixture output count')
    outputs = []
    for _ in range(count):
        amount = number(8)
        require(number(1) == 34, 'fixture script length')
        outputs.append((amount, take(34)))
    require(number(4) == 0 and offset == len(raw), 'fixture end')
    require(encode(inputs, outputs) == raw and sum(v for v, _ in outputs) <= MAX_MONEY, 'fixture serialization')
    return inputs, outputs


def split_allowance(remaining, outputs, change):
    eligible = [i for i, (value, script) in enumerate(outputs) if script == change and value > 0]
    result = [0] * len(outputs)
    if not eligible:
        return result
    total = sum(outputs[i][0] for i in eligible)
    available = min(remaining, total)
    remainders = {}
    for i in eligible:
        result[i], remainders[i] = divmod(available * outputs[i][0], total)
    order = sorted(eligible, key=lambda i: (-remainders[i], i))
    for i in order[:available - sum(result)]:
        result[i] += 1
    require(sum(result) == available and all(a <= v for a, (v, _) in zip(result, outputs)), 'allocation invariant')
    return result


def pin(manifest):
    encoded = json.dumps(manifest, sort_keys=True, separators=(',', ':')).encode('ascii')
    return hashlib.sha256(b'Sitoshi/split-change/enrollment/v1\x00' + encoded).digest()


def review(manifest, trusted_pin, candidate, parents):
    require(pin(manifest) == trusted_pin, 'enrollment pin')
    root = (manifest['root_txid'], manifest['root_vout'])
    change = bytes.fromhex(manifest['change_script'])
    require(0 <= manifest['allowance'] <= manifest['amount'] <= MAX_MONEY, 'enrollment amount')
    memo = {}
    visited = set()

    def evaluate(raw, depth):
        require(depth <= 8, 'ancestry depth')
        inputs, outputs = decode(raw)
        value = budget = 0
        for prev, index in inputs:
            if (prev, index) == root:
                amount, allowance = manifest['amount'], manifest['allowance']
            else:
                if prev not in memo:
                    require(prev in parents, 'missing parent')
                    require(prev not in visited and len(visited) < 64, 'ancestry bound')
                    parent = parents[prev]
                    require(isinstance(parent, bytes) and len(parent) <= 4096 and txid(parent) == prev, 'parent txid')
                    visited.add(prev)
                    memo[prev] = evaluate(parent, depth + 1)[1]
                table = memo[prev]
                require(index < len(table) and table[index] is not None, 'ineligible prevout')
                amount, allowance = table[index]
            value += amount
            budget += allowance
        fee = value - sum(v for v, _ in outputs)
        require(value <= MAX_MONEY and 0 <= fee <= budget, 'fee outside allowance')
        shares = split_allowance(budget - fee, outputs, change)
        table = [(amount, shares[i]) if script == change else None for i, (amount, script) in enumerate(outputs)]
        return fee, table

    fee, table = evaluate(candidate, 0)
    return fee, table, sum(len(parents[key]) for key in visited)


def refused(reason, fn):
    try:
        fn()
    except ValueError as exc:
        require(str(exc) == reason, f'expected {reason}, got {exc}')
        return reason
    raise AssertionError(f'accepted case requiring {reason}')


def binary(name):
    path = shutil.which(name)
    if path:
        return path
    for folder in ('/workspace/sitoshi/bin', '/usr/local/bin', '/usr/bin'):
        path = Path(folder) / name
        if path.is_file() and os.access(path, os.X_OK):
            return str(path)
    raise RuntimeError(f'missing {name}')


def sats(value):
    scaled = Decimal(str(value)) * COIN
    require(scaled == scaled.to_integral_value(), 'fractional satoshi')
    return int(scaled)


def trial(rpc):
    rpc('createwallet', 'split-change')
    address = lambda: rpc('getnewaddress', '', 'bech32m')
    script = lambda addr: bytes.fromhex(rpc('getaddressinfo', addr)['scriptPubKey'])
    miner, deposit, change_addr, payee = [address() for _ in range(4)]
    change, payment = script(change_addr), script(payee)
    mine = lambda count: rpc('generatetoaddress', count, miner)
    mine(101)
    funding = rpc('sendtoaddress', deposit, '0.05000000')
    mine(1)
    funding_tx = rpc('decoderawtransaction', rpc('gettransaction', funding)['hex'])
    matches = [v for v in funding_tx['vout'] if v['scriptPubKey']['hex'] == script(deposit).hex() and sats(v['value']) == ROOT_VALUE]
    require(funding_tx['txid'] == funding and len(matches) == 1, 'funding receipt')
    root = (funding, matches[0]['n'])
    manifest = dict(genesis=rpc('getblockhash', 0), root_txid=funding, root_vout=root[1], root_script=script(deposit).hex(), amount=ROOT_VALUE, allowance=CAP, change_script=change.hex())
    trusted = pin(manifest)
    with oqs.Signature(ALG) as initial:
        public = initial.generate_keypair()
        secret = initial.export_secret_key()
    parents = {}
    receipts = []

    def approve_and_send(raw):
        fee, _, proof_bytes = review(manifest, trusted, raw, parents)
        digest = hashlib.sha256(b'Sitoshi/split-change/approval/v1\x00' + trusted + raw).digest()
        with oqs.Signature(ALG, secret_key=secret) as restored:
            signature = restored.sign(digest)
        with oqs.Signature(ALG) as verifier:
            require(verifier.verify(digest, signature, public), 'detached approval')
        signed = rpc('signrawtransactionwithwallet', raw.hex())
        require(signed['complete'], 'wallet signature')
        submitted = rpc('sendrawtransaction', signed['hex'])
        require(submitted == txid(raw), 'stripped txid disagrees with Core')
        receipts.append(dict(txid=submitted, fee_sat=fee, ancestor_bytes=proof_bytes, approval_bytes=len(signature)))
        parents[submitted] = raw
        return submitted

    def spend(ref, value, fee, dest):
        return encode([ref], [(value - fee, dest)])

    controls = {}
    require(split_allowance(1, [(10, change), (10, change)], change) == [1, 0], 'index tie break')
    require(split_allowance(100, [(2, change), (3, change), (100, payment)], change) == [2, 3, 0], 'carry exceeds change')
    parent_outputs = [(1_000_000, payment), (1_400_000, change), (2_598_000, change)]
    parent_raw = encode([root], parent_outputs)
    parent = approve_and_send(parent_raw)
    mine(1)
    parent_fee, table, _ = review(manifest, trusted, parent_raw, {})
    left, right = (parent, 1), (parent, 2)
    lv, la = table[1]
    rv, ra = table[2]
    require(parent_fee == 2000 and la + ra == CAP - parent_fee and 1 < la < ra, 'parent shares')
    for label, ref, value, share in [('left', left, lv, la), ('right', right, rv, ra)]:
        boundary = spend(ref, value, share, payment)
        require(review(manifest, trusted, boundary, parents)[0] == share, 'exact sibling boundary')
        controls[label + '_plus_one'] = refused('fee outside allowance', lambda: review(manifest, trusted, spend(ref, value, share + 1, payment), parents))
    joined = encode([left, right], [(lv + rv - la - ra, payment)])
    join_fee, _, join_bytes = review(manifest, trusted, joined, parents)
    require(join_fee == la + ra and join_bytes == len(parent_raw), 'shared parent join')
    join_over = encode([left, right], [(lv + rv - la - ra - 1, payment)])
    controls['joined_plus_one'] = refused('fee outside allowance', lambda: review(manifest, trusted, join_over, parents))
    controls['recipient_as_change'] = refused('ineligible prevout', lambda: review(manifest, trusted, spend((parent, 0), 1_000_000, 1, payment), parents))
    controls['changed_enrollment'] = refused('enrollment pin', lambda: review(dict(manifest, allowance=CAP + 1), trusted, joined, parents))
    controls['missing_parent'] = refused('missing parent', lambda: review(manifest, trusted, joined, {}))
    controls['changed_parent'] = refused('parent txid', lambda: review(manifest, trusted, joined, {parent: parent_raw[:-1] + b'\x01'}))
    left_fee = la // 2
    child_raw = spend(left, lv, left_fee, change)
    child = approve_and_send(child_raw)
    sibling = approve_and_send(spend(right, rv, ra, payment))
    middle_block = mine(1)[0]
    remaining = la - left_fee
    end_raw = spend((child, 0), lv - left_fee, remaining, payment)
    controls['grandchild_plus_one'] = refused('fee outside allowance', lambda: review(manifest, trusted, spend((child, 0), lv - left_fee, remaining + 1, payment), parents))
    controls['missing_grandparent'] = refused('missing parent', lambda: review(manifest, trusted, end_raw, {child: child_raw}))
    grandchild = approve_and_send(end_raw)
    last_block = mine(1)[0]
    first_block = rpc('gettransaction', parent)['blockhash']
    mined = {}
    for block, expected in [(first_block, {parent}), (middle_block, {child, sibling}), (last_block, {grandchild})]:
        rows = rpc('getblock', block, 2)['tx']
        matched = {t['txid']: sats(t['fee']) for t in rows if t['txid'] in expected}
        require(set(matched) == expected, 'missing mined spend')
        mined.update(matched)
    require(mined == {r['txid']: r['fee_sat'] for r in receipts} and sum(mined.values()) == CAP, 'mined fee reconciliation')
    return dict(schema='sitoshi/split-change-restoration/1', core_version=rpc('getnetworkinfo')['version'], liboqs=oqs.oqs_version(), root_cap_sat=CAP, sibling_allowances_sat=[la, ra], joined_alternative_fee_sat=join_fee, joined_ancestor_bytes=join_bytes, mined_total_sat=sum(mined.values()), receipts=receipts, refusals=controls, scope='One pinned root, one dedicated change script, bounded stripped v2 format. Core mined native key-path transactions. Detached ML-DSA approvals model wallet review. The compatible-branch result assumes actual UTXO exclusivity. Rolling enrollment, physical restoration and integrated 0102/0103 signers remain open.')


def main():
    daemon, cli = binary('bitcoind'), binary('bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='sitoshi-split-change-') as tmp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        base = ['-regtest', '-datadir=' + tmp, f'-rpcport={port}']
        with open(Path(tmp) / 'console.log', 'w+') as log:
            node = subprocess.Popen([daemon, *base, '-listen=0', '-discover=0', '-dnsseed=0', '-connect=0', '-fallbackfee=0.0002'], stdout=log, stderr=subprocess.STDOUT)
            try:
                def rpc(*args):
                    cmd = [cli, *base, *map(str, args)]
                    result = subprocess.run(cmd, text=True, capture_output=True, timeout=45)
                    if result.returncode:
                        raise RuntimeError(f'RPC {args[0]} failed: {result.stderr.strip()}')
                    out = result.stdout.strip()
                    try:
                        return json.loads(out, parse_float=Decimal)
                    except json.JSONDecodeError:
                        return out
                rpc('-rpcwait', '-rpcwaittimeout=25', 'getblockchaininfo')
                result = trial(rpc)
            finally:
                node.terminate() if node.poll() is None else None
                try:
                    node.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
