"""Measure deferred ML-DSA payments on an isolated Bitcoin Core regtest chain.

Each pool is one funding transaction owned by one synthetic ML-DSA key. The
funding output index doubles as its Merkle leaf position. Each authorization
binds the genesis hash, funding outpoint, amount, funding script and paired
payment output. Version, sequence, scriptSig and locktime are fixed. This is
an experimental witness-v2 carrier with a separate authorization verifier.
Core supplies consensus serialization, block validation and measured weight.
Direct block inclusion excludes standardness, relay and miner selection.
"""
import contextlib
import hashlib
import http.client
import itertools
import json
import os
import platform
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / 'benchmarks' / 'mldsa_postsign_subset_blocks.json'
ALG = 'ML-DSA-44'
SIZES = (16, 64, 256, 1024)
VALUE = 100000
FEE = 1000
BLOCK_LIMIT = 4000000
PACK_LIMIT = BLOCK_LIMIT - 4000
SEQ = 0xffffffff
SAT = 100000000


class Reject(ValueError):
    pass


def check(ok, reason):
    if not ok:
        raise Reject(reason)


def sha(data):
    return hashlib.sha256(data).digest()


def dh(data):
    return sha(sha(data))


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def compact(n):
    if n < 253:
        return bytes([n])
    if n <= 65535:
        return b'\xfd' + struct.pack('<H', n)
    return b'\xfe' + u32(n)


def field(data):
    return compact(len(data)) + data


def stack_wire(stack):
    return compact(len(stack)) + b''.join(map(field, stack))


def outwire(out):
    value, script = out
    return u64(value) + field(script)


def opwire(txid, index):
    return bytes.fromhex(txid)[::-1] + u32(index)


def transaction(ins, outs, stacks):
    check(len(ins) == len(stacks) and len(ins) > 0, 'input count')
    vin = b''.join(opwire(txid, idx) + field(script) + u32(SEQ) for txid, idx, script in ins)
    body = compact(len(ins)) + vin + compact(len(outs)) + b''.join(map(outwire, outs))
    plain = u32(2) + body + u32(0)
    full = (u32(2) + b'\x00\x01' + body + b''.join(map(stack_wire, stacks)) + u32(0)) if any(stacks) else plain
    return plain, full


def output_from_core(vout):
    value = Decimal(vout['value']) * SAT
    check(value == int(value), 'fractional satoshi')
    return int(value), bytes.fromhex(vout['scriptPubKey']['hex'])


def p2sh_address(script):
    payload = b'\xc4' + hashlib.new('ripemd160', sha(script)).digest()
    number = int.from_bytes(payload + dh(payload)[:4], 'big')
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    result = ''
    while number:
        number, remainder = divmod(number, 58)
        result = alphabet[remainder] + result
    return result


@contextlib.contextmanager
def isolated_core():
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if not binary:
        raise RuntimeError('bitcoind is required on PATH or in BITCOIND')
    with tempfile.TemporaryDirectory(prefix='sitoshi-subset-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = [binary, '-regtest', '-server=1', '-listen=0', '-discover=0', '-connect=0', '-printtoconsole=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', f'-rpcport={port}', f'-datadir={directory}']
        process = subprocess.Popen(args, stdout=subprocess.DEVNULL)
        cookie = Path(directory) / 'regtest' / '.cookie'
        from base64 import b64encode

        def rpc(method, *params):
            auth = b64encode(cookie.read_bytes().strip()).decode()
            connection = http.client.HTTPConnection('127.0.0.1', port, timeout=90)
            try:
                connection.request('POST', '/', json.dumps({'id': 1, 'method': method, 'params': params}), {'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
                response = connection.getresponse()
                reply = json.loads(response.read(), parse_float=Decimal)
                if reply['error']:
                    raise RuntimeError(f"{method}: {reply['error']}")
                return reply['result']
            finally:
                connection.close()

        try:
            deadline = time.monotonic() + 30
            while True:
                if process.poll() is not None:
                    raise RuntimeError(f'isolated bitcoind exited with {process.returncode}')
                try:
                    info = rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            check(info['chain'] == 'regtest' and info['blocks'] == 0, 'fresh private node required')
            yield rpc
        finally:
            if process.poll() is None:
                process.terminate()
                try:
                    process.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    process.kill()
                    process.wait()


def msg(domain, genesis, body):
    return sha(b'Sitoshi/postsign-subset/v1\x00' + domain + genesis + body)


def leaf(genesis, txid, idx, prev, out):
    return msg(b'L', genesis, opwire(txid, idx) + outwire(prev) + outwire(out))


def parent(left, right):
    return sha(b'\x01' + left + right)


def make_tree(leaves):
    levels = [leaves]
    while len(levels[-1]) > 1:
        layer = levels[-1]
        levels.append([parent(a, b) for a, b in zip(layer[::2], layer[1::2])])
    return levels


def opening(levels, ids):
    nodes = set(ids)
    proof = bytearray()
    for layer in levels[:-1]:
        for i in sorted(nodes):
            if (i ^ 1) not in nodes:
                proof.extend(layer[i ^ 1])
        nodes = {i // 2 for i in nodes}
    return bytes(proof)


def recover(n, ids, leaves, proof):
    check(n in SIZES and all(0 <= i < n for i in ids), 'manifest dimensions')
    known = dict(zip(ids, leaves))
    offset = 0
    while n > 1:
        for i in sorted(known):
            sibling = i ^ 1
            if sibling not in known:
                check(offset + 32 <= len(proof), 'short Merkle proof')
                known[sibling] = proof[offset:offset + 32]
                offset += 32
        known = {i // 2: parent(known[i], known[i + 1]) for i in known if i % 2 == 0}
        n //= 2
    check(offset == len(proof), 'unused proof bytes')
    return known[0]


def exact_message(genesis, leaves):
    return msg(b'E', genesis, compact(len(leaves)) + b''.join(leaves))


def authorize(genesis, funding, prevouts, ids, outs, stacks, verifier):
    check(bool(ids) and ids == sorted(set(ids)), 'input order or duplication')
    check(len(ids) == len(outs) == len(stacks) and bool(stacks[0]), 'missing authorization')
    check(all(0 <= i < len(prevouts) for i in ids), 'unknown funding output')
    leader = stacks[0]
    tag = leader[0]
    if tag == b'I':
        check(len(ids) == 1 and len(leader) == 3, 'individual framing')
    else:
        check(all(stack == [] for stack in stacks[1:]), 'unexpected follower witness')
        check((tag == b'E' and len(leader) == 3) or (tag == b'M' and len(leader) == 6), 'batch framing')
    pk, signature = leader[1:3]
    check(len(pk) == 1312 and len(signature) == 2420, 'ML-DSA-44 framing')
    carrier = b'\x52\x20' + sha(pk)
    check(all(prevouts[i][1] == carrier for i in ids), 'funded key mismatch')
    leaves = [leaf(genesis, funding, i, prevouts[i], out) for i, out in zip(ids, outs)]
    if tag == b'I':
        digest = msg(b'I', genesis, leaves[0])
    elif tag == b'E':
        digest = exact_message(genesis, leaves)
    else:
        size, root, proof = leader[3:]
        check(len(size) == 4 and len(root) == 32, 'manifest header')
        check(recover(int.from_bytes(size, 'little'), ids, leaves, proof) == root, 'manifest opening')
        digest = msg(b'M', genesis, size + root)
    check(verifier.verify(digest, signature, pk), 'invalid ML-DSA signature')
    return tag


def read_mined(tx, expected_raw, genesis, funding, prevouts, verifier):
    check(tx['version'] == 2 and tx['locktime'] == 0, 'transaction header')
    ins, ids, stacks = [], [], []
    for vin in tx['vin']:
        check(vin['txid'] == funding and vin['sequence'] == SEQ and vin['scriptSig']['hex'] == '', 'input body')
        ids.append(vin['vout'])
        ins.append((funding, vin['vout'], b''))
        witness = vin.get('txinwitness', [])
        check(isinstance(witness, list), 'invalid Core witness field')
        stacks.append([bytes.fromhex(item) for item in witness])
    outs = [output_from_core(out) for out in tx['vout']]
    plain, full = transaction(ins, outs, stacks)
    check(full == expected_raw and len(full) == tx['size'], 'mined transaction bytes')
    check(dh(plain)[::-1].hex() == tx['txid'] and dh(full)[::-1].hex() == tx['hash'], 'mined transaction identity')
    check(3 * len(plain) + len(full) == tx['weight'], 'Core transaction weight')
    tag = authorize(genesis, funding, prevouts, ids, outs, stacks, verifier)
    omitted = sum('txinwitness' not in vin for vin in tx['vin'])
    return tag, ids, outs, len(full) - len(plain), omitted


def negative_controls(genesis, funding, prev, ids, outs, stacks, verifier):
    def rejected(payments, witnesses):
        try:
            authorize(genesis, funding, prev, ids, payments, witnesses, verifier)
        except Reject:
            return
        raise AssertionError('negative control accepted')

    rejected(outs, [[]] + stacks[1:])
    rejected([(outs[0][0] + 1, outs[0][1])] + outs[1:], stacks)
    names = ['missing_leader', 'changed_recipient_amount']
    if len(ids) > 1:
        rejected(outs, [stacks[0], [b'']] + stacks[2:])
        names.append('extra_follower_item')
    if stacks[0][0] == b'M':
        leader = stacks[0]
        rejected(outs, [leader[:-1] + [leader[-1] + bytes(32)]] + stacks[1:])
        names.append('trailing_proof_node')
    return names


def pack(records):
    group, weight = [], 0
    for record in records:
        plain, full = record
        tx_weight = len(plain) * 3 + len(full)
        check(tx_weight <= PACK_LIMIT, 'transaction exceeds packing budget')
        if group and weight + tx_weight > PACK_LIMIT:
            yield group
            group, weight = [], 0
        group.append(full)
        weight += tx_weight
    if group:
        yield group


def panel(rpc, miner, records, tag, genesis, funding, prev, selected, outputs, verifier):
    tip = rpc('getbestblockhash')
    blocks, seen = [], []
    total_witness = total_omitted = 0
    first_hash = None
    try:
        for group in pack(records):
            mined = rpc('generateblock', miner, [raw.hex() for raw in group])['hash']
            if first_hash is None:
                first_hash = mined
            block = rpc('getblock', mined, 2)
            txs = block['tx'][1:]
            check(len(group) == len(txs) and block['weight'] <= BLOCK_LIMIT, 'block contents')
            for tx, raw in zip(txs, group):
                actual, ids, outs, witness, omitted = read_mined(tx, raw, genesis, funding, prev, verifier)
                check(actual == tag and outs == [outputs[i] for i in ids], 'payment mismatch')
                seen.extend(ids)
                total_witness += witness
                total_omitted += omitted
            blocks.append({'hash': mined, 'block_WU': block['weight'], 'payment_tx_WU': sum(tx['weight'] for tx in txs), 'transactions': len(txs)})
        check(seen == selected, 'selected payment coverage')
    finally:
        if first_hash is not None:
            rpc('invalidateblock', first_hash)
            check(rpc('getbestblockhash') == tip, 'failed to restore funding tip')
    return {'blocks': blocks, 'block_count': len(blocks), 'payment_tx_WU': sum(b['payment_tx_WU'] for b in blocks), 'whole_block_WU': sum(b['block_WU'] for b in blocks), 'witness_B_including_marker_flag': total_witness, 'core_omitted_witness_fields': total_omitted}


def run(rpc):
    reward_script = b'\x51'
    reward = p2sh_address(reward_script)
    coins = rpc('generatetoaddress', 105, reward)
    genesis = bytes.fromhex(rpc('getblockhash', 0))[::-1]
    node_info = rpc('getnetworkinfo')
    rows, comparison = [], []
    with oqs.Signature(ALG) as signer, oqs.Signature(ALG) as verifier:
        pk = signer.generate_keypair()
        for pool_number, n in enumerate(SIZES):
            source = rpc('getblock', coins[pool_number], 2)['tx'][0]
            balance, change_spk = output_from_core(source['vout'][0])
            funded_script = b'\x52\x20' + sha(pk)
            funding_outs = [(VALUE, funded_script)] * n + [(balance - VALUE * n - FEE, change_spk)]
            _, raw = transaction([(source['txid'], 0, field(reward_script))], funding_outs, [[]])
            bh = rpc('generateblock', reward, [raw.hex()])['hash']
            mined = rpc('getblock', bh, 2)['tx'][1]
            funding = mined['txid']
            check(funding == dh(raw)[::-1].hex(), 'funding transaction id')
            prev = [output_from_core(out) for out in mined['vout']]
            check(prev == funding_outs, 'funding outputs')
            outputs = [(VALUE - FEE, b'\x51\x20' + sha(b'fixture recipient' + u32(n) + u32(i))) for i in range(n)]
            ins = [(funding, i, b'') for i in range(n)]
            leaves = [leaf(genesis, funding, i, prev[i], outputs[i]) for i in range(n)]
            levels = make_tree(leaves)
            root = levels[-1][0]
            manifest_sig = signer.sign(msg(b'M', genesis, u32(n) + root))
            individual = [[b'I', pk, signer.sign(msg(b'I', genesis, value))] for value in leaves]
            selections = {'all': list(range(n)), 'defer_one': [i for i in range(n) if i != n // 2], 'scattered_quarter': list(range(1, n, 4)), 'one': [n // 2]}
            for selection, ids in selections.items():
                subset_outs = [outputs[i] for i in ids]
                subset_ins = [ins[i] for i in ids]
                proof = opening(levels, ids)
                exact_sig = signer.sign(exact_message(genesis, [leaves[i] for i in ids]))
                matched = {}
                for tag, arm in ((b'I', 'individual_transactions'), (b'M', 'presigned_manifest'), (b'E', 'fresh_exact_selection')):
                    if tag == b'I':
                        records = [transaction([ins[i]], [outputs[i]], [individual[i]]) for i in ids]
                        first = ids[0]
                        controls = negative_controls(genesis, funding, prev, [first], [outputs[first]], [individual[first]], verifier)
                    else:
                        leader = [tag, pk, exact_sig] if tag == b'E' else [tag, pk, manifest_sig, u32(n), root, proof]
                        stacks = [leader] + [[] for _ in ids[1:]]
                        records = [transaction(subset_ins, subset_outs, stacks)]
                        controls = negative_controls(genesis, funding, prev, ids, subset_outs, stacks, verifier)
                    # A distinct, equal-length coinbase destination prevents replay of a previously invalidated block hash.
                    salt = sha(u32(n) + selection.encode() + tag)
                    miner = p2sh_address(field(salt) + b'\x75\x51')
                    row = panel(rpc, miner, records, tag, genesis, funding, prev, ids, outputs, verifier)
                    row.update(pool=n, selection=selection, arm=arm, payments=len(ids), payment_fees_sat=FEE * len(ids), proof_hash_payload_B=len(proof) if tag == b'M' else 0, serialized_proof_item_B=len(field(proof)) if tag == b'M' else 0, negative_controls=controls)
                    rows.append(row)
                    matched[arm] = row['payment_tx_WU']
                delta = matched['presigned_manifest'] - matched['fresh_exact_selection']
                extra_items = len(field(u32(n))) + len(field(root)) + len(field(proof))
                check(delta == extra_items, 'measured manifest premium differs from serialized extra items')
                comparison.append({'pool': n, 'selection': selection, 'manifest_minus_fresh_WU': delta, 'individual_minus_manifest_WU': matched['individual_transactions'] - matched['presigned_manifest']})
    check(len(rows) == 48 and len(comparison) == 16, 'incomplete dataset')
    return {'status': 'PASS', 'bitcoin_core': node_info['subversion'], 'liboqs': oqs.oqs_version(), 'python': platform.python_version(), 'machine': platform.machine(), 'scope': 'One issuer, one synthetic ML-DSA key, one funding transaction per pool. Index is the funding vout. Each batch confirms as a single transaction. The independent arm uses one transaction per payment. Core measures mined weight on a private witness-v2 carrier. Experimental authorization is checked separately. Fees are matched fixtures. Relay, deployment and cross-owner aggregation are outside this test.', 'packing_payment_WU_budget': PACK_LIMIT, 'rows': rows, 'comparisons': comparison}


def main():
    with isolated_core() as rpc:
        result = run(rpc)
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATA.parent, prefix='.subset-', suffix='.tmp', delete=False) as handle:
        path = Path(handle.name)
        try:
            json.dump(result, handle, indent=2, allow_nan=False)
            handle.write('\n')
            handle.flush()
            os.fsync(handle.fileno())
        except BaseException:
            handle.close()
            path.unlink(missing_ok=True)
            raise
    try:
        check(json.loads(path.read_text(encoding='utf-8')) == result, 'dataset round trip')
        os.replace(path, DATA)
    finally:
        path.unlink(missing_ok=True)
    print(json.dumps({'status': 'PASS', 'dataset': DATA.relative_to(ROOT).as_posix(), 'rows': len(result['rows']), 'panel_1024': [row for row in result['comparisons'] if row['pool'] == 1024]}))


if __name__ == '__main__':
    main()
