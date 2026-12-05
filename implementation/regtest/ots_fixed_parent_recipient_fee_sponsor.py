"""Measure recipient-assisted fee sponsorship of an owner-fixed parent on Core 28."""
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


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'ots_fixed_parent_recipient_fee_sponsor.json'
VALUE = 1_000_000
FEES = (2_000, 8_000)
SEQ = 0xfffffffd


def check(condition, detail):
    if not condition:
        raise AssertionError(detail)


def sats(btc):
    amount = Decimal(str(btc)) * 100_000_000
    check(amount == amount.to_integral_value(), btc)
    return int(amount)


def one_byte_length(n):
    # All vectors and byte strings in this fixture have single-byte CompactSize lengths.
    check(0 <= n < 253, n)
    return bytes([n])


def field(data):
    return one_byte_length(len(data)) + data


def wire(inputs, script, amount, witnesses=None):
    # Native SegWit inputs, empty scriptSigs, one output and zero locktime.
    tx = bytearray(struct.pack('<i', 3))
    if witnesses is not None:
        check(len(witnesses) == len(inputs), 'witness count')
        tx.extend(b'\x00\x01')
    tx.extend(one_byte_length(len(inputs)))
    for txid, index in inputs:
        tx.extend(bytes.fromhex(txid)[::-1])
        tx.extend(struct.pack('<I', index) + b'\x00' + struct.pack('<I', SEQ))
    tx.extend(b'\x01' + struct.pack('<Q', amount) + field(bytes.fromhex(script)))
    for stack in witnesses or []:
        tx.extend(one_byte_length(len(stack)))
        for item in stack:
            tx.extend(field(bytes.fromhex(item)))
    return (tx + bytes(4)).hex()


class Node:
    def __init__(self, directory):
        self.directory = directory
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.options = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        self.cli = shutil.which('bitcoin-cli')
        self.daemon = shutil.which('bitcoind')
        check(self.cli and self.daemon, 'bitcoin-cli and bitcoind required on PATH')
        self.proc = None

    def rpc(self, method, *args, wallet=None, wait=False):
        command = [self.cli, *self.options]
        if wait:
            command.extend(['-rpcwait', '-rpcwaittimeout=45'])
        if wallet:
            command.append('-rpcwallet=' + wallet)
        command += [method, *(v if isinstance(v, str) else json.dumps(v) for v in args)]
        result = subprocess.run(command, text=True, capture_output=True, timeout=90)
        if result.returncode:
            raise RuntimeError(f'{method}: {result.stderr.strip()}')
        raw = result.stdout.strip()
        try:
            return json.loads(raw)
        except ValueError:
            return raw

    def start(self):
        self.proc = subprocess.Popen([self.daemon, *self.options, '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-persistmempool=0', '-fallbackfee=0.0002', '-printtoconsole=0'], stdout=subprocess.DEVNULL)
        self.rpc('getblockchaininfo', wait=True)

    def stop(self):
        if self.proc and self.proc.poll() is None:
            try:
                self.rpc('stop')
                self.proc.wait(timeout=40)
            finally:
                if self.proc.poll() is None:
                    self.proc.kill()
                    self.proc.wait()


def sign(node, wallet, raw, prevouts, mode):
    result = node.rpc('signrawtransactionwithwallet', raw, prevouts, mode, wallet=wallet)
    check(result['complete'], result.get('errors', 'incomplete signature'))
    return result['hex']


def witness(node, raw, position, hashtype):
    stack = node.rpc('decoderawtransaction', raw)['vin'][position]['txinwitness']
    check(len(stack) == 1, stack)
    sig = bytes.fromhex(stack[0])
    check(len(sig) == (64 if hashtype == 0 else 65), len(sig))
    if hashtype:
        check(sig[-1] == hashtype, sig[-1])
    return stack


def prepare(node):
    for name in ('owner', 'recipient', 'sponsor'):
        node.rpc('createwallet', name)

    def address(wallet):
        return node.rpc('getnewaddress', '', 'bech32m', wallet=wallet)

    miner = address('owner')
    owner_coin = address('owner')
    fee_addresses = [address('sponsor') for _ in FEES]
    receiving, final = address('recipient'), address('recipient')
    node.rpc('generatetoaddress', 101, miner)
    amounts = {owner_coin: VALUE / 100_000_000}
    amounts.update({a: f / 100_000_000 for a, f in zip(fee_addresses, FEES)})
    funding = node.rpc('sendmany', '', amounts, wallet='owner')
    funding_tx = node.rpc('getrawtransaction', funding, True)
    coins = {o['scriptPubKey'].get('address'): (funding, o['n']) for o in funding_tx['vout']}
    for output in funding_tx['vout']:
        addr = output['scriptPubKey'].get('address')
        if addr in amounts:
            check(sats(output['value']) == sats(amounts[addr]), output)
    node.rpc('generatetoaddress', 1, miner)
    parent_script = node.rpc('getaddressinfo', receiving, wallet='recipient')['scriptPubKey']
    final_script = node.rpc('getaddressinfo', final, wallet='recipient')['scriptPubKey']
    parent = sign(node, 'owner', wire([coins[owner_coin]], parent_script, VALUE), [], 'ALL')
    witness(node, parent, 0, 0x01)
    parent_tx = node.rpc('decoderawtransaction', parent)
    parent_coin = (parent_tx['txid'], 0)
    prevouts = [{'txid': parent_coin[0], 'vout': 0, 'scriptPubKey': parent_script, 'amount': VALUE / 100_000_000}]
    template = wire([parent_coin], final_script, VALUE)
    flexible = witness(node, sign(node, 'recipient', template, prevouts, 'ALL|ANYONECANPAY'), 0, 0x81)
    fixed = witness(node, sign(node, 'recipient', template, prevouts, 'ALL'), 0, 0x01)
    variants = []
    for fee, addr in zip(FEES, fee_addresses):
        inputs = [parent_coin, coins[addr]]
        partial = wire(inputs, final_script, VALUE, [flexible, []])
        funded = sign(node, 'sponsor', partial, prevouts, 'DEFAULT')
        check(witness(node, funded, 0, 0x81) == flexible, 'recipient had to sign again')
        sponsor_sig = witness(node, funded, 1, 0)
        check(wire(inputs, final_script, VALUE, [flexible, sponsor_sig]) == funded, 'serializer mismatch')
        control = wire(inputs, final_script, VALUE, [fixed, sponsor_sig])
        variants.append((fee, funded, control))
    return miner, parent, parent_tx, final_script, flexible[0], variants


def exercise(node):
    node.start()
    net = node.rpc('getnetworkinfo')
    check(280000 <= net['version'] < 290000, net['subversion'])
    miner, parent, parent_tx, final_script, recipient_sig, variants = prepare(node)
    tip = node.rpc('getbestblockhash')
    pid = parent_tx['txid']
    rows = []
    for i, (fee, child, control) in enumerate(variants):
        if i:
            node.stop()
            node.start()
        check(node.rpc('getbestblockhash') == tip and node.rpc('getrawmempool') == [], 'fixture isolation failed')
        parent_only = node.rpc('testmempoolaccept', [parent])[0]
        check(parent_only['allowed'] is False and 'fee' in parent_only.get('reject-reason', '').lower(), parent_only)
        decoded = node.rpc('decoderawtransaction', child)
        cid = decoded['txid']
        # Changing a SegWit signature preserves the child txid. The sponsor signature stays fixed.
        check(node.rpc('decoderawtransaction', control)['txid'] == cid, 'control changed transaction body')
        rejected = node.rpc('submitpackage', [parent, control])
        check(rejected['package_msg'] != 'success' and node.rpc('getrawmempool') == [], rejected)
        check(any('signature' in item.get('error', '').lower() or 'schnorr' in item.get('error', '').lower() for item in rejected.get('tx-results', {}).values()), rejected)
        result = node.rpc('submitpackage', [parent, child])
        check(result['package_msg'] == 'success', result)
        check(set(node.rpc('getrawmempool')) == {pid, cid}, result)
        p, c = [node.rpc('getmempoolentry', txid) for txid in (pid, cid)]
        check((sats(p['fees']['base']), sats(c['fees']['base']), c['depends']) == (0, fee, [pid]), (p, c))
        check(c['weight'] == decoded['weight'] and p['weight'] == parent_tx['weight'], 'weight mismatch')
        check(sats(c['fees']['ancestor']) == fee and c['ancestorsize'] == c['vsize'] + p['vsize'], c)
        row = {'sponsor_outpoint': [decoded['vin'][1]['txid'], decoded['vin'][1]['vout']], 'child_txid': cid, 'child_wtxid': decoded['hash'], 'child_fee_sat': fee, 'child_weight_wu': c['weight'], 'child_vsize': c['vsize'], 'package_fee_sat': sats(c['fees']['ancestor']), 'package_vsize': c['ancestorsize'], 'parent_only_rejection': parent_only['reject-reason'], 'full_scope_child_control': rejected, 'submitpackage': result, 'mined': False}
        if i == len(variants) - 1:
            block = node.rpc('generatetoaddress', 1, miner)[0]
            ids = node.rpc('getblock', block)['tx']
            check(ids[1:] == [pid, cid], ids)
            check(node.rpc('getrawtransaction', pid, False, block) == parent, 'mined parent bytes')
            check(node.rpc('getrawtransaction', cid, False, block) == child, 'mined child bytes')
            payout = node.rpc('gettxout', cid, 0)
            check(sats(payout['value']) == VALUE and payout['scriptPubKey']['hex'] == final_script, payout)
            row.update(mined=True, block=block, confirmed_payout_sat=sats(payout['value']))
        rows.append(row)
    check(len({r['child_txid'] for r in rows}) == len(FEES), rows)
    return {'status': 'PASS', 'core': net['subversion'], 'funding_tip': tip, 'parent_txid': pid, 'parent_wtxid': parent_tx['hash'], 'parent_weight_wu': parent_tx['weight'], 'parent_vsize': parent_tx['vsize'], 'parent_fee_sat': 0, 'recipient_signature_sha256': hashlib.sha256(bytes.fromhex(recipient_sig)).hexdigest(), 'rows': rows, 'scope': 'Stock Core 28 v3 P2TR key-path transactions. The recipient cooperates once and authorizes every child output. Each confirmed sponsor coin is consumed in full as a fee. Selecting a sponsor changes the child txid. This exercise covers package relay and confirmation. PQ signature verification, policy for a larger OTS parent and the R4 veto require separate evidence.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-fixed-parent-') as directory:
        node = Node(directory)
        try:
            result = exercise(node)
        finally:
            node.stop()
    payload = (json.dumps(result, sort_keys=True, indent=2) + '\n').encode()
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as out:
        out.write(payload)
        temporary = out.name
    os.replace(temporary, DATASET)
    print(json.dumps({'status': 'PASS', 'core': result['core'], 'dataset': str(DATASET.relative_to(ROOT)), 'sha256': hashlib.sha256(payload).hexdigest(), 'parent_vsize': result['parent_vsize'], 'packages': [{k: r[k] for k in ('child_txid', 'package_fee_sat', 'package_vsize', 'mined')} for r in result['rows']]}))


if __name__ == '__main__':
    main()
