"""Compare two pre-signed recovery backups across the same sixteen Core regtest forks."""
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
from datetime import datetime, timezone
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen


ROOT = Path(__file__).resolve().parents[2]
RECEIPT = ROOT / 'benchmarks/hourglass_paired_recovery_backup.json'
DEPOSITS = [5_000_000 + 10_000 * i for i in range(4)]
PARENT_FEE = 2_000
PAIR_FEE = 1_000
DELAY = 3


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def btc(sats):
    return f'{sats // 100_000_000}.{sats % 100_000_000:08d}'


def compact(value):
    if value < 253:
        return bytes([value])
    if value <= 65535:
        return b'\xfd' + struct.pack('<H', value)
    if value <= 0xffffffff:
        return b'\xfe' + struct.pack('<I', value)
    return b'\xff' + struct.pack('<Q', value)


def field(data):
    return compact(len(data)) + data


def transaction(version, inputs, outputs, witnesses=None):
    raw = bytearray(struct.pack('<i', version))
    if witnesses is not None:
        require(len(witnesses) == len(inputs), 'witness count differs from input count')
        raw.extend(b'\x00\x01')
    raw.extend(compact(len(inputs)))
    for txid, index, sequence in inputs:
        raw.extend(bytes.fromhex(txid)[::-1] + struct.pack('<I', index))
        raw.extend(b'\x00' + struct.pack('<I', sequence))
    raw.extend(compact(len(outputs)))
    for amount, script in outputs:
        raw.extend(struct.pack('<Q', amount) + field(bytes.fromhex(script)))
    if witnesses is not None:
        for stack in witnesses:
            raw.extend(compact(len(stack)))
            for item in stack:
                raw.extend(field(bytes.fromhex(item)))
    raw.extend(bytes(4))
    return raw.hex()


class Node:
    def __init__(self, directory):
        binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
        require(binary, 'Set BITCOIND or put bitcoind on PATH')
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.url = f'http://127.0.0.1:{port}'
        self.cookie = Path(directory) / 'regtest/.cookie'
        self.proc = subprocess.Popen([binary, '-regtest', f'-datadir={directory}',
            f'-rpcport={port}', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1',
            '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-server=1',
            '-par=1', '-fallbackfee=0.0002', '-printtoconsole=0'])

    def rpc(self, method, *params, wallet=None):
        auth = base64.b64encode(self.cookie.read_bytes().strip()).decode()
        endpoint = self.url + (f'/wallet/{wallet}' if wallet else '/')
        data = json.dumps({'jsonrpc': '1.0', 'id': method, 'method': method, 'params': params}).encode()
        request = Request(endpoint, data, {'Content-Type': 'application/json', 'Authorization': 'Basic ' + auth})
        try:
            response = urlopen(request, timeout=60)
        except HTTPError as exc:
            response = exc
        with response:
            reply = json.load(response)
        if reply.get('error'):
            raise RuntimeError(f'{method} {reply["error"]}')
        return reply['result']

    def ready(self):
        until = time.monotonic() + 60
        last = ''
        while time.monotonic() < until and self.proc.poll() is None:
            try:
                return self.rpc('getnetworkinfo')['subversion']
            except (OSError, RuntimeError, ValueError) as exc:
                last = str(exc)
                time.sleep(0.1)
        raise RuntimeError(f'bitcoind startup failed (exit {self.proc.poll()}): {last}')

    def close(self):
        if self.proc.poll() is None:
            try:
                self.rpc('stop')
            except (OSError, RuntimeError, ValueError):
                self.proc.terminate()
        try:
            self.proc.wait(timeout=30)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait()


def address(node, wallet):
    addr = node.rpc('getnewaddress', '', 'bech32', wallet=wallet)
    script = node.rpc('getaddressinfo', addr, wallet=wallet)['scriptPubKey']
    require(script.startswith('0014') and len(script) == 44, 'expected native P2WPKH')
    return addr, script


def sign(node, wallet, raw, prevouts, mode):
    signed = node.rpc('signrawtransactionwithwallet', raw, prevouts, mode, wallet=wallet)
    require(signed['complete'], f'incomplete {mode} signature: {signed.get("errors")}')
    return signed['hex']


def enroll(node):
    for wallet in ('fund', 'cold'):
        node.rpc('createwallet', wallet)
    miner, _ = address(node, 'fund')
    _, payout_script = address(node, 'fund')
    node.rpc('generatetoaddress', 101, miner)
    deposits = [address(node, 'fund')[0] for _ in DEPOSITS]
    funding = node.rpc('sendmany', '', dict(zip(deposits, map(btc, DEPOSITS))), wallet='fund')
    node.rpc('generatetoaddress', 1, miner)
    funding_raw = node.rpc('gettransaction', funding, wallet='fund')['hex']
    decoded = node.rpc('decoderawtransaction', funding_raw)
    indices = {v['scriptPubKey'].get('address'): v['n'] for v in decoded['vout']}
    records = []
    for addr, value in zip(deposits, DEPOSITS):
        _, cold_script = address(node, 'cold')
        parent_amount = value - PARENT_FEE
        payout = (parent_amount - PAIR_FEE, payout_script)
        versions = {}
        for version in (2, 4):
            unsigned = transaction(version, [(funding, indices[addr], 0xffffffff)], [(parent_amount, cold_script)])
            parent = sign(node, 'fund', unsigned, [], 'ALL')
            parent_id = node.rpc('decoderawtransaction', parent)['txid']
            child_input = (parent_id, 0, DELAY)
            prevout = {'txid': parent_id, 'vout': 0, 'scriptPubKey': cold_script, 'amount': btc(parent_amount)}
            singleton = sign(node, 'cold', transaction(2, [child_input], [payout]), [prevout], 'SINGLE|ANYONECANPAY')
            stack = node.rpc('decoderawtransaction', singleton)['vin'][0]['txinwitness']
            require(len(stack) == 2 and stack[0].endswith('83'), 'wrong singleton signature mode')
            versions[version] = dict(parent=parent, child_input=child_input, prevout=prevout,
                                     payout=payout, singleton=singleton, stack=stack)
        require(versions[2]['child_input'] != versions[4]['child_input'], 'parent versions share an outpoint')
        records.append(versions)
    return miner, records


def pack(parts, witnesses=None, payout_delta=0):
    payouts = [p['payout'] for p in parts]
    amount, script = payouts[0]
    payouts[0] = (amount + payout_delta, script)
    return transaction(2, [p['child_input'] for p in parts], payouts, witnesses)


def observe(node, raw):
    return node.rpc('testmempoolaccept', [raw])[0]


def measure(node, core):
    miner, records = enroll(node)
    tip = node.rpc('getbestblockhash')
    branches = []
    for mask in range(1 << len(records)):
        versions = [4 if mask & (1 << i) else 2 for i in range(len(records))]
        parts = [record[v] for record, v in zip(records, versions)]
        all_signed = sign(node, 'cold', pack(parts), [p['prevout'] for p in parts], 'ALL')
        branches.append((versions, parts, all_signed))
    for wallet in ('cold', 'fund'):
        node.rpc('unloadwallet', wallet)
    require(node.rpc('listwallets') == [], 'wallet still loaded during recovery')
    rows = []
    for versions, parts, all_signed in branches:
        require(node.rpc('getbestblockhash') == tip, 'branch did not start at the common funding tip')
        parent_block = node.rpc('generateblock', miner, [p['parent'] for p in parts])['hash']
        parents = node.rpc('getblock', parent_block)
        require(parents['tx'][1:] == [p['child_input'][0] for p in parts], 'unexpected parent block contents')
        stacks = [p['stack'] for p in parts]
        paired = pack(parts, stacks)
        early = observe(node, paired)
        require(not early.get('allowed') and 'bip68' in early.get('reject-reason', '').lower(), f'wrong delay result: {early}')
        for _ in range(DELAY - 1):
            node.rpc('generateblock', miner, [])
        whole = observe(node, all_signed)
        assembled = observe(node, paired)
        require(whole.get('allowed') and assembled.get('allowed'), f'backup admission failed: {whole}, {assembled}')
        require(whole['txid'] == assembled['txid'] and whole['wtxid'] != assembled['wtxid'], 'backups must authorize identical payments with different witnesses')
        separate = [observe(node, p['singleton']).get('allowed') is True for p in parts]
        require(all(separate), 'expected each pair to be independently spendable')
        changed = observe(node, pack(parts, stacks, payout_delta=-1))
        require(changed.get('allowed') is False and 'script' in changed.get('reject-reason', '').lower(), f'unexpected payout control: {changed}')
        block_hash = node.rpc('generateblock', miner, [paired])['hash']
        block = node.rpc('getblock', block_hash, 2)
        require(len(block['tx']) == 2 and block['tx'][1]['hash'] == assembled['wtxid'], 'saved witness missing from confirmation block')
        require(block['height'] - parents['height'] == DELAY, 'wrong confirmation height')
        rows.append({'versions': versions, 'parent_block': parent_block, 'confirmation_block': block_hash,
                     'confirmation_delay_blocks': block['height'] - parents['height'],
                     'paired_wtxid': assembled['wtxid'], 'all_wtxid': whole['wtxid'], 'common_txid': whole['txid'],
                     'paired_tx_bytes': len(paired) // 2, 'all_tx_bytes': len(all_signed) // 2,
                     'singleton_admission': separate, 'early_reject': early['reject-reason'],
                     'changed_payout_reject': changed['reject-reason']})
        node.rpc('invalidateblock', parent_block)
    require(node.rpc('getbestblockhash') == tip and len({r['common_txid'] for r in rows}) == len(branches), 'incomplete branch coverage')
    pair_sizes = [[len(record[v]['singleton']) // 2 for v in (2, 4)] for record in records]
    pair_bytes = sum(map(sum, pair_sizes))
    all_bytes = sum(r['all_tx_bytes'] for r in rows)
    return {'bitcoin_core': core, 'common_funding_tip': tip, 'deposit_values_sat': DEPOSITS,
            'parent_fee_each_sat': PARENT_FEE, 'recovery_fee_each_sat': PAIR_FEE, 'delay_blocks': DELAY,
            'branches_confirmed': len(rows), 'single_tx_bytes_by_deposit_v2_v4': pair_sizes,
            'backup_all_raw_child_bytes': all_bytes, 'backup_pair_raw_child_bytes': pair_bytes,
            'all_minus_pair_backup_bytes': all_bytes - pair_bytes, 'branches': rows,
            'scope': 'Both backups pay the same recipient in four outputs and share the same parent transactions. Backup sizes sum complete raw child transactions and exclude shared parents and wallet metadata. Each pair can settle independently. The ALL signatures bind the four deposits together. Core enforces P2WPKH signatures and relative locks. Parent versions are selected directly on regtest. Hourglass tagging, relay policy changes and activation are outside this fixture.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-paired-recovery-') as directory:
        node = Node(directory)
        try:
            report = measure(node, node.ready())
        finally:
            node.close()
    report['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    report['measured_at_utc'] = datetime.now(timezone.utc).isoformat()
    RECEIPT.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=RECEIPT.parent, delete=False, encoding='utf-8') as out:
        pending = Path(out.name)
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')
    try:
        require(json.loads(pending.read_text(encoding='utf-8')) == report, 'receipt round-trip failed')
        os.replace(pending, RECEIPT)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({k: report[k] for k in ('bitcoin_core', 'branches_confirmed', 'backup_all_raw_child_bytes', 'backup_pair_raw_child_bytes', 'all_minus_pair_backup_bytes')}))
    print('PASS', RECEIPT.relative_to(ROOT))


if __name__ == '__main__':
    main()
