"""Check a selected signed sweep package across Core 28 receiver restarts."""
import json
import os
import shutil
import socket
import subprocess
import tempfile
import time
from decimal import Decimal
from pathlib import Path


VERIFY = 'python3 implementation/regtest/sweep_receiver_restart_child_journal.py'
OUTPUT = Path(__file__).resolve().parents[2] / 'benchmarks/sweep_receiver_restart_child_journal.json'
COIN = 100_000_000


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sats(amount):
    scaled = Decimal(str(amount)) * COIN
    require(scaled == scaled.to_integral_value(), 'non-integral satoshi amount')
    return int(scaled)


def executable(name):
    found = shutil.which(name)
    if found:
        return found
    for prefix in ('/opt', '/workspace/sitoshi', '/usr/local'):
        for path in sorted(Path(prefix).glob('bitcoin*/bin/' + name)):
            if os.access(path, os.X_OK):
                return str(path)
    raise FileNotFoundError(name)


class Receiver:
    def __init__(self, datadir):
        self.daemon = executable('bitcoind')
        self.cli = executable('bitcoin-cli')
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.options = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        self.process = None
        self.log = datadir / 'console.log'

    def rpc(self, method, *args, wallet=False, startup=False):
        cmd = [self.cli, *self.options]
        if startup:
            cmd.extend(['-rpcwait', '-rpcwaittimeout=25'])
        if wallet:
            cmd.append('-rpcwallet=bench')
        encoded = [arg if isinstance(arg, str) else json.dumps(arg) for arg in args]
        reply = subprocess.run([*cmd, method, *encoded], capture_output=True, text=True, timeout=35)
        if reply.returncode:
            raise RuntimeError(f'{method}: {reply.stderr.strip()}')
        raw = reply.stdout.strip()
        try:
            return json.loads(raw, parse_float=Decimal)
        except json.JSONDecodeError:
            return raw

    def start(self, persist):
        flags = ['-listen=0', '-connect=0', '-networkactive=0', '-server=1',
                 '-printtoconsole=1', f'-persistmempool={int(persist)}']
        with self.log.open('ab') as log:
            self.process = subprocess.Popen([self.daemon, *self.options, *flags], stdout=log, stderr=log)
        try:
            info = self.rpc('getblockchaininfo', startup=True)
            require(info['chain'] == 'regtest', 'wrong chain')
            deadline = time.monotonic() + 25
            while not self.rpc('getmempoolinfo')['loaded']:
                require(time.monotonic() < deadline, 'mempool startup did not finish')
                time.sleep(0.05)
        except Exception as exc:
            tail = self.log.read_bytes()[-1800:].decode(errors='replace')
            raise RuntimeError(f'receiver startup failed: {exc}\n{tail}') from exc

    def stop(self):
        proc = self.process
        if proc is None:
            return
        try:
            if proc.poll() is None:
                self.rpc('stop')
            require(proc.wait(timeout=25) == 0, 'receiver did not exit cleanly')
        finally:
            if proc.poll() is None:
                proc.kill()
                proc.wait(timeout=10)
            self.process = None


def signed_spend(node, source, destination, fee):
    inputs = [{'txid': source['txid'], 'vout': source['vout'], 'sequence': 4294967293}]
    amount = Decimal(source['amount_sat'] - fee) / COIN
    unsigned = node.rpc('createrawtransaction', inputs, [{destination: format(amount, '.8f')}])
    signed = node.rpc('signrawtransactionwithwallet', unsigned, wallet=True)
    require(signed['complete'], 'incomplete wallet signature')
    decoded = node.rpc('decoderawtransaction', signed['hex'])
    require(len(decoded['vin']) == len(decoded['vout']) == 1, 'unexpected sweep shape')
    inp = decoded['vin'][0]
    require((inp['txid'], inp['vout']) == (source['txid'], source['vout']), 'wrong signed prevout')
    output_sat = sats(decoded['vout'][0]['value'])
    require(source['amount_sat'] - output_sat == fee, 'signed fee differs from fixture')
    return {'hex': signed['hex'], 'txid': decoded['txid'], 'wtxid': decoded['hash'],
            'vsize': decoded['vsize'], 'fee_sat': fee, 'output_sat': output_sat}


def make_fixture(node, journal_path):
    node.rpc('createwallet', 'bench')
    destination = node.rpc('getnewaddress', '', 'bech32m', wallet=True)
    node.rpc('generatetoaddress', 101, destination)
    coin, = node.rpc('listunspent', 101, wallet=True)
    confirmed = node.rpc('gettxout', coin['txid'], coin['vout'], False)
    source = {'txid': coin['txid'], 'vout': coin['vout'], 'amount_sat': sats(confirmed['value'])}
    parent = signed_spend(node, source, destination, 2000)
    bids = [signed_spend(node, source, destination, fee) for fee in (3000, 6000)]
    require(node.rpc('sendrawtransaction', parent['hex']) == parent['txid'], 'parent submission failed')
    change = {'txid': parent['txid'], 'vout': 0, 'amount_sat': parent['output_sat']}
    child = signed_spend(node, change, destination, 1500)
    require(node.rpc('sendrawtransaction', child['hex']) == child['txid'], 'child submission failed')
    journal_path.write_text(json.dumps({'parent': parent, 'child': child}), encoding='utf-8')
    return bids


def check_state(node, journal_path, bids, label, expected, tip):
    # The selected package and both fee authorizations survive outside the receiver datadir.
    records = json.loads(journal_path.read_text(encoding='utf-8'))
    parent, child = records['parent'], records['child']
    require(node.rpc('getbestblockhash') == tip, f'{label}: chain tip changed')
    resident = set(node.rpc('getrawmempool'))
    require(resident == {records[name]['txid'] for name in expected}, f'{label}: wrong restored inventory')
    if parent['txid'] not in resident:
        decision = 'parent_absent'
    else:
        descendants = node.rpc('getmempooldescendants', parent['txid'], True)
        decision = 'selected_package_present' if set(descendants) == {child['txid']} else 'selected_child_absent'
    readbacks = {}
    for name, record in records.items():
        if record['txid'] in resident:
            entry = node.rpc('getmempoolentry', record['txid'])
            observed = {'wtxid': entry['wtxid'], 'vsize': entry['vsize'], 'fee_sat': sats(entry['fees']['base'])}
            require(observed == {key: record[key] for key in observed}, f'{label}: {name} readback differs')
            readbacks[name] = observed
    expected_decision = {0: 'parent_absent', 1: 'selected_child_absent', 2: 'selected_package_present'}[len(expected)]
    require(decision == expected_decision, f'{label}: journal decision differs')
    admissions = []
    for bid in bids:
        reply, = node.rpc('testmempoolaccept', [bid['hex']])
        require(reply['txid'] == bid['txid'] and reply['wtxid'] == bid['wtxid'], 'different candidate tested')
        allowed = reply['allowed']
        reason = reply.get('reject-reason')
        row = {'fee_sat': bid['fee_sat'], 'txid': bid['txid'], 'allowed': allowed, 'reject_reason': reason}
        if allowed:
            row['core_base_fee_sat'] = sats(reply['fees']['base'])
            require(row['core_base_fee_sat'] == bid['fee_sat'], f'{label}: unexpected base fee')
        else:
            require('fee' in (reason or '').lower(), f'{label}: unexpected refusal {reason}')
        require(allowed == (len(expected) < 2 or bid['fee_sat'] == 6000), f'{label}: admission differs: {row}')
        admissions.append(row)
    require(set(node.rpc('getrawmempool')) == resident, f'{label}: dry run changed receiver inventory')
    return {'state': label, 'selected_package_check': decision, 'receiver_entries': readbacks, 'admissions': admissions}


def run():
    with tempfile.TemporaryDirectory(prefix='sitoshi-receiver-restart-') as workspace:
        datadir = Path(workspace) / 'receiver'
        datadir.mkdir()
        journal = Path(workspace) / 'wallet-journal.json'
        node = Receiver(datadir)
        try:
            node.start(True)
            version = node.rpc('getnetworkinfo')
            require(280000 <= version['version'] < 290000, 'requires Bitcoin Core 28.x')
            bids = make_fixture(node, journal)
            tip = node.rpc('getbestblockhash')
            both = ('parent', 'child')
            rows = [check_state(node, journal, bids, 'before_shutdown', both, tip)]
            node.rpc('savemempool')
            node.stop()
            node.start(True)
            rows.append(check_state(node, journal, bids, 'restart_with_saved_pool', both, tip))
            node.stop()
            node.start(False)
            rows.append(check_state(node, journal, bids, 'restart_without_saved_pool', (), tip))
            records = json.loads(journal.read_text(encoding='utf-8'))
            for name, expected in [('parent', ('parent',)), ('child', both)]:
                record = records[name]
                require(node.rpc('sendrawtransaction', record['hex']) == record['txid'], 'journal replay failed')
                rows.append(check_state(node, journal, bids, f'{name}_replayed', expected, tip))
        finally:
            node.stop()
    return {'result': 'PASS', 'core': version['subversion'], 'chain_tip': tip,
            'selected_records': {name: {k: v for k, v in record.items() if k != 'hex'} for name, record in records.items()},
            'states': rows, 'verify_cmd': VERIFY,
            'scope': 'One isolated receiver, clean restarts, confirmed Taproot funding and fixed signed replacements. Admission is observed at each snapshot. RB7 quote arithmetic and remote endpoint authentication are outside this test.'}


if __name__ == '__main__':
    result = run()
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=OUTPUT.parent, delete=False) as temp:
        json.dump(result, temp, indent=2)
        temp.write('\n')
    os.replace(temp.name, OUTPUT)
    print(json.dumps({'result': result['result'], 'core': result['core'], 'dataset': OUTPUT.name,
                      'states': [{'state': row['state'], 'journal': row['selected_package_check'],
                                  'admitted_fees_sat': [a['fee_sat'] for a in row['admissions'] if a['allowed']]}
                                 for row in result['states']]}))
