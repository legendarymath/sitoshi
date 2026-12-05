"""Compare one signed, fee-capped Taproot sweep across three Core 28 mempool histories."""
import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'sweep_r55_prior_fee_boundary.json'
VERIFY = 'python3 -E implementation/regtest/sweep_r55_prior_fee_boundary.py'
SIZE = 1597
CAP = 9588
DEPOSIT = 1_000_000
COIN = 100_000_000
WALLET = 'priorfee'


def sats(value):
    amount = Decimal(str(value)) * COIN
    assert amount == amount.to_integral_value()
    return int(amount)


def btc(value):
    return format(Decimal(value) / COIN, '.8f')


def binary(name):
    found = shutil.which(name)
    if found:
        return found
    for root in (Path('/opt'), Path('/workspace'), Path('/tmp'), Path('/usr/local')):
        for path in sorted(root.glob('bitcoin*/bin/' + name)):
            if os.access(path, os.X_OK):
                return str(path)
    raise FileNotFoundError(name)


class Node:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        self.base = ['-regtest', '-datadir=' + str(directory), '-rpcport=' + str(port)]
        self.cli = binary('bitcoin-cli')
        self.daemon = binary('bitcoind')

    def call(self, method, *args, wallet=False, check=True):
        cmd = [self.cli, *self.base, '-rpcclienttimeout=30']
        if wallet:
            cmd.append('-rpcwallet=' + WALLET)
        return subprocess.run([*cmd, method, *map(str, args)], text=True, capture_output=True,
                              timeout=40, check=check)

    def raw(self, method, *args, **kwargs):
        return self.call(method, *args, **kwargs).stdout.strip()

    def obj(self, method, *args, **kwargs):
        return json.loads(self.raw(method, *args, **kwargs), parse_float=Decimal)

    @contextmanager
    def session(self):
        flags = ['-server=1', '-listen=0', '-connect=0', '-discover=0', '-persistmempool=0',
                 '-minrelaytxfee=0.00005000', '-incrementalrelayfee=0.00001000',
                 '-fallbackfee=0.00010000', '-printtoconsole=0']
        proc = subprocess.Popen([self.daemon, *self.base, *flags])
        try:
            subprocess.run([self.cli, *self.base, '-rpcwait', '-rpcwaittimeout=30', 'getblockcount'],
                           capture_output=True, check=True, timeout=40)
            yield
        finally:
            if proc.poll() is None:
                try:
                    self.call('stop', check=False)
                    proc.wait(timeout=20)
                finally:
                    if proc.poll() is None:
                        proc.kill()
                        proc.wait()


def make_fixture(node):
    node.raw('createwallet', WALLET)

    def address():
        return node.raw('getnewaddress', '', 'bech32m', wallet=True)

    miner = address()
    node.raw('generatetoaddress', 101, miner)
    deposits = {address(): btc(DEPOSIT) for _ in range(13)}
    funding = node.raw('sendmany', '', json.dumps(deposits), wallet=True)
    node.raw('generatetoaddress', 1, miner)
    coins = [u for u in node.obj('listunspent', 1, 9999999, json.dumps(list(deposits)), wallet=True)
             if u['txid'] == funding]
    assert len(coins) == 13 and {u['address'] for u in coins} == set(deposits)
    assert all(sats(u['amount']) == DEPOSIT for u in coins)
    inputs = [{'txid': funding, 'vout': u['vout'], 'sequence': 4294967293}
              for u in sorted(coins, key=lambda u: u['vout'])]
    receivers = {address(): btc(400_000) for _ in range(18)}
    change = address()
    total = len(inputs) * DEPOSIT

    def sign(fee, padding):
        assert 0 < fee <= CAP and 2 <= padding <= 75
        outputs = {**receivers, change: btc(total - 400_000 * len(receivers) - fee),
                   'data': bytes(padding).hex()}
        unsigned = node.raw('createrawtransaction', json.dumps(inputs), json.dumps(outputs))
        signed = node.obj('signrawtransactionwithwallet', unsigned, wallet=True)
        assert signed['complete']
        tx = node.obj('decoderawtransaction', signed['hex'])
        assert [(i['txid'], i['vout'], i['sequence']) for i in tx['vin']] == [
            (i['txid'], i['vout'], i['sequence']) for i in inputs]
        assert total - sum(sats(o['value']) for o in tx['vout']) == fee
        return {'txid': tx['txid'], 'wtxid': tx['hash'], 'hex': signed['hex'],
                'vsize': tx['vsize'], 'weight': tx['weight'], 'fee_sat': fee}

    probe_padding = 16
    padding = probe_padding + SIZE - sign(CAP, probe_padding)['vsize']
    fees = (CAP - SIZE, CAP - SIZE + 1, CAP)
    fixture = {fee: sign(fee, padding) for fee in fees}
    assert all(t['vsize'] == SIZE for t in fixture.values())
    assert len({t['txid'] for t in fixture.values()}) == len(fees)
    return fixture, node.raw('getbestblockhash')


def trial(node, fixture, tip, prior_fee):
    assert node.raw('getbestblockhash') == tip and node.obj('getrawmempool') == []
    info = node.obj('getnetworkinfo')
    pool = node.obj('getmempoolinfo')
    policy = {'minrelay_sat_per_kvb': sats(info['relayfee']),
              'incremental_sat_per_kvb': sats(info['incrementalfee']),
              'mempoolmin_sat_per_kvb': sats(pool['mempoolminfee'])}
    assert 280000 <= info['version'] < 290000, info['subversion']
    assert tuple(policy.values()) == (5000, 1000, 5000), policy
    before = []
    if prior_fee is not None:
        prior = fixture[prior_fee]
        assert node.raw('sendrawtransaction', prior['hex']) == prior['txid']
        before.append(prior['txid'])
        assert sats(node.obj('getmempoolentry', prior['txid'])['fees']['base']) == prior_fee
    assert node.obj('getrawmempool') == before
    candidate = fixture[CAP]
    probe, = node.obj('testmempoolaccept', json.dumps([candidate['hex']]))
    assert probe['txid'] == candidate['txid'] and probe['wtxid'] == candidate['wtxid']
    submission = node.call('sendrawtransaction', candidate['hex'], check=False)
    admitted = submission.returncode == 0
    after = node.obj('getrawmempool')
    observed = {'prior_fee_sat': prior_fee, 'candidate_fee_sat': CAP, 'policy': policy,
                'candidate_wtxid': candidate['wtxid'], 'mempool_before': before, 'mempool_after': after,
                'testmempoolaccept_allowed': probe['allowed'], 'sendrawtransaction_admitted': admitted,
                'probe_reason': probe.get('reject-reason'), 'submission_error': submission.stderr.strip()}
    assert admitted == probe['allowed'], observed
    assert admitted == (prior_fee is None or CAP - prior_fee >= SIZE), observed
    if admitted:
        assert submission.stdout.strip() == candidate['txid'] and after == [candidate['txid']], observed
    else:
        assert after == before and 'fee' in (observed['probe_reason'] or '').lower(), observed
        assert 'fee' in observed['submission_error'].lower(), observed
    entry = node.obj('getmempoolentry', after[0])
    observed['retained_fee_sat'] = sats(entry['fees']['base'])
    assert observed['retained_fee_sat'] == (CAP if admitted else prior_fee), observed
    assert entry['vsize'] == SIZE
    return observed


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-prior-fee-') as directory:
        node = Node(directory)
        with node.session():
            fixture, tip = make_fixture(node)
            version = node.obj('getnetworkinfo')['subversion']
        rows = []
        for prior in (None, CAP - SIZE, CAP - SIZE + 1):
            with node.session():
                rows.append(trial(node, fixture, tip, prior))
    report = {'schema': 'sitoshi/r55-prior-fee-boundary/1', 'result': 'PASS', 'core': version,
              'scope': 'Core 28 local admission of signed standard Taproot size controls for the R5.5 wallet display',
              'chain_tip': tip, 'candidate_ceiling_sat': CAP, 'transactions_by_fee_sat': fixture,
              'trials': rows, 'verify_cmd': VERIFY}
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    payload = (json.dumps(report, sort_keys=True, indent=2) + '\n').encode()
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as tmp:
        tmp.write(payload)
    os.replace(tmp.name, DATASET)
    print(json.dumps({'result': 'PASS', 'core': version, 'dataset': str(DATASET.relative_to(ROOT)),
                      'sha256': hashlib.sha256(DATASET.read_bytes()).hexdigest(),
                      'candidate_wtxid': fixture[CAP]['wtxid'], 'trials': rows}))


if __name__ == '__main__':
    main()
