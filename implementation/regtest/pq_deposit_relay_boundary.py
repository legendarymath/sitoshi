"""Measure funding relay policy on an isolated Core node and price an R6.5 reference input."""

import hashlib
import json
import socket
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'pq_deposit_relay_boundary.json'
FUNDING_FEE_SAT = 1000
HIGH_SAT = 100_000
RATES = (1, 2, 5, 10)
# Profile, wire increment and reference floor from verified Turn 50 stdout.
TURN_50 = (
    ('ML-DSA-44', 2589, 3256),
    ('Falcon-padded-512', 835, 1446),
    ('SLH-DSA-SHA2-128s', 8025, 6721),
)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sat(btc):
    amount = Decimal(str(btc)) * 100_000_000
    require(amount == amount.to_integral_value(), 'fractional satoshi from Core')
    return int(amount)


def le(value, size):
    return value.to_bytes(size, 'little')


def txout(amount, script):
    require(0 <= len(script) < 253, 'fixture requires single-byte script lengths')
    return le(amount, 8) + bytes([len(script)]) + script


def funding_template(coin, amount, script, change_script):
    change = sat(coin['amount']) - amount - FUNDING_FEE_SAT
    require(change > HIGH_SAT, 'insufficient fixture change')
    outpoint = bytes.fromhex(coin['txid'])[::-1] + le(coin['vout'], 4)
    txin = outpoint + b'\x00' + le(0xffffffff, 4)
    outputs = txout(amount, script) + txout(change, change_script)
    return (le(2, 4) + b'\x01' + txin + b'\x02' + outputs + le(0, 4)).hex()


def charged_costs(deposit_sat):
    rows = []
    for name, wire, floor in TURN_50:
        charged = max(wire, floor)
        # Existing transaction weight can have any residue modulo four. Fees use
        # the difference in rounded transaction vsizes, rounded only after summing.
        deltas = [((r + charged + 3) // 4) - ((r + 3) // 4) for r in range(4)]
        require(min(deltas) == charged // 4, 'minimum rounding case missing')
        require(max(deltas) == (charged + 3) // 4, 'maximum rounding case missing')
        fees = []
        for rate in RATES:
            lower = min(deltas) * rate
            fees.append({'sat_per_vB': rate, 'minimum_marginal_fee_sat': lower,
                         'deposit_below_minimum_fee': deposit_sat < lower,
                         'deposit_less_minimum_fee_sat': deposit_sat - lower})
        rows.append({'profile': name, 'turn50_wire_increment_WU': wire,
                     'r65_reference_floor_WU': floor, 'lower_bound_charged_WU': charged,
                     'fees_at_configured_rates': fees})
    return rows


class Core:
    def __init__(self, datadir):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        opts = ['-regtest', f'-datadir={datadir}', f'-rpcport={port}']
        self.cli = ['bitcoin-cli', *opts]
        self.process = subprocess.Popen(['bitcoind', *opts, '-server=1', '-listen=0',
                                         '-connect=0', '-discover=0', '-dnsseed=0',
                                         '-acceptnonstdtxn=0', '-dustrelayfee=0.00003000',
                                         '-minrelaytxfee=0.00001000', '-printtoconsole=0'],
                                        stdout=subprocess.DEVNULL)

    def rpc(self, method, *args, wallet=False, wait=False):
        options = ['-rpcwallet=bench'] if wallet else []
        if wait:
            options += ['-rpcwait', '-rpcwaittimeout=40']
        proc = subprocess.run([*self.cli, *options, method, *map(str, args)],
                              capture_output=True, text=True, timeout=50)
        require(proc.returncode == 0, f'{method}: {proc.stderr.strip()}')
        raw = proc.stdout.strip()
        try:
            return json.loads(raw, parse_float=Decimal)
        except ValueError:
            return raw

    def close(self):
        if self.process.poll() is None:
            self.process.terminate()
            try:
                self.process.wait(timeout=15)
            except subprocess.TimeoutExpired:
                self.process.kill()
                self.process.wait(timeout=10)


def test_output(core, label, coin, script, change_script, control_script):
    observations = {}
    accepted_hex = {}

    def probe(amount, target=script):
        raw = funding_template(coin, amount, target, change_script)
        signed = core.rpc('signrawtransactionwithwallet', raw, wallet=True)
        require(signed['complete'], 'funding signature incomplete')
        result, = core.rpc('testmempoolaccept', json.dumps([signed['hex']]))
        row = {'amount_sat': amount, 'allowed': result['allowed'], 'txid': result['txid']}
        if result['allowed']:
            row.update(vsize=result['vsize'], fee_sat=sat(result['fees']['base']))
            require(row['fee_sat'] == FUNDING_FEE_SAT, 'funding fee changed during search')
        else:
            row['reject_reason'] = result['reject-reason']
        return row, signed['hex']

    def measure(amount):
        if amount not in observations:
            row, raw = probe(amount)
            observations[amount] = row
            if row['allowed']:
                accepted_hex[amount] = raw
        return observations[amount]

    report = {'output_type': label, 'script_hex': script.hex(),
              'funding_prevout': {'txid': coin['txid'], 'vout': coin['vout']}}
    high = measure(HIGH_SAT)
    if not high['allowed']:
        control, _ = probe(HIGH_SAT, control_script)
        require(label == 'P2MR' and control['allowed'], 'high-value funding control failed')
        require(high['reject_reason'] == 'scriptpubkey', f'unexplained refusal: {high}')
        report.update(outcome='script policy rejection at high-value control',
                      same_prevout_p2tr_control=control, probes=[high])
        return report, None

    lo, hi = 0, HIGH_SAT
    require(measure(lo).get('reject_reason') == 'dust', 'expected dust rejection at zero')
    while hi - lo > 1:
        mid = (lo + hi) // 2
        row = measure(mid)
        if row['allowed']:
            hi = mid
        else:
            require(row['reject_reason'] == 'dust', f'unrelated policy rejection: {row}')
            lo = mid
    require(measure(hi + 1)['allowed'], 'successor of boundary failed')
    require(measure(lo).get('reject_reason') == 'dust' and measure(hi)['allowed'],
            'adjacent boundary controls failed')
    sent = core.rpc('sendrawtransaction', accepted_hex[hi])
    require(sent == measure(hi)['txid'], 'broadcast transaction differs from admitted probe')
    report.update(outcome='funding admitted', minimum_relayed_sat=hi,
                  rejected_predecessor_sat=lo, txid=sent,
                  probes=[observations[a] for a in sorted(observations)],
                  r65_reference_comparison=charged_costs(hi))
    return report, sent


def benchmark(core):
    chain = core.rpc('getblockchaininfo', wait=True)
    require(chain['chain'] == 'regtest', 'expected private regtest')
    info = core.rpc('getnetworkinfo')
    require(sat(info['relayfee']) == 1000, 'minimum relay fee differs from fixture')
    core.rpc('createwallet', 'bench')
    mining = core.rpc('getnewaddress', '', 'bech32', wallet=True)
    change = bytes.fromhex(core.rpc('getaddressinfo', mining, wallet=True)['scriptPubKey'])
    taproot = core.rpc('getnewaddress', '', 'bech32m', wallet=True)
    p2tr = bytes.fromhex(core.rpc('getaddressinfo', taproot, wallet=True)['scriptPubKey'])
    require(len(p2tr) == 34 and p2tr[:2] == b'\x51\x20', 'invalid P2TR control')
    # Funding policy sees only the version and commitment. No spend uses this opaque root.
    p2mr = b'\x52\x20' + hashlib.sha256(b'Sitoshi P2MR funding-policy fixture').digest()
    core.rpc('generatetoaddress', 110, mining)
    coins = [u for u in core.rpc('listunspent', 101, wallet=True) if u['spendable']]
    require(len(coins) >= 2, 'missing mature funding outputs')
    rows = []
    submitted = []
    for coin, (label, script) in zip(coins, [('P2TR', p2tr), ('P2MR', p2mr)]):
        row, txid = test_output(core, label, coin, script, change, p2tr)
        rows.append(row)
        if txid is not None:
            submitted.append(txid)
    require(rows[0]['outcome'] == 'funding admitted', 'missing P2TR positive control')
    block_hash, = core.rpc('generatetoaddress', 1, mining)
    mined = core.rpc('getblock', block_hash, 1)['tx']
    require(set(submitted).issubset(mined), 'accepted funding transaction missing from block')
    for row in rows:
        if 'txid' in row:
            utxo = core.rpc('gettxout', row['txid'], 0)
            require(utxo and utxo['confirmations'] == 1, 'funding output unconfirmed')
            require(sat(utxo['value']) == row['minimum_relayed_sat'], 'confirmed value differs')
            require(utxo['scriptPubKey']['hex'] == row['script_hex'], 'confirmed script differs')
            row['confirmation_block'] = block_hash
    return {'core': info['subversion'], 'core_version': info['version'],
            'policy': {'acceptnonstdtxn': False, 'configured_dustrelayfee_sat_per_kvB': 3000,
                       'reported_minrelaytxfee_sat_per_kvB': sat(info['relayfee']),
                       'funding_fee_sat': FUNDING_FEE_SAT}, 'outputs': rows,
            'scope': 'Core tests funding policy and confirms admitted deposits. The fee comparison uses Turn 50 lower bounds for adding a later input to a transaction that already discloses its PQ key. It assumes fees on R6.5 charged vsize. The P2TR amount supplies a current-policy control. No PQ spend is submitted.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-relay-boundary-') as datadir:
        core = Core(datadir)
        try:
            result = benchmark(core)
        finally:
            core.close()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, delete=False) as out:
        json.dump(result, out, indent=2)
        out.write('\n')
    Path(out.name).replace(DATASET)
    for row in result['outputs']:
        print(row['output_type'], row['outcome'], row.get('minimum_relayed_sat'),
              row.get('confirmation_block', ''))
        for profile in row.get('r65_reference_comparison', []):
            print(profile['profile'], profile['fees_at_configured_rates'][0])
    print('PASS', result['core'], DATASET)


if __name__ == '__main__':
    main()
