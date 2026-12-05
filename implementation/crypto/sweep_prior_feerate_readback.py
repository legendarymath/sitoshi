"""Check an offline replacement quote against one direct conflict in Bitcoin Core 28.

Both wallets spend confirmed P2TR key-path outputs. The held transaction has no
children or fee prioritisation. All candidate PSBTs are signed before the held
transaction is broadcast, as on an offline signer preparing alternatives.
"""
import itertools
import json
import os
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal

SAT = 100_000_000
MODES = ('DEFAULT', 'ALL')
OWNERS = ('alice', 'bob')
ORDERS = (OWNERS, tuple(reversed(OWNERS)))
SIZES = {('DEFAULT', 'DEFAULT'): 801, ('DEFAULT', 'ALL'): 804,
         ('ALL', 'DEFAULT'): 802, ('ALL', 'ALL'): 805}


def check(condition, message):
    if not condition:
        raise RuntimeError(str(message))


def binary(env, name):
    path = os.environ.get(env) or shutil.which(name)
    if not path:
        raise RuntimeError(f'Set {env} to the Core 28 {name} executable')
    return path


def amount(sats):
    whole, fraction = divmod(sats, SAT)
    return f'{whole}.{fraction:08d}'


def ceil_div(n, d):
    return (n + d - 1) // d


def quote(prior_fee, prior_vb, new_vb):
    # Fixture rates are exactly 5000 sat/kvB minimum and 1000 sat/kvB incremental.
    # Both prior rates are integral sat/vB. Each new transaction is below 1000 vB,
    # so one sat above rate equality also clears one integer sat/kvB of precision.
    prior_sat_kvb = prior_fee * 1000 // prior_vb
    return max(5 * new_vb, prior_fee + new_vb,
               ceil_div((prior_sat_kvb + 1) * new_vb, 1000))


def fund(rpc, mining_addr):
    addresses = [(owner, rpc(owner, 'getnewaddress', '', 'bech32m'))
                 for owner, n in zip(OWNERS, (3, 10)) for _ in range(n)]
    txid = rpc('fund', 'sendmany', '', {addr: amount(1_000_000) for _, addr in addresses})
    rpc(None, 'generatetoaddress', 1, mining_addr)
    raw = rpc('fund', 'gettransaction', txid)['hex']
    outputs = rpc(None, 'decoderawtransaction', raw)['vout']
    by_address = {v['scriptPubKey'].get('address'): v for v in outputs}
    inputs = []
    total = 0
    for _, addr in addresses:
        v = by_address[addr]
        sats = v['value'] * SAT
        check(sats == 1_000_000, 'unexpected funding amount')
        total += int(sats)
        inputs.append({'txid': txid, 'vout': v['n'], 'sequence': 4294967293})
    return inputs, total, [owner for owner, _ in addresses]


def prepare(rpc, inputs, total, owners, destination, fee, modes, order):
    psbt = rpc(None, 'createpsbt', inputs, [{destination: amount(total - fee)}])
    psbt = rpc(None, 'utxoupdatepsbt', psbt)
    mode = dict(zip(OWNERS, modes))
    for owner in order:
        psbt = rpc(owner, 'walletprocesspsbt', psbt, True, mode[owner])['psbt']
    signed = rpc(None, 'finalizepsbt', psbt)
    check(signed['complete'], ('incomplete', modes, order))
    tx = rpc(None, 'decoderawtransaction', signed['hex'])
    check(len(tx['vin']) == len(inputs) and len(tx['vout']) == 1, 'changed layout')
    out = tx['vout'][0]
    check(out['scriptPubKey']['address'] == destination and out['value'] * SAT == total - fee,
          'signed recipient or fee changed')
    for owner, prev, vin in zip(owners, inputs, tx['vin']):
        check(all(vin[k] == prev[k] for k in ('txid', 'vout', 'sequence')), 'changed input')
        witness = vin['txinwitness']
        check(len(witness) == 1, 'expected key-path witness')
        sig = bytes.fromhex(witness[0])
        ok = len(sig) == 64 if mode[owner] == 'DEFAULT' else len(sig) == 65 and sig[-1] == 1
        check(ok, ('unexpected sighash', owner, mode[owner]))
    check(tx['vsize'] == SIZES[modes], ('size readback', modes, tx['vsize']))
    return signed['hex'], tx['txid']


def history(rpc, mining_addr, rate):
    inputs, total, owners = fund(rpc, mining_addr)
    dest = rpc('fund', 'getnewaddress', '', 'bech32m')
    old_modes = ('DEFAULT', 'DEFAULT')
    old_vb = SIZES[old_modes]
    prior = old_vb * rate
    hi = max(SIZES.values())
    def sign(fee, modes, order):
        return prepare(rpc, inputs, total, owners, dest, fee, modes, order)
    old_hex, old_id = sign(prior, old_modes, OWNERS)
    cases = []
    for modes, vb in SIZES.items():
        exact = quote(prior, old_vb, vb)
        blind = quote(prior, old_vb, hi)
        labels = {'absolute_step_at_max_size': prior + hi, 'below_exact': exact - 1,
                  'exact': exact, 'unknown_modes': blind}
        for order in ORDERS:
            # Identical fees share a signed candidate within this mode/order pair.
            signatures = {fee: sign(fee, modes, order) for fee in sorted(set(labels.values()))}
            cases.append((modes, order, vb, exact, labels, signatures))
    check(rpc(None, 'sendrawtransaction', old_hex) == old_id, 'prior broadcast mismatch')
    entry = rpc(None, 'getmempoolentry', old_id)
    check(entry['vsize'] == old_vb and entry['fees']['modified'] * SAT == prior
          and entry['descendantcount'] == 1, 'unexpected prior state')
    rows = []
    for modes, order, vb, exact, labels, signatures in cases:
        decisions = {}
        for fee, (raw, txid) in signatures.items():
            reply = rpc(None, 'testmempoolaccept', [raw])[0]
            decisions[fee] = (reply['allowed'], reply.get('reject-reason'))
            check(reply['txid'] == txid and reply['allowed'] == (fee >= exact),
                  {'prior_sat': prior, 'prior_vb': old_vb, 'modes': modes, 'order': order,
                   'signed_vb': vb, 'fee_sat': fee, 'quote_sat': exact, 'core': reply})
        rows.append({'modes': list(modes), 'signing_order': list(order), 'signed_vb': vb,
                     'checks': {k: {'sat': f, 'allowed': decisions[f][0], 'reason': decisions[f][1]}
                                for k, f in labels.items()}})
    check(rpc(None, 'getrawmempool') == [old_id], 'dry runs changed the peer history')
    modes, _, _, _, labels, signatures = cases[-1]
    check(modes == ('ALL', 'ALL'), 'expected largest signed fixture')
    raw, txid = signatures[labels['exact']]
    check(rpc(None, 'sendrawtransaction', raw) == txid, 'replacement broadcast mismatch')
    block = rpc(None, 'generatetoaddress', 1, mining_addr)[0]
    mined = rpc(None, 'getblock', block, 1)['tx']
    check(txid in mined and old_id not in mined, 'replacement mining mismatch')
    return {'prior_fee_sat': prior, 'prior_vb': old_vb, 'prior_txid': old_id,
            'mined_replacement_txid': txid, 'block': block, 'cases': rows}


def main():
    daemon = binary('BITCOIND', 'bitcoind')
    cli = binary('BITCOIN_CLI', 'bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='survey-feerate-') as tmp:
        with socket.socket() as s:
            s.bind(('127.0.0.1', 0))
            port = s.getsockname()[1]
        base = ['-regtest', f'-datadir={Path(tmp)}', f'-rpcport={port}']
        node = subprocess.Popen([daemon, *base, '-server=1', '-listen=0', '-connect=0',
                                 '-minrelaytxfee=0.00005000', '-incrementalrelayfee=0.00001000',
                                 '-fallbackfee=0.00010000', '-printtoconsole=0'])
        def rpc(wallet, method, *args):
            prefix = [cli, *base, '-rpcwait', '-rpcwaittimeout=30']
            if wallet is not None:
                prefix.append('-rpcwallet=' + wallet)
            args = [a if isinstance(a, str) else json.dumps(a) for a in args]
            p = subprocess.run([*prefix, method, *args], capture_output=True, text=True, timeout=60)
            check(p.returncode == 0, (method, p.stderr.strip()))
            out = p.stdout.strip()
            if out.startswith(('{', '[')):
                return json.loads(out, parse_float=Decimal)
            return out
        try:
            version = rpc(None, 'getnetworkinfo')['version']
            check(280000 <= version < 290000, ('expected Core 28', version))
            mem = rpc(None, 'getmempoolinfo')
            check(mem['mempoolminfee'] * SAT == 5000 and mem['incrementalrelayfee'] * SAT == 1000,
                  'unexpected relay settings')
            for name in ('fund', *OWNERS):
                rpc(None, 'createwallet', name)
            addr = rpc('fund', 'getnewaddress', '', 'bech32m')
            rpc(None, 'generatetoaddress', 101, addr)
            histories = [history(rpc, addr, rate) for rate in (5, 400)]
            rates = [[r['checks']['absolute_step_at_max_size']['allowed'] for r in h['cases']]
                     for h in histories]
            check(all(rates[0]) and not all(rates[1]), 'rate contrast was not observed')
            for h in histories:
                print(json.dumps(h, sort_keys=True), flush=True)
            print(json.dumps({'result': 'PASS', 'core_version': version,
                              'histories': len(histories), 'signer_cases': sum(map(len, rates)),
                              'absolute_step_refusals_by_prior_rate': [r.count(False) for r in rates],
                              'scope': 'one confirmed-input direct conflict, no descendants, fixed peer policy'}))
        finally:
            if node.poll() is None:
                node.terminate()
                try:
                    node.wait(timeout=30)
                except subprocess.TimeoutExpired:
                    node.kill()
                    node.wait()


if __name__ == '__main__':
    main()
