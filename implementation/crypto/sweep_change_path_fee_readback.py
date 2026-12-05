"""Recover cumulative fees from a reviewed parent and a wallet-only change path.

Run with Bitcoin Core 28 bitcoind and bitcoin-cli on PATH. The fixture uses a
fresh private regtest. The trusted starting receipt supplies the reviewed parent
fee and its change outpoint, script and amount. Core decodes the transaction
bytes. The reader needs no per-child fee labels or persistent child fee log.
The displayed total is conditional on this particular path confirming.
"""
import json
import os
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path

SAT = Decimal(100_000_000)


def check(ok, reason):
    if not ok:
        raise RuntimeError(reason)


def sats(value):
    amount = Decimal(str(value)) * SAT
    check(amount == amount.to_integral_value(), 'fractional satoshi')
    return int(amount)


def btc(value):
    return format(Decimal(value) / SAT, '.8f')


class OutsidePath(ValueError):
    pass


def fee_screen(receipt, transactions, wallet_scripts):
    txid, index, change, script, parent_fee = receipt
    if script not in wallet_scripts:
        raise OutsidePath('starting change script is outside the wallet policy')
    original_change = change
    hops = 0
    for tx in transactions:
        if len(tx['vin']) != 1 or len(tx['vout']) != 1:
            raise OutsidePath('each hop must have one input and one wallet return')
        spend = tx['vin'][0]
        if (spend.get('txid'), spend.get('vout')) != (txid, index):
            raise OutsidePath('missing or different change outpoint')
        out = tx['vout'][0]
        if out['n'] != 0 or out['scriptPubKey']['hex'] not in wallet_scripts:
            raise OutsidePath('return script is outside the wallet policy')
        returned = sats(out['value'])
        if not 0 <= returned <= change:
            raise OutsidePath('return exceeds the preceding change')
        last_fee = change - returned
        txid, index, change = tx['txid'], 0, returned
        hops += 1
    if hops == 0:
        raise OutsidePath('missing candidate transaction')
    return {'candidate_txid': txid, 'hops': hops, 'last_fee_sat': last_fee,
            'total_fee_sat': parent_fee + original_change - change,
            'wallet_return_sat': change}


def exercise(rpc):
    rpc('createwallet', 'review')

    def wallet(method, *args):
        return rpc(method, *args, wallet='review')

    def address():
        return wallet('getnewaddress', '', 'bech32m')

    def script(addr):
        return wallet('getaddressinfo', addr)['scriptPubKey']

    def make(inputs, outputs):
        return rpc('createrawtransaction',
                   [{'txid': txid, 'vout': n, 'sequence': 4294967293} for txid, n in inputs],
                   [{addr: btc(value)} for addr, value in outputs])

    def sign(raw):
        signed = wallet('signrawtransactionwithwallet', raw)
        check(signed['complete'], 'fixture signature incomplete')
        return signed['hex']

    def decode(raw):
        return rpc('decoderawtransaction', raw)

    def find_output(tx, spk):
        hits = [out for out in tx['vout'] if out['scriptPubKey']['hex'] == spk]
        check(len(hits) == 1, 'expected one matching output')
        return hits[0]

    def admission_fee(raw):
        row = rpc('testmempoolaccept', [raw])[0]
        check(row['allowed'], f'Core declined fixture: {row}')
        return sats(row['fees']['base'])

    miner, deposit, recipient, change_addr, ret1, ret2 = [address() for _ in range(6)]
    rpc('generatetoaddress', 101, miner)
    funding_id = wallet('sendtoaddress', deposit, btc(1_300_000))
    rpc('generatetoaddress', 1, miner)
    funding = decode(wallet('gettransaction', funding_id)['hex'])
    coin = find_output(funding, script(deposit))
    funding_outpoint = (funding['txid'], coin['n'])
    parent_raw = sign(make([funding_outpoint], [(recipient, 1_000_000), (change_addr, 297_600)]))
    parent = decode(parent_raw)
    parent_fee = admission_fee(parent_raw)
    check(parent_fee == sats(coin['value']) - sum(sats(o['value']) for o in parent['vout']) == 2400,
          'parent receipt disagrees with funding amount')
    rpc('sendrawtransaction', parent_raw)
    change = find_output(parent, script(change_addr))
    root = (parent['txid'], change['n'])
    start_value = sats(change['value'])
    receipt = (*root, start_value, change['scriptPubKey']['hex'], parent_fee)
    owned = {script(addr) for addr in (change_addr, ret1, ret2)}

    def candidate(history, outpoint, addr, value):
        unsigned = make([outpoint], [(addr, value)])
        screen = fee_screen(receipt, [*history, decode(unsigned)], owned)
        raw = sign(unsigned)
        tx = decode(raw)
        check(fee_screen(receipt, [*history, tx], owned) == screen, 'screen changed on signing')
        check(admission_fee(raw) == screen['last_fee_sat'], 'last fee disagrees with Core')
        return raw, tx, screen

    low_raw, low, low_screen = candidate([], root, ret1, start_value - 1600)
    _, sibling, direct = candidate([], root, ret2, start_value - 3330)
    rpc('sendrawtransaction', low_raw)
    low_point = (low['txid'], 0)
    low_return = low_screen['wallet_return_sat']
    _, _, same_end = candidate([low], low_point, ret2, low_return - 1730)
    deep_raw, deep, same_last = candidate([low], low_point, ret2, low_return - 3330)
    check(direct['total_fee_sat'] == same_end['total_fee_sat'] == 5730 and
          direct['wallet_return_sat'] == same_end['wallet_return_sat'] == 294270 and
          direct['candidate_txid'] != same_end['candidate_txid'], 'equal-return paths')
    check(direct['last_fee_sat'] == same_last['last_fee_sat'] == 3330 and
          same_last['total_fee_sat'] - direct['total_fee_sat'] == low_screen['last_fee_sat'],
          'same last fee must retain the earlier child fee')

    # These controls exercise only the path reader. No signature request is made.
    extra_output = decode(make([low_point], [(ret1, 140000), (ret2, 140000)]))
    extra_input = decode(make([low_point, funding_outpoint], [(ret2, 280000)]))
    wrong_index = decode(make([(low['txid'], 1)], [(ret2, 280000)]))
    outside_script = decode(make([low_point], [(recipient, 280000)]))
    controls = {'missing ancestor': [deep], 'sibling substituted': [sibling, deep],
                'wrong output index': [low, wrong_index], 'two outputs': [low, extra_output],
                'two inputs': [low, extra_input], 'unapproved return': [low, outside_script]}
    refused = []
    for label, path in controls.items():
        try:
            fee_screen(receipt, path, owned)
        except OutsidePath:
            refused.append(label)
        else:
            raise RuntimeError(f'path reader accepted {label}')

    rpc('sendrawtransaction', deep_raw)
    block_hash = rpc('generatetoaddress', 1, miner)[0]
    block = rpc('getblock', block_hash, 2)
    mined = {tx['txid']: tx for tx in block['tx']}
    fees = [sats(mined[tx['txid']]['fee']) for tx in (parent, low, deep)]
    check(fees == [2400, 1600, 3330] and sum(fees) == same_last['total_fee_sat'],
          'screen disagrees with mined path fees')
    check(sats(mined[deep['txid']]['vout'][0]['value']) == same_last['wallet_return_sat'],
          'screen disagrees with mined wallet return')
    check(sibling['txid'] not in mined, 'conflicting child included in mined path')
    return {'result': 'PASS', 'core': rpc('getnetworkinfo')['subversion'],
            'direct_child': direct, 'two_hops_equal_return': same_end,
            'two_hops_equal_last_fee': same_last, 'mined_path_fees_sat': fees,
            'refused_paths': refused, 'scope': 'standard Taproot regtest, trusted parent receipt and wallet scripts'}


def main():
    daemon = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    check(daemon, 'bitcoind required on PATH or in BITCOIND')
    cli = os.environ.get('BITCOIN_CLI') or shutil.which('bitcoin-cli') or str(Path(daemon).with_name('bitcoin-cli'))
    with tempfile.TemporaryDirectory(prefix='sitoshi-change-path-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        options = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        node = subprocess.Popen([daemon, *options, '-server=1', '-listen=0', '-connect=0',
                                 '-fallbackfee=0.00002000', '-printtoconsole=0'], stdout=subprocess.DEVNULL)

        def rpc(method, *args, wallet=None):
            cmd = [cli, *options, '-rpcwait', '-rpcwaittimeout=30']
            if wallet:
                cmd.append(f'-rpcwallet={wallet}')
            cmd.extend([method, *(json.dumps(a) if isinstance(a, (dict, list)) else str(a) for a in args)])
            run = subprocess.run(cmd, text=True, capture_output=True, timeout=60)
            check(run.returncode == 0, f'{method}: {run.stderr.strip()}')
            raw = run.stdout.strip()
            return json.loads(raw, parse_float=Decimal) if raw.startswith(('{', '[')) else raw

        try:
            result = exercise(rpc)
        finally:
            if node.poll() is None:
                node.terminate()
            try:
                node.wait(timeout=20)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
