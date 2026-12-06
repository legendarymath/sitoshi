#!/usr/bin/env python3
"""Measure three wallet output layouts on a private Bitcoin Core regtest chain."""
import json
import os
import shutil
import socket
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path

CAP = 1024
FINALITY = 100
LAST = 1
HORIZON = LAST + CAP
RESUME = HORIZON + 1
INPUT_SAT = 1_000_000
PAYMENT_SAT = 600_000
FEE_SAT = 1000
CHANGE_SAT = INPUT_SAT - PAYMENT_SAT - FEE_SAT
RECEIPT_SAT = 330
MODES = ('ordinary', 'separate', 'redirect')
DATA = Path('benchmarks/r811_change_as_horizon_receipt.json')


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def btc(sats):
    return format(Decimal(sats).scaleb(-8), '.8f')


def sat(value):
    converted = Decimal(value).scaleb(8)
    require(converted == converted.to_integral_value(), 'fractional satoshi')
    return int(converted)


def wire_arg(value):
    if isinstance(value, str):
        return value
    return json.dumps(value, separators=(',', ':'))


def make_rpc(datadir, port):
    binary = shutil.which('bitcoin-cli')
    require(binary, 'bitcoin-cli missing from PATH')
    prefix = [binary, '-regtest', f'-datadir={datadir}', f'-rpcport={port}', '-rpcclienttimeout=60']

    def rpc(method, *args, wallet=None, wait=False):
        options = ['-rpcwait', '-rpcwaittimeout=60'] if wait else []
        if wallet is not None:
            options.append('-rpcwallet=' + wallet)
        cmd = prefix + options + [method] + [wire_arg(arg) for arg in args]
        proc = subprocess.run(cmd, capture_output=True, text=True, timeout=125)
        if proc.returncode:
            raise RuntimeError(f'{method}: {proc.stderr.strip()}')
        value = proc.stdout.strip()
        if not value or value == 'null':
            return None
        if value.startswith(('{', '[')):
            return json.loads(value, parse_float=Decimal)
        return value
    return rpc


def new_address(rpc, wallet):
    return rpc('getnewaddress', '', 'bech32m', wallet=wallet)


def external_descriptor(rpc, wallet):
    entries = rpc('listdescriptors', wallet=wallet)['descriptors']
    choices = [e['desc'] for e in entries if e['active'] and not e['internal'] and e['desc'].startswith('tr(')]
    require(len(choices) == 1, 'expected one active public Taproot receive descriptor')
    return choices[0]


def address_at(rpc, descriptor, index):
    return rpc('deriveaddresses', descriptor, [index, index])[0]


def output_at(tx, address):
    matches = [out for out in tx['vout'] if out['scriptPubKey'].get('address') == address]
    require(len(matches) == 1, 'output address missing or duplicated')
    return matches[0]


def sign_one(rpc, wallet, txid, prevout, amounts):
    raw = rpc('createrawtransaction', [{'txid': txid, 'vout': prevout}], amounts)
    signed = rpc('signrawtransactionwithwallet', raw, wallet=wallet)
    require(signed['complete'], 'wallet did not sign the fixture')
    raw = signed['hex']
    tx = rpc('decoderawtransaction', raw)
    require(len(tx['vin']) == 1 and [len(bytes.fromhex(w)) for w in tx['vin'][0]['txinwitness']] == [64], 'expected matched key-path fixture')
    require(tx['size'] == len(bytes.fromhex(raw)), 'serialized size mismatch')
    admission = rpc('testmempoolaccept', [raw])[0]
    require(admission['allowed'], f'mempool admission: {admission}')
    require(sat(admission['fees']['base']) == FEE_SAT, 'fixture fee drift')
    require(rpc('sendrawtransaction', raw) == tx['txid'], 'broadcast txid mismatch')
    return tx


def scan_history(rpc, start, end, epoch_maps):
    # Read mined outputs, including outputs spent later. No wallet credit or UTXO query feeds the scan.
    by_address = {}
    for mode, epoch_map in epoch_maps.items():
        for address, epoch in epoch_map.items():
            require(address not in by_address, 'overlapping fixture receive descriptors')
            by_address[address] = (mode, epoch)
    events = {mode: [] for mode in MODES}
    for height in range(start, end + 1):
        block = rpc('getblock', rpc('getblockhash', height), 2)
        require(block['height'] == height, 'block height mismatch')
        for tx in block['tx']:
            for out in tx['vout']:
                match = by_address.get(out['scriptPubKey'].get('address'))
                if match:
                    mode, epoch = match
                    events[mode].append({'epoch': epoch, 'height': height, 'sat': sat(out['value']), 'txid': tx['txid'], 'vout': out['n']})
    return events


def evaluate(events, tip):
    visible = {e['epoch'] for e in events if e['height'] <= tip and e['sat'] >= RECEIPT_SAT}
    mature = {e['epoch'] for e in events if tip - e['height'] + 1 >= FINALITY and e['sat'] >= RECEIPT_SAT}
    misses = 0
    anchors = []
    for epoch in range(LAST, HORIZON + CAP + 1):
        if epoch in visible:
            misses = 0
            if epoch in mature:
                anchors.append(epoch)
        else:
            misses += 1
        if misses == CAP:
            break
    require(misses == CAP, 'descriptor range exhausted before discovery stopped')
    last_final = max(anchors, default=0)
    return {'scan_stop': epoch, 'finalized_anchor': last_final, 'session_resume_epoch': RESUME, 'session_resume_allowed': RESUME <= last_final + CAP}


def experiment(rpc):
    chain = rpc('getblockchaininfo', wait=True)
    require(chain['chain'] == 'regtest' and chain['blocks'] == 0, 'expected fresh private regtest')
    node = rpc('getnetworkinfo')
    for name in ('payer', 'payee', *MODES):
        rpc('createwallet', name)
    # The redirect wallet signs a later stock spend from its derived index H.
    rpc('keypoolrefill', HORIZON + 2, wallet='redirect')
    miner = new_address(rpc, 'payer')
    rpc('generatetoaddress', 101, miner)
    descriptors = {mode: external_descriptor(rpc, mode) for mode in MODES}
    last = {m: address_at(rpc, descriptors[m], LAST) for m in MODES}
    horizon = {m: address_at(rpc, descriptors[m], HORIZON) for m in MODES}
    sources = {m: new_address(rpc, 'payer') for m in MODES}
    funding_outputs = {a: btc(INPUT_SAT) for a in sources.values()}
    funding_outputs.update({a: btc(RECEIPT_SAT) for a in last.values()})
    funding_id = rpc('sendmany', '', funding_outputs, wallet='payer')
    birthday_hash = rpc('generatetoaddress', 1, miner)[0]
    birthday = rpc('getblockheader', birthday_hash)['height']
    funding = rpc('decoderawtransaction', rpc('gettransaction', funding_id, wallet='payer')['hex'])
    payee = new_address(rpc, 'payee')
    sweeps = {}
    rows = {}
    for mode in MODES:
        prevout = output_at(funding, sources[mode])
        require(sat(prevout['value']) == INPUT_SAT, 'funding amount mismatch')
        normal_change = rpc('getrawchangeaddress', 'bech32m', wallet='payer')
        amounts = {payee: btc(PAYMENT_SAT)}
        if mode == 'separate':
            amounts[normal_change] = btc(CHANGE_SAT - RECEIPT_SAT)
            amounts[horizon[mode]] = btc(RECEIPT_SAT)
        else:
            change_address = horizon[mode] if mode == 'redirect' else normal_change
            amounts[change_address] = btc(CHANGE_SAT)
        tx = sign_one(rpc, 'payer', funding_id, prevout['n'], amounts)
        require(sat(output_at(tx, payee)['value']) == PAYMENT_SAT, 'payee value drift')
        require(all(o['scriptPubKey']['type'] == 'witness_v1_taproot' for o in tx['vout']), 'unmatched output types')
        sweeps[mode] = tx
        rows[mode] = {'txid': tx['txid'], 'outputs': len(tx['vout']), 'serialized_B': tx['size'], 'weight_WU': tx['weight'], 'vsize': tx['vsize'], 'fee_sat': FEE_SAT}
    sweep_hash = rpc('generatetoaddress', 1, miner)[0]
    mined = rpc('getblock', sweep_hash, 2)
    mined_weight = {tx['txid']: tx['weight'] for tx in mined['tx']}
    for mode, row in rows.items():
        require(mined_weight.get(row['txid']) == row['weight_WU'], 'mined sweep missing or weight mismatch')
        row['incremental_WU'] = row['weight_WU'] - rows['ordinary']['weight_WU']
        row['incremental_B'] = row['serialized_B'] - rows['ordinary']['serialized_B']
        expected = 43 if mode == 'separate' else 0
        require((row['incremental_B'], row['incremental_WU']) == (expected, 4 * expected), 'unexpected output cost')
    out = output_at(sweeps['redirect'], horizon['redirect'])
    require(sat(out['value']) == CHANGE_SAT, 'redirected change mismatch')
    child = sign_one(rpc, 'redirect', rows['redirect']['txid'], out['n'], {new_address(rpc, 'payee'): btc(CHANGE_SAT - FEE_SAT)})
    child_block = rpc('getblock', rpc('generatetoaddress', 1, miner)[0], 1)
    require(child['txid'] in child_block['tx'] and child_block['height'] == mined['height'] + 1, 'redirected change not spent at depth two')
    require(rpc('gettxout', rows['redirect']['txid'], out['n'], False) is None, 'spent output still in confirmed UTXO set')
    tips = {}
    for depth, count in ((99, 97), (100, 1)):
        tip_hash = rpc('generatetoaddress', count, miner)[-1]
        tips[depth] = rpc('getblockheader', tip_hash)['height']
        require(rpc('getblockheader', sweep_hash)['confirmations'] == depth, 'depth boundary mismatch')
    maps = {}
    for mode, desc in descriptors.items():
        addresses = rpc('deriveaddresses', desc, [LAST, HORIZON + CAP])
        maps[mode] = {address: epoch for epoch, address in enumerate(addresses, LAST)}
        require(len(maps[mode]) == HORIZON + CAP - LAST + 1, 'incomplete receive range')
    histories = scan_history(rpc, birthday, tips[100], maps)
    for mode, events in histories.items():
        expected_events = [(LAST, RECEIPT_SAT, funding_id)]
        if mode != 'ordinary':
            amount = RECEIPT_SAT if mode == 'separate' else CHANGE_SAT
            expected_events.append((HORIZON, amount, rows[mode]['txid']))
        require([(e['epoch'], e['sat'], e['txid']) for e in events] == expected_events, 'independent history scan differs from funded outputs')
        require(evaluate(events, birthday)['scan_stop'] == HORIZON, 'initial restore horizon mismatch')
        checks = {}
        for depth, tip in tips.items():
            state = evaluate(events, tip)
            should_open = mode != 'ordinary' and depth == 100
            require(state['session_resume_allowed'] == should_open, 'unexpected session issuance decision')
            require(state['finalized_anchor'] == (HORIZON if should_open else LAST), 'unexpected finalized anchor')
            checks[str(depth)] = state
        rows[mode].update(history=events, depth_checks=checks)
    return {'status': 'PASS', 'bitcoin_core': node['subversion'], 'chain': chain['chain'], 'cap': CAP, 'finality_blocks': FINALITY, 'initial_last_funded_epoch': LAST, 'initial_horizon': HORIZON, 'payment_sat': PAYMENT_SAT, 'input_sat': INPUT_SAT, 'change_sat': CHANGE_SAT, 'rows': rows, 'redirect_spend_txid': child['txid'], 'scope': 'Output layout and confirmed-history discovery on stock P2TR. Epoch scripts are isolated HD descriptor fixtures. Opening eligibility is wallet policy evaluated for the original restore session. Redirect assumes sufficient wallet-owned change and puts that entire amount on the quarantined address. PQ escape spending, a second restore session, and additional address-linkage costs are outside the measurement.'}


def main():
    binary = shutil.which('bitcoind')
    require(binary, 'bitcoind missing from PATH')
    with tempfile.TemporaryDirectory(prefix='r811-change-') as work:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        rpc = make_rpc(work, port)
        args = [binary, '-regtest', f'-datadir={work}', f'-rpcport={port}', '-listen=0', '-connect=0', '-dnsseed=0', '-server=1', '-keypool=8', '-fallbackfee=0.00010000', '-minrelaytxfee=0.00001000', '-dustrelayfee=0.00003000', '-printtoconsole=0']
        proc = subprocess.Popen(args)
        try:
            result = experiment(rpc)
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                    proc.wait(timeout=30)
                finally:
                    if proc.poll() is None:
                        proc.kill()
                        proc.wait()
    DATA.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', dir=DATA.parent, delete=False, encoding='utf-8') as out:
        json.dump(result, out, indent=2, sort_keys=True, allow_nan=False)
        out.write('\n')
        tmp = out.name
    os.replace(tmp, DATA)
    print(json.dumps({'status': result['status'], 'dataset': str(DATA), 'rows': {m: {'weight_WU': r['weight_WU'], 'incremental_WU': r['incremental_WU'], 'resume_allowed': {d: s['session_resume_allowed'] for d, s in r['depth_checks'].items()}} for m, r in result['rows'].items()}}, sort_keys=True))


if __name__ == '__main__':
    main()
