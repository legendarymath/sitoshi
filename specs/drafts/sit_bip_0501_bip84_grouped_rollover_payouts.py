"""SIT-BIP-0501 wallet draft: full-value rollover to a shared destination.

An owner may authorize several confirmed native P2WPKH deposits for one
wallet-verified destination. Before signing, the wallet resolves its selected
outpoints, rejects duplicates, and checks that its destination receives the
sum of their face values. Different owners retain separate destinations.
The parties agree on the exact ordered output vector, including sponsor
change, transaction version, locktime and each owner's sequence.

Each owner signs its own input with BIP143 ALL|ANYONECANPAY (0x81) against
that vector. The transferable record consists of the outpoint, sequence and
ordinary P2WPKH witness [DER signature || 0x81, compressed public key]. The
coordinator may reorder the input records. It must copy the output vector
byte for byte. A sponsor resolves every prevout, checks its change script,
change amount and exact fee, then signs the assembled payment with ALL.
Changing sponsor change requires new owner signatures. An offline signing
request whose outputs exceed its single input needs a wallet that understands
this protocol and checks the owner's full selection and approved payout.

The control uses T2754's SINGLE|ANYONECANPAY (0x83) pairing and one payout
per deposit. Both schedules use the same prevouts, funds, destinations, fee
and change. Native P2TR destinations are stock-Core transport controls.
Production PQ protection requires an activated, wallet-verified destination.
The starting coins retain their ordinary spending conditions until confirmed.
"""

import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
from decimal import Decimal
from pathlib import Path


SEQ = 0xfffffffd
FEE = 4500
SPONSOR_VALUE = 100000
CHANGE = SPONSOR_VALUE - FEE
SAT = Decimal(100000000)


def check(condition, message):
    if not condition:
        raise ValueError(message)


def compact(n):
    # All counts and item lengths in this fixed-size fixture fit one byte.
    check(0 <= n < 253, 'fixture CompactSize out of range')
    return bytes([n])


def field(data):
    return compact(len(data)) + data


def wire(inputs, outputs, witnesses=None):
    raw = bytearray(struct.pack('<i', 2))
    if witnesses is not None:
        check(len(witnesses) == len(inputs), 'missing witness slot')
        raw.extend(b'\x00\x01')
    raw.extend(compact(len(inputs)))
    for txid, index in inputs:
        raw.extend(bytes.fromhex(txid)[::-1])
        raw.extend(struct.pack('<I', index) + b'\x00' + struct.pack('<I', SEQ))
    raw.extend(compact(len(outputs)))
    for value, script in outputs:
        raw.extend(struct.pack('<Q', value) + field(bytes.fromhex(script)))
    if witnesses is not None:
        for stack in witnesses:
            raw.extend(compact(len(stack)))
            for item in stack:
                raw.extend(field(bytes.fromhex(item)))
    raw.extend(struct.pack('<I', 0))
    return raw.hex()


class Core:
    def __init__(self, directory):
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        args = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        self.cli = [os.environ.get('BITCOIN_CLI', 'bitcoin-cli'), *args]
        self.proc = subprocess.Popen([
            os.environ.get('BITCOIND', 'bitcoind'), *args, '-server=1',
            '-listen=0', '-discover=0', '-persistmempool=0', '-fallbackfee=0.0002',
            '-printtoconsole=0'])

    def rpc(self, method, *params, wallet=None, wait=False):
        cmd = self.cli.copy()
        if wait:
            cmd += ['-rpcwait', '-rpcwaittimeout=45']
        if wallet is not None:
            cmd.append('-rpcwallet=' + wallet)
        cmd.append(method)
        for param in params:
            cmd.append(param if isinstance(param, str) else json.dumps(param))
        run = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
        if run.returncode:
            raise RuntimeError(method + ': ' + run.stderr.strip())
        out = run.stdout.strip()
        if out.startswith(('{', '[')) or out in ('true', 'false', 'null'):
            return json.loads(out, parse_float=Decimal)
        return out

    def stop(self):
        if self.proc.poll() is None:
            try:
                self.rpc('stop')
                self.proc.wait(timeout=30)
            finally:
                if self.proc.poll() is None:
                    self.proc.kill()
                    self.proc.wait()


def sats(value):
    exact = Decimal(value) * SAT
    check(exact == int(exact), 'fractional satoshi')
    return int(exact)


def address(core, wallet, kind):
    addr = core.rpc('getnewaddress', '', kind, wallet=wallet)
    info = core.rpc('getaddressinfo', addr, wallet=wallet)
    return addr, info['scriptPubKey']


def authorize(core, row, outputs, grouped):
    mode, suffix = ('ALL|ANYONECANPAY', 0x81) if grouped else ('SINGLE|ANYONECANPAY', 0x83)
    unsigned = wire([row['outpoint']], outputs)
    signed = core.rpc('signrawtransactionwithwallet', unsigned, [], mode, wallet=row['wallet'])
    check(signed['complete'], 'owner signature incomplete')
    vin = core.rpc('decoderawtransaction', signed['hex'])['vin'][0]
    stack = vin['txinwitness']
    check(len(stack) == 2 and len(bytes.fromhex(stack[1])) == 33, 'unexpected owner witness')
    check(bytes.fromhex(stack[0])[-1] == suffix, 'wrong BIP143 hash type')
    if grouped:
        def verifies(vector):
            tx = wire([row['outpoint']], vector, [stack])
            # An empty keystore checks the supplied authorization without re-signing.
            return core.rpc('signrawtransactionwithkey', tx, [])['complete']
        check(verifies(outputs), 'unchanged owner authorization failed')
        for index, (value, script) in enumerate(outputs):
            edited = outputs.copy()
            edited[index] = (value - 1, script)
            check(not verifies(edited), 'owner authorized changed amount')
        check(not verifies(list(reversed(outputs))), 'owner authorized reordered payouts')
    return stack


def make_payment(core, rows, sponsor, destinations, change_script, grouped):
    selected = [r['outpoint'] for r in rows] + [sponsor]
    check(len(set(selected)) == len(selected), 'duplicate funding outpoint')
    totals = {w: 0 for w in destinations}
    input_values = []
    for row in rows:
        coin = core.rpc('gettxout', *row['outpoint'], False)
        check(coin and coin['confirmations'] > 0, 'missing confirmed deposit')
        check(coin['scriptPubKey']['hex'] == row['source_script'], 'wrong deposit script')
        value = sats(coin['value'])
        check(value == row['value'], 'deposit value mismatch')
        totals[row['wallet']] += value
        input_values.append(value)
    sponsor_coin = core.rpc('gettxout', *sponsor, False)
    check(sponsor_coin and sats(sponsor_coin['value']) == SPONSOR_VALUE, 'sponsor coin mismatch')
    check(core.rpc('getaddressinfo', sponsor_coin['scriptPubKey']['address'], wallet='sponsor')['ismine'], 'foreign sponsor coin')
    check(len(set([*destinations.values(), change_script])) == len(destinations) + 1, 'ambiguous payout script')
    order = [2, 0, 1]
    if grouped:
        outputs = [(totals[w], destinations[w]) for w in ('alice', 'bob')]
    else:
        outputs = [(rows[i]['value'], destinations[rows[i]['wallet']]) for i in order]
    outputs.append((CHANGE, change_script))
    for wallet, script in destinations.items():
        check(sum(v for v, s in outputs if s == script) == totals[wallet], 'owner loses face value')
    owner_witnesses = []
    for i, row in enumerate(rows):
        template = outputs if grouped else [(row['value'], destinations[row['wallet']])]
        owner_witnesses.append(authorize(core, row, template, grouped))
    inputs = [rows[i]['outpoint'] for i in order] + [sponsor]
    stacks = [owner_witnesses[i] for i in order]
    partial = wire(inputs, outputs, stacks + [[]])
    check(outputs[-1] == (CHANGE, change_script), 'unexpected sponsor change')
    check(sum(input_values) + SPONSOR_VALUE - sum(v for v, _ in outputs) == FEE, 'unexpected sponsor fee')
    signed = core.rpc('signrawtransactionwithwallet', partial, [], 'ALL', wallet='sponsor')
    check(signed['complete'], 'assembled transaction failed script verification')
    decoded = core.rpc('decoderawtransaction', signed['hex'])
    check([v['txinwitness'] for v in decoded['vin'][:-1]] == stacks, 'owner witness changed')
    check(bytes.fromhex(decoded['vin'][-1]['txinwitness'][0])[-1] == 1, 'wrong sponsor hash type')
    check([(sats(o['value']), o['scriptPubKey']['hex']) for o in decoded['vout']] == outputs, 'output mismatch')
    policy = core.rpc('testmempoolaccept', [signed['hex']])[0]
    check(policy['allowed'] and sats(policy['fees']['base']) == FEE, 'mempool or fee check failed')
    stripped = len(bytes.fromhex(wire(inputs, outputs)))
    witness = len(bytes.fromhex(signed['hex'])) - stripped
    check(4 * stripped + witness == decoded['weight'], 'BIP141 accounting mismatch')
    return signed['hex'], decoded['txid'], outputs, {
        'stripped_B': stripped, 'witness_B_with_marker_flag': witness,
        'payment_WU': decoded['weight'], 'owner_outputs': len(outputs) - 1,
        'owner_totals_sat': totals, 'sponsor_fee_sat': FEE}


def experiment(core):
    version = core.rpc('getnetworkinfo', wait=True)['version']
    for wallet in ('miner', 'alice', 'bob', 'sponsor'):
        core.rpc('createwallet', wallet)
    mine, _ = address(core, 'miner', 'bech32')
    core.rpc('generatetoaddress', 101, mine)
    rows = []
    payments = {}
    for wallet, value in [('alice', 1000000), ('alice', 1010000), ('bob', 1020000), ('sponsor', SPONSOR_VALUE)]:
        addr, script = address(core, wallet, 'bech32')
        payments[addr] = format(Decimal(value) / SAT, '.8f')
        rows.append({'wallet': wallet, 'source_script': script, 'value': value})
    funding = core.rpc('sendmany', '', payments, wallet='miner')
    parent = core.rpc('generatetoaddress', 1, mine)[0]
    fund = core.rpc('getrawtransaction', funding, True, parent)
    for row in rows:
        indices = [o['n'] for o in fund['vout'] if o['scriptPubKey']['hex'] == row['source_script'] and sats(o['value']) == row['value']]
        check(len(indices) == 1, 'ambiguous funding output')
        row['outpoint'] = (funding, indices[0])
    sponsor = rows.pop()['outpoint']
    destinations = {w: address(core, w, 'bech32m')[1] for w in ('alice', 'bob')}
    change_script = address(core, 'sponsor', 'bech32')[1]
    panels = [(name, make_payment(core, rows, sponsor, destinations, change_script, grouped))
              for name, grouped in [('single_per_deposit', False), ('all_per_beneficiary', True)]]
    results = {}
    for name, (raw, txid, outputs, result) in panels:
        check(core.rpc('getbestblockhash') == parent, 'branches do not start at common parent')
        block_hash = core.rpc('generateblock', mine, [raw])['hash']
        block = core.rpc('getblock', block_hash, 1)
        check(block['previousblockhash'] == parent and block['tx'][1:] == [txid], 'wrong confirmed payment')
        for outpoint in [r['outpoint'] for r in rows] + [sponsor]:
            check(core.rpc('gettxout', *outpoint, False) in ('', None), 'funding coin still present')
        for i, (value, script) in enumerate(outputs):
            coin = core.rpc('gettxout', txid, i, False)
            check(coin and sats(coin['value']) == value and coin['scriptPubKey']['hex'] == script, 'confirmed payout mismatch')
        result['block_WU'] = block['weight']
        results[name] = result
        if name == 'single_per_deposit':
            core.rpc('invalidateblock', block_hash)
    base, group = results['single_per_deposit'], results['all_per_beneficiary']
    stripped_saved = base['stripped_B'] - group['stripped_B']
    weight_saved = base['payment_WU'] - group['payment_WU']
    output_bytes = len(bytes.fromhex(destinations['alice'])) + 9
    check(stripped_saved == output_bytes and weight_saved > 0, 'grouping did not remove one payout')
    check(weight_saved == 4 * output_bytes + base['witness_B_with_marker_flag'] - group['witness_B_with_marker_flag'], 'unexplained weight difference')
    print(json.dumps({'status': 'verified', 'core_version': version, 'panels': results,
          'payment_WU_saved': weight_saved, 'stripped_B_saved': stripped_saved,
          'scope': 'Confirmed stock-Core wallet transactions with P2TR control destinations. PQ destination enforcement, exposed-key priority and first-connection CPU remain open.'}, sort_keys=True))


if __name__ == '__main__':
    for variable, binary in [('BITCOIND', 'bitcoind'), ('BITCOIN_CLI', 'bitcoin-cli')]:
        check(shutil.which(os.environ.get(variable, binary)), binary + ' unavailable')
    with tempfile.TemporaryDirectory(prefix='sitoshi-grouped-payouts-') as directory:
        core = Core(str(Path(directory).resolve()))
        try:
            experiment(core)
        finally:
            core.stop()
