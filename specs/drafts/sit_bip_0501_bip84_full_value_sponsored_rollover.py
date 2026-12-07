"""SIT-BIP-0501 wallet annex candidate: advance authorization of a full-value move.

An owner authorizes transfer of one native P2WPKH prevout's entire amount to
one exact scriptPubKey. Use transaction version 2, nLockTime 0, empty scriptSig,
nSequence 0xfffffffd and BIP143 SINGLE|ANYONECANPAY (0x83). The signed input
and its output occupy the same index. The signer must obtain the prevout amount
and script from its funding data, match its own key, validate the destination
under the intended active policy, and display unconditional transfer of the
whole coin to that destination. A delivered signature can be broadcast at any
time while the coin remains available, including without its intended sponsor.
It conveys no approval of unrelated inputs, outputs, fee rate or broadcast time.

A coordinator copies each signed witness intact and moves each input together
with its output. A sponsor reviews the assembled transaction, checks the source
and amount of its own coin, its change script, every owner pair and the exact
fee before signing with ALL (0x01). The sponsor is an ordinary fee payer with
no power to redirect an owner's committed payout. Pooling is optional. This
annex uses existing spending rules and creates no new witness-version assignment.

The executable uses generated regtest wallets, synthetic 32-byte destination
programs and isolated chainstate. Its destination fixtures test script/amount
binding and funding weight only. Never use the fixture programs for deposits.
Core validates actual owner and sponsor signatures. The test makes no claim
about later destination spending, relay, confirmation time or exposed-key priority.
"""

import hashlib
import json
import socket
import struct
import subprocess
import tempfile
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path


SEQUENCE = 0xfffffffd
PER_PAYMENT_FEE = 1500
SATOSHIS = 100_000_000


def btc(sats):
    return format(Decimal(sats) / SATOSHIS, '.8f')


def sat(value):
    exact = Decimal(str(value)) * SATOSHIS
    assert exact == int(exact)
    return int(exact)


def u32(n):
    return struct.pack('<I', n)


def small_count(n):
    # Every count and item length in this bounded fixture uses short CompactSize.
    if not 0 <= n < 253:
        raise ValueError('fixture exceeds one-byte CompactSize')
    return bytes([n])


def item(data):
    return small_count(len(data)) + data


@dataclass(frozen=True)
class Coin:
    txid: str
    vout: int
    amount: int
    script: bytes

    def prevtx(self):
        return dict(txid=self.txid, vout=self.vout, amount=btc(self.amount),
                    scriptPubKey=self.script.hex())


@dataclass(frozen=True)
class Ticket:
    coin: Coin
    destination: bytes
    witness: tuple


def serialize(inputs, outputs, stacks):
    assert len(inputs) == len(stacks)
    witness = any(stacks)
    parts = [u32(2), b'\x00\x01' if witness else b'', small_count(len(inputs))]
    for coin in inputs:
        parts.extend((bytes.fromhex(coin.txid)[::-1], u32(coin.vout), b'\x00', u32(SEQUENCE)))
    parts.append(small_count(len(outputs)))
    for amount, script in outputs:
        parts.extend((struct.pack('<Q', amount), item(script)))
    if witness:
        for stack in stacks:
            parts.append(small_count(len(stack)))
            parts.extend(item(value) for value in stack)
    parts.append(u32(0))
    return b''.join(parts).hex()


def row_output(row):
    return sat(row['value']), bytes.fromhex(row['scriptPubKey']['hex'])


def run_panel(rpc):
    def wallet(name, method, *params):
        return rpc(method, *params, wallet=name)

    def address(name):
        return wallet(name, 'getnewaddress', '', 'bech32')

    def script_for(name, addr):
        return bytes.fromhex(wallet(name, 'getaddressinfo', addr)['scriptPubKey'])

    names = ['owner_a', 'owner_b', 'owner_c']
    for name in ['miner', 'sponsor'] + names:
        rpc('createwallet', name)
    miner = address('miner')
    rpc('generatetoaddress', 101, miner)
    sources = [(name, address(name), 1_000_000 + 10_000 * i) for i, name in enumerate(names)]
    sponsor_addr = address('sponsor')
    sources.append(('sponsor', sponsor_addr, 500_000))
    funding = wallet('miner', 'sendmany', '', {addr: btc(amount) for _, addr, amount in sources})
    funding_tip = rpc('generatetoaddress', 1, miner)[0]
    funding_tx = rpc('getrawtransaction', funding, True, funding_tip)
    coins = {}
    for name, addr, amount in sources:
        script = script_for(name, addr)
        assert len(script) == 22 and script[:2] == b'\x00\x14'
        matches = [v['n'] for v in funding_tx['vout'] if row_output(v) == (amount, script)]
        assert len(matches) == 1
        coin = Coin(funding, matches[0], amount, script)
        assert row_output(rpc('gettxout', funding, coin.vout, False)) == (amount, script)
        coins[name] = coin

    def sign(name, raw, inputs, mode):
        signed = wallet(name, 'signrawtransactionwithwallet', raw, [c.prevtx() for c in inputs], mode)
        if not signed['complete']:
            raise ValueError(signed.get('errors', 'incomplete signature set'))
        return signed['hex'], rpc('decoderawtransaction', signed['hex'])

    tickets = []
    for name in names:
        coin = coins[name]
        # Deliberately opaque, regtest-only destinations. No PQ rule is assumed.
        program = hashlib.sha256(('Sitoshi regtest fixture ' + name).encode()).digest()
        destination = b'\x52\x20' + program
        raw = serialize([coin], [(coin.amount, destination)], [()])
        _, tx = sign(name, raw, [coin], 'SINGLE|ANYONECANPAY')
        witness = tuple(bytes.fromhex(s) for s in tx['vin'][0]['txinwitness'])
        assert len(witness) == 2 and witness[0][-1] == 0x83 and len(witness[1]) == 33
        assert row_output(tx['vout'][0]) == (coin.amount, destination)
        tickets.append(Ticket(coin, destination, witness))

    original_sponsor = coins['sponsor']
    change_script = script_for('sponsor', address('sponsor'))
    # Both schedules consume exactly this sponsor coin. Separate payments spend
    # its successive change outputs, so they need no additional fee inventory.
    def assemble(group, sponsor, authorized_fee):
        assert group and authorized_fee == len(group) * PER_PAYMENT_FEE
        assert sponsor.script in (original_sponsor.script, change_script)
        change = sponsor.amount - authorized_fee
        assert change > 0
        inputs = [sponsor] + [t.coin for t in group]
        assert len({(c.txid, c.vout) for c in inputs}) == len(inputs)
        outputs = [(change, change_script)] + [(t.coin.amount, t.destination) for t in group]
        raw = serialize(inputs, outputs, [()] + [t.witness for t in group])
        unsigned = rpc('decoderawtransaction', raw)
        assert unsigned['version'] == 2 and unsigned['locktime'] == 0
        assert [(v['txid'], v['vout']) for v in unsigned['vin']] == [(c.txid, c.vout) for c in inputs]
        assert all(v['sequence'] == SEQUENCE and not v['scriptSig']['hex'] for v in unsigned['vin'])
        assert [row_output(v) for v in unsigned['vout']] == outputs
        assert sum(c.amount for c in inputs) - sum(v for v, _ in outputs) == authorized_fee
        signed, tx = sign('sponsor', raw, inputs, 'ALL')
        assert tx['txid'] == unsigned['txid']
        assert bytes.fromhex(tx['vin'][0]['txinwitness'][0])[-1] == 1
        for i, ticket in enumerate(group, 1):
            assert tx['vin'][i]['txinwitness'] == [s.hex() for s in ticket.witness]
            assert row_output(tx['vout'][i]) == (ticket.coin.amount, ticket.destination)
        return signed, tx, Coin(tx['txid'], 0, change, change_script)

    separate = []
    sponsor = original_sponsor
    for ticket in tickets:
        raw, tx, sponsor = assemble([ticket], sponsor, PER_PAYMENT_FEE)
        separate.append((raw, tx))
    raw, tx, pooled_change = assemble(tickets[::-1], original_sponsor, len(tickets) * PER_PAYMENT_FEE)
    pooled = [(raw, tx)]
    assert (sponsor.amount, sponsor.script) == (pooled_change.amount, pooled_change.script)

    def confirm(schedule, last_change):
        assert rpc('getbestblockhash') == funding_tip
        block_hash = rpc('generateblock', miner, [raw for raw, _ in schedule])['hash']
        assert rpc('getbestblockhash') == block_hash
        block = rpc('getblock', block_hash, 2)
        assert block['previousblockhash'] == funding_tip
        assert [t['hash'] for t in block['tx'][1:]] == [tx['hash'] for _, tx in schedule]
        for c in coins.values():
            assert rpc('gettxout', c.txid, c.vout, False) is None
        payouts = []
        for _, tx in schedule:
            for out in tx['vout'][1:]:
                final = rpc('gettxout', tx['txid'], out['n'], False)
                payouts.append(row_output(final))
        assert sorted(payouts) == sorted((t.coin.amount, t.destination) for t in tickets)
        assert row_output(rpc('gettxout', last_change.txid, 0, False)) == (last_change.amount, change_script)
        assert sum(c.amount for c in coins.values()) - last_change.amount - sum(a for a, _ in payouts) == len(tickets) * PER_PAYMENT_FEE
        for _, tx in schedule[:-1]:
            assert rpc('gettxout', tx['txid'], 0, False) is None
        return block_hash, {'payment_tx_WU': [tx['weight'] for tx in block['tx'][1:]],
                            'sum_payment_WU': sum(tx['weight'] for tx in block['tx'][1:]),
                            'whole_block_WU': block['weight']}

    first_hash, baseline = confirm(separate, sponsor)
    rpc('invalidateblock', first_hash)
    assert rpc('getbestblockhash') == funding_tip
    for c in coins.values():
        assert row_output(rpc('gettxout', c.txid, c.vout, False)) == (c.amount, c.script)
    _, pooled_result = confirm(pooled, pooled_change)
    saved = baseline['sum_payment_WU'] - pooled_result['sum_payment_WU']
    assert saved > 0
    return {'status': 'verified', 'core_version': rpc('getnetworkinfo')['version'],
            'owners': len(tickets), 'unchanged_owner_witnesses_per_schedule': len(tickets),
            'owner_payout_sat': [t.coin.amount for t in tickets], 'owner_fee_sat': 0,
            'sponsor_fee_sat_per_schedule': original_sponsor.amount - pooled_change.amount,
            'separate': baseline, 'pooled': pooled_result, 'payment_WU_saved': saved,
            'scope': 'Stock Core first confirmation on alternative regtest branches. Destination authorization, fee-market inclusion, exposed-key priority and R6.5 CPU are outside this result.'}


def main():
    with tempfile.TemporaryDirectory(prefix='sitoshi-rollover-') as directory:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        options = ['-regtest', '-datadir=' + directory, '-rpcport=' + str(port)]
        with Path(directory, 'core-console.log').open('w') as log:
            process = subprocess.Popen(['bitcoind', *options, '-listen=0', '-connect=0', '-dnsseed=0',
                                        '-discover=0', '-fallbackfee=0.0002', '-printtoconsole=1'],
                                       stdout=log, stderr=subprocess.STDOUT)
            def rpc(method, *args, wallet=None):
                cmd = ['bitcoin-cli', *options, '-rpcwait', '-rpcwaittimeout=30']
                if wallet is not None:
                    cmd.append('-rpcwallet=' + wallet)
                cmd.append(method)
                cmd.extend(a if isinstance(a, str) else json.dumps(a) for a in args)
                result = subprocess.run(cmd, capture_output=True, text=True, timeout=90)
                if result.returncode:
                    raise RuntimeError(f'{method} failed: {result.stderr.strip()}')
                value = result.stdout.strip()
                if not value:
                    return None
                # bitcoin-cli prints bare strings. In particular, preserve a txid
                # even in the exceptional case where all its characters are digits.
                if value.startswith(('{', '[')) or value == 'null':
                    return json.loads(value, parse_float=Decimal)
                return value
            try:
                assert rpc('getblockchaininfo')['chain'] == 'regtest'
                report = run_panel(rpc)
            finally:
                if process.poll() is None:
                    try:
                        rpc('stop')
                    finally:
                        try:
                            process.wait(timeout=30)
                        except subprocess.TimeoutExpired:
                            process.kill()
                            process.wait()
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
