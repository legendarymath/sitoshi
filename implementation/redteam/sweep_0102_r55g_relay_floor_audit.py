# Red-Team audit of SIT-BIP-0102 R5.5-g (Turn 557): do the displayed fee bumps reach a mempool?
#
# R5.5-g is display only. Each NEW, RAISE and BUMP screen shows
#   k = floor((C - fee) / ceil(r * vsize / 1000))
# further replacements under the ceiling C. That counts BIP125 fee steps. It does not
# say whether the transaction being signed, or any of the k bumps, clears a node minimum
# relay feerate. Turn 560 saw Bitcoin Core 28 refuse this sweep at a 5 sat/vB floor.
# This script signs the exact fee chain each screen implies, fee_i = fee + i * step for
# i = 0..k, submits it in order to Bitcoin Core 28 at 1 and 5 sat/vB floors, and counts
# acceptances. It then checks a proposed display line
#   j(m) = #{ i in 0..k : fee_i >= ceil(m * vsize / 1000) }
# against Core. The R5.5-g functions are imported from the Architect draft by path.
#
# Fixture: the Turn 537 standard P2WSH stand-in for the frozen 13-input sweep
# (617 stripped bytes, 4,537 signed bytes, 6,388 WU, 1,597 vB). Core checks relay
# policy only; ML-DSA authorization is out of scope (Turns 528, 550, 557).
import base64
import contextlib
import hashlib
import importlib.util
import io
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen

ROOT = Path(__file__).resolve().parents[2]
SELF = Path(__file__).resolve()
DRAFT = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_r55_raise_screen.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r55g_relay_floor_audit.py'
INPUTS = 13
DEPOSIT = 1_000_000
PAYMENT = 70_000
VSIZE = 1597
REFERENCE = {'inputs': 13, 'outputs': 2, 'stripped_bytes': 617, 'signed_bytes': 4537, 'weight_wu': 6388}
SCREENS = (('NEW', 2400, 4000), ('RAISE', 4796, 9588))
RATES = (1000, 1500)
FLOORS = (1000, 5000)
PROPOSED = ('R5.5-g-prime (display only). Each NEW, RAISE and BUMP screen also shows the feerate of the '
            'transaction being signed, floor(1000 * fee / vsize) sat/kvB, and, for mempool floors m = 1,000 and '
            '5,000 sat/kvB and each displayed r, j(m) = the number of fees fee + i * ceil(r * vsize / 1000), '
            'i = 0..k, that are at least ceil(m * vsize / 1000). When fee < ceil(m * vsize / 1000) the screen '
            'states that the signed transaction will not relay at m. These lines never change a decision.')


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def sats(btc_value):
    exact = Decimal(str(btc_value)) * 100_000_000
    check(exact == exact.to_integral_value(), 'fractional satoshi in Core receipt')
    return int(exact)


def btc(sat_per_kvb):
    return format(Decimal(sat_per_kvb) / Decimal(100_000_000), '.8f')


def min_fee(rate):
    return -(-rate * VSIZE // 1000)


def compact(n):
    if n < 253:
        return bytes([n])
    return bytes([0xfd]) + struct.pack('<H', n)


def field(data):
    return compact(len(data)) + data


def rpc_client(datadir, port):
    def rpc(method, *params, wallet=False):
        token = (datadir / 'regtest' / '.cookie').read_bytes().strip()
        headers = {'Authorization': 'Basic ' + base64.b64encode(token).decode(), 'Content-Type': 'application/json'}
        body = json.dumps({'id': 1, 'method': method, 'params': params}).encode()
        path = '/wallet/bench' if wallet else '/'
        req = Request(f'http://127.0.0.1:{port}{path}', data=body, headers=headers)
        try:
            with urlopen(req, timeout=60) as response:
                reply = json.load(response, parse_float=Decimal)
        except HTTPError as exc:
            detail = exc.read().decode(errors='replace')
            raise RuntimeError(method + ': ' + detail) from exc
        err = reply.get('error')
        if err:
            raise RuntimeError(method + ': ' + str(err))
        return reply['result']
    return rpc


@contextmanager
def node(datadir, rate, floor, wallet):
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    binary = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    check(binary, 'bitcoind must be on PATH or set in BITCOIND')
    args = [binary, '-regtest', f'-datadir={datadir}', f'-rpcport={port}', '-listen=0', '-connect=0',
            '-dnsseed=0', '-server=1', '-persistmempool=0', f'-minrelaytxfee={btc(floor)}',
            f'-incrementalrelayfee={btc(rate)}']
    args.append('-fallbackfee=0.00002000' if wallet else '-disablewallet=1')
    rpc = rpc_client(datadir, port)
    with tempfile.TemporaryFile() as log, subprocess.Popen(args, stdout=log, stderr=log) as proc:
        try:
            deadline = time.monotonic() + 60
            while True:
                if proc.poll() is not None:
                    log.seek(0)
                    raise RuntimeError(log.read()[-4000:].decode(errors='replace'))
                try:
                    chain = rpc('getblockchaininfo')['chain']
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            check(chain == 'regtest', 'unexpected chain')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                    proc.wait(timeout=30)
                except Exception:
                    proc.kill()
                    proc.wait()


def witness_input(index, target_bytes):
    preimage = hashlib.sha256(f'sitoshi regtest relay fixture {index}'.encode()).digest()
    prefix = bytes([0xa8, 0x20]) + hashlib.sha256(preimage).digest() + bytes([0x88])
    for length in range(76, 256):
        script = prefix + bytes([0x4c, length]) + bytes(length) + bytes([0x75, 0x51])
        witness = bytes([0x02]) + field(preimage) + field(script)
        if len(witness) == target_bytes:
            program = bytes([0x00, 0x20]) + hashlib.sha256(script).digest()
            return program.hex(), witness
    raise ValueError(f'unreachable per-input witness size {target_bytes}')


def fund(rpc):
    rpc('createwallet', 'bench')
    miner = rpc('getnewaddress', '', 'bech32m', wallet=True)
    recipient = rpc('getnewaddress', '', 'bech32', wallet=True)
    rpc('generatetoaddress', 101, miner)
    scripts = [bytes.fromhex(rpc('getaddressinfo', addr, wallet=True)['scriptPubKey']) for addr in (recipient, miner)]
    witness_bytes = REFERENCE['signed_bytes'] - REFERENCE['stripped_bytes'] - 2
    width, extra = divmod(witness_bytes, INPUTS)
    commitments = [witness_input(i, width + int(i < extra)) for i in range(INPUTS)]
    addresses = [rpc('decodescript', program)['address'] for program, _ in commitments]
    check(len(set(addresses)) == INPUTS, 'duplicate deposit program')
    parent = rpc('sendmany', '', dict.fromkeys(addresses, 0.01), wallet=True)
    parent_hex = rpc('gettransaction', parent, wallet=True)['hex']
    rpc('generatetoaddress', 1, miner)
    decoded = rpc('decoderawtransaction', parent_hex)
    indexes = {out['scriptPubKey']['hex']: out['n'] for out in decoded['vout']}
    prevouts = []
    for program, witness in commitments:
        index = indexes[program]
        utxo = rpc('gettxout', parent, index)
        check(utxo['confirmations'] >= 1 and sats(utxo['value']) == DEPOSIT, 'unconfirmed or misvalued fixture output')
        prevouts.append((bytes.fromhex(parent)[::-1] + struct.pack('<I', index), witness))
    return prevouts, scripts, parent


def spend(prevouts, scripts, fee):
    inputs = b''.join(outpoint + bytes(1) + struct.pack('<I', 0xfffffffd) for outpoint, _ in prevouts)
    values = (PAYMENT, len(prevouts) * DEPOSIT - PAYMENT - fee)
    outputs = b''.join(struct.pack('<Q', value) + field(script) for value, script in zip(values, scripts))
    body = compact(len(prevouts)) + inputs + bytes([0x02]) + outputs
    version = struct.pack('<I', 2)
    locktime = bytes(4)
    stripped = version + body + locktime
    full = version + bytes([0x00, 0x01]) + body + b''.join(w for _, w in prevouts) + locktime
    check(len(stripped) == REFERENCE['stripped_bytes'] and len(full) == REFERENCE['signed_bytes'], 'Turn 532 wire dimensions differ')
    return full.hex()


def load_draft():
    check(DRAFT.is_file(), 'Architect R5.5 draft missing')
    spec = importlib.util.spec_from_file_location('sit_bip_0102_r55_draft', str(DRAFT))
    mod = importlib.util.module_from_spec(spec)
    with contextlib.redirect_stdout(io.StringIO()):
        spec.loader.exec_module(mod)
    for name in ('increment', 'bumps_bought', 'max_feerate', 'EXPECT_K', 'RULE_TEXT'):
        check(hasattr(mod, name), 'draft lacks ' + name)
    return mod


def session(rpc, fixture, draft, screen, start, ceiling, rate, floor):
    prevouts, scripts = fixture
    net = rpc('getnetworkinfo')
    check(net['version'] // 10000 == 28, 'requires Bitcoin Core 28.x')
    check(sats(net['relayfee']) == floor and sats(net['incrementalfee']) == rate, 'relay configuration differs')
    check(rpc('getrawmempool') == [], 'mempool must start empty')
    decoded = rpc('decoderawtransaction', spend(prevouts, scripts, start))
    check(decoded['vsize'] == VSIZE and decoded['weight'] == REFERENCE['weight_wu'], 'fixture vsize differs')
    step = draft.increment(rate, VSIZE)
    k = draft.bumps_bought(ceiling, start, VSIZE, rate)
    chain = [start + i * step for i in range(k + 1)]
    check(chain[-1] <= ceiling < chain[-1] + step, 'draft k inconsistent with ceiling')
    floor_fee = min_fee(floor)

    def probe(fee):
        reply, = rpc('testmempoolaccept', [spend(prevouts, scripts, fee)])
        check(isinstance(reply.get('allowed'), bool), 'Core did not evaluate candidate')
        return {'fee_sat': fee, 'allowed': reply['allowed'], 'reason': reply.get('reject-reason')}

    floor_probe = [probe(floor_fee - 1), probe(floor_fee)]
    check(not floor_probe[0]['allowed'] and floor_probe[1]['allowed'], 'relay floor boundary differs from ceil(m*vsize/1000)')
    rows = []
    pool_txid = None
    for i, fee in enumerate(chain):
        row = {'index': i, 'fee_sat': fee, 'sat_per_kvb': fee * 1000 // VSIZE}
        if pool_txid is not None:
            below = probe(fee - 1)
            check(not below['allowed'], 'replacement one sat below the BIP125 step was accepted')
            row['one_sat_below'] = below
        try:
            txid = rpc('sendrawtransaction', spend(prevouts, scripts, fee))
            row['accepted'] = True
        except RuntimeError as exc:
            txid = None
            row['accepted'] = False
            row['reason'] = str(exc)[:240]
        if txid:
            entry = rpc('getmempoolentry', txid)
            check(sats(entry['fees']['base']) == fee and entry['vsize'] == VSIZE, 'mempool entry differs')
            pool_txid = txid
        check(rpc('getrawmempool') == ([] if pool_txid is None else [pool_txid]), 'unexpected mempool contents')
        rows.append(row)
    accepted = sum(1 for r in rows if r['accepted'])
    predicted = sum(1 for f in chain if f >= floor_fee)
    check(all(r['accepted'] == (r['fee_sat'] >= floor_fee) for r in rows), 'Core acceptance differs from the j(m) predicate')
    return {'screen': screen, 'fee_sat': start, 'ceiling_sat': ceiling, 'incremental_sat_per_kvb': rate,
            'min_relay_sat_per_kvb': floor, 'core_version': net['version'], 'step_sat': step, 'displayed_k': k,
            'displayed_broadcasts': k + 1, 'core_broadcasts': accepted, 'proposed_j': predicted,
            'signed_tx_relays': rows[0]['accepted'], 'floor_fee_sat': floor_fee, 'floor_probe': floor_probe,
            'signed_sat_per_kvb': start * 1000 // VSIZE, 'screen_max_sat_per_kvb': draft.max_feerate(ceiling, VSIZE),
            'chain': rows}


def main():
    draft = load_draft()
    for screen, start, ceiling in SCREENS:
        for rate in RATES:
            check(draft.bumps_bought(ceiling, start, VSIZE, rate) == draft.EXPECT_K[screen][rate], 'k differs from the Turn 557 screen')
    sessions = []
    with tempfile.TemporaryDirectory(prefix='sitoshi-r55g-') as tmp:
        datadir = Path(tmp)
        with node(datadir, 1000, 1000, True) as rpc:
            prevouts, scripts, funding = fund(rpc)
            tip = rpc('getbestblockhash')
        fixture = (prevouts, scripts)
        for floor in FLOORS:
            for rate in RATES:
                for screen, start, ceiling in SCREENS:
                    with node(datadir, rate, floor, False) as rpc:
                        check(rpc('getbestblockhash') == tip, 'tip moved between sessions')
                        sessions.append(session(rpc, fixture, draft, screen, start, ceiling, rate, floor))
    check(len(sessions) == 8, 'expected 8 Core sessions')
    check(all(s['core_broadcasts'] <= s['displayed_broadcasts'] for s in sessions), 'Core accepted more than the screen implies')
    check(all(s['core_broadcasts'] == s['proposed_j'] for s in sessions), 'j(m) differs from Core')
    over = [s for s in sessions if s['core_broadcasts'] < s['displayed_broadcasts']]
    agree_low = all(s['core_broadcasts'] == s['displayed_broadcasts'] for s in sessions if s['min_relay_sat_per_kvb'] == 1000)
    lines = []
    for s in sessions:
        lines.append('%s fee=%d C=%d r=%d m=%d: screen implies %d broadcasts (signed + k=%d), Core accepted %d, j(m)=%d, signed tx relays=%s' % (
            s['screen'], s['fee_sat'], s['ceiling_sat'], s['incremental_sat_per_kvb'], s['min_relay_sat_per_kvb'],
            s['displayed_broadcasts'], s['displayed_k'], s['core_broadcasts'], s['proposed_j'], s['signed_tx_relays']))
    if over:
        verdict = 'OVERSTATED: R5.5-g implies more broadcasts than Core accepts in %d of 8 sessions; j(m) matched Core in 8 of 8' % len(over)
        r55_blockers = ['R5.5-g counts BIP125 steps below the relay floor; adopt R5.5-g-prime (j(m) and signed-tx feerate) or equivalent before R5.5 moves to ADOPTED']
    else:
        verdict = 'R5.5-g matched Core at both floors in 8 of 8 sessions'
        r55_blockers = []
    report = {
        'schema': 'sitoshi/redteam/0102-r55g-relay-floor/1',
        'target': 'SIT-BIP-0102 R5.5-g display line (Turn 557 draft, functions imported by path)',
        'draft_sha256': sha(DRAFT),
        'source_sha256': sha(SELF),
        'funding_txid': funding,
        'fixture': dict(REFERENCE, vsize=VSIZE),
        'sessions': sessions,
        'summary': lines,
        'screen_matches_core_at_1_sat_vb': agree_low,
        'overstated_sessions': len(over),
        'proposed_rule': PROPOSED,
        'verdict': verdict,
        'veto_status': {'v0_4_open_blockers': [], 'v0_4': 'unaffected: R5.4 is frozen and has no R5.5-g display', 'r55_adoption_blockers': r55_blockers},
        'scope': 'Bitcoin Core 28 regtest; -minrelaytxfee stands in for a raised mempool floor (dynamic mempoolminfee not exercised); standard P2WSH inputs with the frozen sweep dimensions; one unconfirmed transaction without descendants; no device or display.',
        'verify_cmd': VERIFY,
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS 0102 R5.5-g relay-floor audit: %d Core sessions; j(m) matched Core 8/8; screen matched Core at 1 sat/vB: %s; %s' % (len(sessions), agree_low, verdict))


if __name__ == '__main__':
    main()
