#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0102 R5.5-g / R5.5-g-prime against the version a mempool already holds.

Turn 567 proposed j(m) = #{i in 0..k : fee_i >= ceil(m*vsize/1000)} as the number of the screen's fees a
node at relay floor m admits. j(m) starts from the fee being signed. BIP125 judges each replacement
against the version already held (fee - held >= ceil(r*vsize/1000)). The R5.5 draft's own NEW screen
promises one bump at r = 1,000 (2,400 -> 3,997 sat); its RAISE screen then signs 4,796 sat, which is
only 799 sat above 3,997. Proposed fix R5.5-g-double-prime: the device records P = highest fee it has
released for overlapping outpoints, and displays 'at least j(m,P)' replacements, where
j(m,P) = max(0, k + 1 - i0) and i0 = max(0, ceil((max(floor, P + step) - fee) / step)).

The script fails only if the harness is unsound: Core 28 disagrees with the sequential BIP125 model,
j(m, held) disagrees with Core, or the grid finds a formula violation. The overstatement is reported.
Scope: standard Taproot regtest fixture of equal vsize (1,597 vB); simulated device history; no display.
'''
import contextlib
import importlib.util
import io
import json
import os
import random
import shutil
import socket
import subprocess
import sys
import tempfile
import warnings
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
import hashlib

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_r55_raise_screen.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r55_prior_version_audit.py'
VS = 1597
F0 = 2400
CEIL = 4000
RAISED = 9588
DEPOSIT = 1_000_000
COIN = 100_000_000
WALLET = 'rtprior'
SESSIONS = [
    ('H1', 'NEW signed at 2,400, then RAISE', 1000, 1000, [2400]),
    ('H2', 'NEW signed, its one promised bump to 3,997, then RAISE', 1000, 1000, [2400, 3997]),
    ('H3', 'NEW signed, then RAISE at r=1,500', 1500, 1000, [2400]),
    ('H4', 'NEW signed, a 3,997 bump Core refuses at r=1,500, then RAISE', 1500, 1000, [2400, 3997]),
    ('H5', 'H2 history at a 5 sat/vB relay floor', 1000, 5000, [2400, 3997]),
]


def fail(msg):
    print('FAIL 0102 R5.5 prior-version audit: ' + str(msg)[:4000])
    sys.exit(1)


def cdiv(a, b):
    return -(-a // b)


def load_draft():
    spec = importlib.util.spec_from_file_location('rt_r55_draft_prior', str(DRAFT))
    mod = importlib.util.module_from_spec(spec)
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


def admit(held, fee, v, r, m):
    if fee < cdiv(m * v, 1000):
        return False
    return held is None or (fee > held and fee - held >= cdiv(r * v, 1000))


def replay(held, fees, v, r, m):
    out = []
    for f in fees:
        ok = admit(held, f, v, r, m)
        out.append(ok)
        if ok:
            held = f
    return held, out


def schedule(D, C, fee, v, r):
    s = D.increment(r, v)
    k = D.bumps_bought(C, fee, v, r)
    return [fee + i * s for i in range(k + 1)]


def j_floor(D, C, fee, v, r, m):
    fl = cdiv(m * v, 1000)
    return sum(1 for f in schedule(D, C, fee, v, r) if f >= fl)


def j_prior(D, C, fee, v, r, m, P):
    s = D.increment(r, v)
    k = D.bumps_bought(C, fee, v, r)
    need = cdiv(m * v, 1000)
    if P is not None:
        need = max(need, P + s)
    i0 = max(0, cdiv(need - fee, s))
    return max(0, k + 1 - i0)


def grid(D):
    rng = random.Random(572)
    st = {'cases': 0, 'held_mismatch': 0, 'released_over': 0, 'floor_under': 0, 'none_mismatch': 0,
          'floor_over': 0, 'first_floor_over': None, 'bad': []}
    for _ in range(60000):
        v = rng.randint(1, 40)
        r = rng.choice((250, 1000, 1500, 2000))
        m = rng.choice((0, 250, 1000, 5000))
        hist = rng.sample(range(0, 400), rng.randint(0, 4))
        fee = rng.randint(0, 400)
        C = fee + rng.randint(0, 300)
        held, _ = replay(None, hist, v, r, m)
        _, acc = replay(held, schedule(D, C, fee, v, r), v, r, m)
        core = sum(acc)
        st['cases'] += 1
        case = [v, r, m, hist, fee, C, core]
        if j_prior(D, C, fee, v, r, m, held) != core:
            st['held_mismatch'] += 1
            st['bad'].append(['held', case])
        P = max(hist) if hist else None
        if j_prior(D, C, fee, v, r, m, P) > core:
            st['released_over'] += 1
            st['bad'].append(['released', case])
        jf = j_floor(D, C, fee, v, r, m)
        if jf != j_prior(D, C, fee, v, r, m, None):
            st['none_mismatch'] += 1
            st['bad'].append(['none', case])
        if jf < core:
            st['floor_under'] += 1
            st['bad'].append(['floor_under', case])
        if jf > core:
            st['floor_over'] += 1
            if st['first_floor_over'] is None:
                st['first_floor_over'] = {'vsize': v, 'rate': r, 'floor_rate': m, 'history': hist, 'fee': fee,
                                          'ceiling': C, 'core': core, 'j_floor': jf}
    st['bad'] = st['bad'][:5]
    return st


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
    def session(self, incr, minrelay):
        flags = ['-server=1', '-listen=0', '-connect=0', '-discover=0', '-persistmempool=0',
                 '-minrelaytxfee=' + btc(minrelay), '-incrementalrelayfee=' + btc(incr),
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


def make_fixture(node, fees):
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
    if len(coins) != 13 or not all(sats(u['amount']) == DEPOSIT for u in coins):
        fail('funding coins')
    inputs = [{'txid': funding, 'vout': u['vout'], 'sequence': 4294967293}
              for u in sorted(coins, key=lambda u: u['vout'])]
    receivers = {address(): btc(400_000) for _ in range(18)}
    change = address()
    total = len(inputs) * DEPOSIT

    def sign(fee, padding):
        if not (0 < fee <= RAISED and 2 <= padding <= 75):
            fail(['sign bounds', fee, padding])
        outputs = {**receivers, change: btc(total - 400_000 * len(receivers) - fee),
                   'data': bytes(padding).hex()}
        unsigned = node.raw('createrawtransaction', json.dumps(inputs), json.dumps(outputs))
        signed = node.obj('signrawtransactionwithwallet', unsigned, wallet=True)
        if not signed['complete']:
            fail('signing incomplete')
        tx = node.obj('decoderawtransaction', signed['hex'])
        if total - sum(sats(o['value']) for o in tx['vout']) != fee:
            fail(['fee mismatch', fee])
        return {'txid': tx['txid'], 'wtxid': tx['hash'], 'hex': signed['hex'], 'vsize': tx['vsize'],
                'fee_sat': fee}

    probe = 16
    padding = probe + VS - sign(RAISED, probe)['vsize']
    fixture = {fee: sign(fee, padding) for fee in fees}
    if any(t['vsize'] != VS for t in fixture.values()):
        fail(['vsize drift', {f: t['vsize'] for f, t in fixture.items()}])
    return fixture, node.raw('getbestblockhash'), node.obj('getnetworkinfo')['subversion']


def trial(node, fixture, tip, s, D, rfee):
    r, m = s['r'], s['m']
    if node.raw('getbestblockhash') != tip or node.obj('getrawmempool') != []:
        fail(['dirty start', s['id']])
    info = node.obj('getnetworkinfo')
    pool = node.obj('getmempoolinfo')
    if not (280000 <= info['version'] < 290000):
        fail(['not Core 28', info['subversion']])
    policy = (sats(info['relayfee']), sats(info['incrementalfee']), sats(pool['mempoolminfee']))
    if policy != (m, r, m):
        fail(['policy', s['id'], policy])
    state = {'held': None}

    def submit(fee):
        res = node.call('sendrawtransaction', fixture[fee]['hex'], check=False)
        ok = res.returncode == 0
        model = admit(state['held'], fee, VS, r, m)
        err = res.stderr.strip().splitlines()
        if ok != model:
            fail(['Core disagrees with BIP125 model', s['id'], fee, state['held'], ok, err[-1:]])
        if ok:
            state['held'] = fee
        expect = [] if state['held'] is None else [fixture[state['held']]['txid']]
        if node.obj('getrawmempool') != expect:
            fail(['mempool contents', s['id'], fee])
        return {'fee_sat': fee, 'admitted': ok, 'reason': None if ok else (err[-1] if err else '')}

    hist = [submit(f) for f in s['history']]
    held_hist = state['held']
    sched = [submit(f) for f in s['schedule']]
    core = sum(1 for x in sched if x['admitted'])
    P = max(s['history']) if s['history'] else None
    jf = j_floor(D, RAISED, rfee, VS, r, m)
    jr = j_prior(D, RAISED, rfee, VS, r, m, P)
    jh = j_prior(D, RAISED, rfee, VS, r, m, held_hist)
    if jh != core:
        fail(['j(m, held) differs from Core', s['id'], jh, core])
    if jr > core or jf < core:
        fail(['bound order broken', s['id'], jr, core, jf])
    return {'id': s['id'], 'history_desc': s['desc'], 'incremental_sat_per_kvb': r, 'min_relay_sat_per_kvb': m,
            'history': hist, 'held_after_history_sat': held_hist, 'released_max_P_sat': P,
            'raise_fee_sat': rfee, 'raise_ceiling_sat': RAISED, 'schedule': sched,
            'shown_k_r55g': D.bumps_bought(RAISED, rfee, VS, r), 'core_accepted': core,
            'j_floor_turn567': jf, 'j_prior_released': jr, 'j_prior_held': jh,
            'signed_raise_tx_admitted': sched[0]['admitted'],
            'replace_check_line': rfee >= (P + D.increment(r, VS) if P is not None else 0)}


def main():
    D = load_draft()
    pins = (D.increment(1000, VS), D.increment(1500, VS), D.bumps_bought(CEIL, F0, VS, 1000),
            D.EXPECT_K['NEW'][1000])
    if pins != (1597, 2396, 1, 1):
        fail(['draft constants', pins])
    rfee = F0 + D.increment(1500, VS)
    g = grid(D)
    if g['held_mismatch'] or g['released_over'] or g['floor_under'] or g['none_mismatch']:
        fail(['grid', g])
    sessions = [{'id': i, 'desc': d, 'r': r, 'm': m, 'history': h, 'schedule': schedule(D, RAISED, rfee, VS, r)}
                for i, d, r, m, h in SESSIONS]
    fees = sorted({f for s in sessions for f in s['history'] + s['schedule']})
    with tempfile.TemporaryDirectory(prefix='sitoshi-rt-prior-') as directory:
        node = Node(directory)
        with node.session(1000, 1000):
            fixture, tip, version = make_fixture(node, fees)
        rows = []
        for s in sessions:
            with node.session(s['r'], s['m']):
                rows.append(trial(node, fixture, tip, s, D, rfee))
    over = [x['id'] for x in rows if x['j_floor_turn567'] > x['core_accepted']]
    under = [x['id'] for x in rows if x['j_prior_released'] < x['core_accepted']]
    refused_raise = [x['id'] for x in rows if not x['signed_raise_tx_admitted']]
    if over:
        verdict = ('OVERSTATED: Turn 567 j(m) exceeds Core in %d of %d sessions (%s); j(m,P_held) matched %d/%d; '
                   'j(m,P_released) never exceeded Core' % (len(over), len(rows), ','.join(over), len(rows), len(rows)))
        blockers = ['R5.5-g-prime j(m) ignores the version a mempool already holds; adopt R5.5-g-double-prime '
                    '(device logs P = highest released fee; shows at least j(m,P) and a replace check '
                    'fee >= P + ceil(r*vsize/1000)) before R5.5 moves to ADOPTED']
    else:
        verdict = 'NO OVERSTATEMENT: j(m) matched or understated Core in all %d sessions' % len(rows)
        blockers = []
    report = {
        'schema': 'sitoshi/redteam/sweep-0102-r55-prior-version/1',
        'target': 'SIT-BIP-0102 R5.5-g (Turn 557) and Red-Team R5.5-g-prime j(m) (Turn 567)',
        'core': version, 'draft_sha256': hashlib.sha256(DRAFT.read_bytes()).hexdigest(),
        'fixture': {'vsize': VS, 'new_fee': F0, 'new_ceiling': CEIL, 'raise_fee': rfee, 'raise_ceiling': RAISED,
                    'txids_by_fee': {f: t['txid'] for f, t in fixture.items()}},
        'grid': g, 'sessions': rows, 'overstated_sessions': over, 'released_bound_strict_sessions': under,
        'raise_tx_refused_sessions': refused_raise, 'verdict': verdict,
        'veto_status': {'r55_adoption_blockers': blockers,
                        'v0_4': 'unaffected: R5.4 is frozen and has no R5.5-g display', 'v0_4_open_blockers': []},
        'scope': 'Core 28 regtest, standard Taproot fixture with equal vsize; simulated device history; '
                 'PQ witness and physical display not measured.',
        'verify_cmd': VERIFY,
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS 0102 R5.5 prior-version audit: grid %d cases 0 formula violations; %d Core 28 sessions match the '
          'BIP125 model; %s' % (g['cases'], len(rows), verdict))


if __name__ == '__main__':
    main()
