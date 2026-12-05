#!/usr/bin/env python3
'''Red-Team audit: SIT-BIP-0102 R5.6-g-prime fee-bump counts ignore descendants already in the mempool.

Bitcoin Core 28 replaces a held sweep only if the new fee covers the held parent fee PLUS the fees of every
descendant it evicts, plus ceil(r * V / 1000) (BIP125 rules 3 and 4). R5.6-g-prime (Turn 578) displays
j(m) = #{i : fee + i*s >= floor} and the line 'a peer holding a copy above C - s refuses even C'. Turn 574's
j(m,P) adds the highest released parent fee P. None of these include descendant fees, and R5.6-i itself
signs children that spend sweep change. A recipient can also spend its own output.

Proposed fix R5.6-g-quadruple-prime: H = highest released parent fee + sealed R5.6-i child total; show
j(m,H), replace check fee >= H + s, and C - s - (sealed child fees). If any output pays a script outside the
owner's wallet, label the count conditional and show the pin threshold C - H - s + 1.

The script fails only if the harness is unsound: Core 28 disagrees with the descendant-aware BIP125 model,
j(m, held + descendants) disagrees with Core, the device bound j(m, P + own children) exceeds Core, or a Z3
lemma flips. Overstatements by R5.6 are reported, not failed.
Scope: Core 28 regtest, standard Taproot fixture of equal parent vsize (1,597 vB); the 'recipient' is simulated
with a wallet key; simulated device; PQ witness and physical display not measured.
'''
import contextlib
import hashlib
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

from z3 import And, Implies, Ints, Not, Solver

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs' / 'drafts' / 'sit_bip_0102_r56_relay_package_screen.py'
VERIFY = 'python3 implementation/redteam/sweep_0102_r56_descendant_fee_audit.py'
VS = 1597
F0 = 2400
RFEE = 4796
CEIL = 9588
R = 1000
M = 1000
DEPOSIT = 1_000_000
RECV = 400_000
NRECV = 18
COIN = 100_000_000
WALLET = 'rtdesc'
OWN_FEE = 3330
HOP1_FEE = 1600
PIN_OUTPUTS = 140
PIN_OUT_SAT = 1000


def fail(msg):
    print('FAIL 0102 R5.6 descendant-fee audit: ' + str(msg)[:4000])
    sys.exit(1)


def cdiv(a, b):
    return -(-a // b)


def step(r, v):
    return cdiv(r * v, 1000)


def floor_sat(m, v):
    return cdiv(m * v, 1000)


def admit(held, desc, f, v, r, m):
    if f < floor_sat(m, v):
        return False
    if held is None:
        return True
    return f > held and f - held - desc >= step(r, v)


def core_count(held, desc, sched, v, r, m):
    n = 0
    for f in sched:
        if admit(held, desc, f, v, r, m):
            held, desc, n = f, 0, n + 1
    return n


def j_from(fee, C, v, r, m, H):
    s = step(r, v)
    k = (C - fee) // s
    need = floor_sat(m, v)
    if H is not None:
        need = max(need, H + s)
    i0 = max(0, cdiv(need - fee, s))
    return max(0, k + 1 - i0)


def load_draft():
    spec = importlib.util.spec_from_file_location('rt_r56_draft_desc', str(DRAFT))
    mod = importlib.util.module_from_spec(spec)
    sys.modules['rt_r56_draft_desc'] = mod
    with contextlib.redirect_stdout(io.StringIO()), warnings.catch_warnings():
        warnings.simplefilter('ignore')
        spec.loader.exec_module(mod)
    return mod


def grid(D):
    rng = random.Random(581)
    st = {'cases': 0, 'with_descendants': 0, 'oracle_mismatch': 0, 'device_bound_over': 0,
          'r56_jm_over': 0, 'turn574_jP_over': 0, 'turn574_jP_over_with_descendants': 0,
          'first_jP_over_with_descendants': None, 'bad': []}
    for _ in range(60000):
        v = rng.randint(1, 40)
        r = rng.choice((250, 1000, 1500, 2000))
        m = rng.choice((0, 250, 1000, 5000))
        hist = rng.sample(range(0, 400), rng.randint(0, 4))
        held = None
        for f in hist:
            if admit(held, 0, f, v, r, m):
                held = f
        dsum = 0 if (held is None or rng.random() < 0.3) else rng.randint(1, 400)
        fee = rng.randint(0, 400)
        C = fee + rng.randint(0, 300)
        sched = D.schedule(fee, C, v, r)
        core = core_count(held, dsum, sched, v, r, m)
        P = max(hist) if hist else None
        jm = D.j_closed(fee, C, v, r, m)
        jP = j_from(fee, C, v, r, m, P)
        jH = j_from(fee, C, v, r, m, None if held is None else held + dsum)
        jPD = j_from(fee, C, v, r, m, None if P is None else P + dsum)
        st['cases'] += 1
        st['with_descendants'] += int(dsum > 0)
        case = [v, r, m, hist, dsum, fee, C, core]
        if jH != core:
            st['oracle_mismatch'] += 1
            st['bad'].append(['oracle', case, jH])
        if jPD > core:
            st['device_bound_over'] += 1
            st['bad'].append(['device', case, jPD])
        st['r56_jm_over'] += int(jm > core)
        st['turn574_jP_over'] += int(jP > core)
        if dsum > 0 and jP > core:
            st['turn574_jP_over_with_descendants'] += 1
            if st['first_jP_over_with_descendants'] is None:
                st['first_jP_over_with_descendants'] = {'vsize': v, 'rate': r, 'floor_rate': m, 'history': hist,
                                                         'descendant_fees': dsum, 'fee': fee, 'ceiling': C,
                                                         'core': core, 'j_P': jP}
    st['bad'] = st['bad'][:5]
    return st


def z3_checks():
    P, Dd, s, f, C = Ints('P D s f C')
    base = And(P >= 0, s >= 1, Dd >= 0)
    lemmas = [
        ('display entry fee >= P + s is refused when descendants pay D >= 1',
         And(Dd >= 1, f >= P + s, f - P - Dd < s), 'sat'),
        ('fee >= P + D + s meets rules 3, 4 and the direct-conflict feerate check',
         Not(Implies(f >= P + Dd + s, And(f >= P + Dd, f - (P + Dd) >= s, f > P))), 'unsat'),
        ('descendant fees D >= C - P - s + 1 block every fee <= C',
         And(Dd >= C - P - s + 1, f <= C, f - (P + Dd) >= s), 'unsat'),
        ('pin threshold is tight: D = C - P - s still admits C',
         And(C >= P + s, Dd == C - P - s, f == C, f - (P + Dd) >= s), 'sat'),
        ('C - s line: a held copy at or below C - s can still refuse C',
         And(P <= C - s, Dd >= 1, f == C, f - (P + Dd) < s), 'sat'),
    ]
    out = []
    for name, extra, want in lemmas:
        sol = Solver()
        sol.add(base, extra)
        res = str(sol.check())
        out.append({'name': name, 'result': res, 'expected': want})
    return out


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
                 '-minrelaytxfee=' + btc(M), '-incrementalrelayfee=' + btc(R),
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


def sign_raw(node, ins, outputs, prevtxs=None):
    unsigned = node.raw('createrawtransaction', json.dumps(ins), json.dumps(outputs))
    args = [unsigned] + ([json.dumps(prevtxs)] if prevtxs else [])
    signed = node.obj('signrawtransactionwithwallet', *args, wallet=True)
    if not signed['complete']:
        fail(['signing incomplete', str(signed.get('errors'))[:500]])
    return signed['hex'], node.obj('decoderawtransaction', signed['hex'])


def make_fixture(node, parent_fees):
    node.raw('createwallet', WALLET)

    def addr():
        return node.raw('getnewaddress', '', 'bech32m', wallet=True)

    miner = addr()
    node.raw('generatetoaddress', 101, miner)
    deposits = {addr(): btc(DEPOSIT) for _ in range(13)}
    funding = node.raw('sendmany', '', json.dumps(deposits), wallet=True)
    node.raw('generatetoaddress', 1, miner)
    coins = [u for u in node.obj('listunspent', 1, 9999999, json.dumps(list(deposits)), wallet=True)
             if u['txid'] == funding]
    if len(coins) != 13 or not all(sats(u['amount']) == DEPOSIT for u in coins):
        fail('funding coins')
    inputs = [{'txid': funding, 'vout': u['vout'], 'sequence': 4294967293}
              for u in sorted(coins, key=lambda u: u['vout'])]
    receivers = [addr() for _ in range(NRECV)]
    change = addr()
    total = 13 * DEPOSIT

    def parent(fee, padding):
        if not (0 < fee <= CEIL and 2 <= padding <= 75):
            fail(['parent bounds', fee, padding])
        outputs = {**{a: btc(RECV) for a in receivers}, change: btc(total - RECV * NRECV - fee),
                   'data': bytes(padding).hex()}
        hx, tx = sign_raw(node, inputs, outputs)
        if total - sum(sats(o['value']) for o in tx['vout']) != fee:
            fail(['parent fee mismatch', fee])
        return {'txid': tx['txid'], 'hex': hx, 'vsize': tx['vsize'], 'fee_sat': fee, 'vout': tx['vout']}

    probe = 16
    padding = probe + VS - parent(CEIL, probe)['vsize']
    parents = {fee: parent(fee, padding) for fee in parent_fees}
    if any(t['vsize'] != VS for t in parents.values()):
        fail(['vsize drift', {f: t['vsize'] for f, t in parents.items()}])

    def find(tx, address):
        hits = [o for o in tx['vout'] if o['scriptPubKey'].get('address') == address]
        if len(hits) != 1:
            fail(['output lookup', address])
        return hits[0]

    def prev(txid, o):
        return {'txid': txid, 'vout': o['n'], 'spk': o['scriptPubKey']['hex'], 'amount': sats(o['value'])}

    def child(prevs, outputs_sat, needs, owner):
        ins = [{'txid': p['txid'], 'vout': p['vout'], 'sequence': 4294967293} for p in prevs]
        outs = {a: btc(v) for a, v in outputs_sat.items()}
        pt = [{'txid': p['txid'], 'vout': p['vout'], 'scriptPubKey': p['spk'], 'amount': btc(p['amount'])}
              for p in prevs]
        hx, tx = sign_raw(node, ins, outs, pt)
        fee = sum(p['amount'] for p in prevs) - sum(sats(o['value']) for o in tx['vout'])
        return {'txid': tx['txid'], 'hex': hx, 'vsize': tx['vsize'], 'fee_sat': fee, 'vout': tx['vout'],
                'needs': needs, 'owner': owner}

    p0 = parents[F0]
    co = find(p0, change)
    ro = find(p0, receivers[0])
    chg = sats(co['value'])
    if chg != total - RECV * NRECV - F0:
        fail(['change amount', chg])
    own = child([prev(p0['txid'], co)], {addr(): chg - OWN_FEE}, 'P2400', True)
    hop1 = child([prev(p0['txid'], co)], {addr(): chg - HOP1_FEE}, 'P2400', True)
    hop2 = child([prev(hop1['txid'], hop1['vout'][0])], {addr(): chg - HOP1_FEE - OWN_FEE}, 'hop1', True)
    if (own['fee_sat'], hop1['fee_sat'], hop2['fee_sat']) != (OWN_FEE, HOP1_FEE, OWN_FEE):
        fail(['owner child fees', own['fee_sat'], hop1['fee_sat'], hop2['fee_sat']])
    pin_addrs = [addr() for _ in range(PIN_OUTPUTS)]
    rest = addr()

    def pin_outs(fee):
        d = {a: PIN_OUT_SAT for a in pin_addrs}
        d[rest] = RECV - PIN_OUTPUTS * PIN_OUT_SAT - fee
        return d

    first = child([prev(p0['txid'], ro)], pin_outs(7000), 'P2400', False)
    pfee = floor_sat(M, first['vsize']) + 25
    pin = child([prev(p0['txid'], ro)], pin_outs(pfee), 'P2400', False)
    if pin['vsize'] != first['vsize'] or pin['fee_sat'] != pfee:
        fail(['pin rebuild', first['vsize'], pin['vsize'], pfee, pin['fee_sat']])
    pin_needed = CEIL - F0 - step(R, VS) + 1
    if pfee < pin_needed:
        fail(['pin child too small to block C', pfee, pin_needed])
    children = {'own': own, 'hop1': hop1, 'hop2': hop2, 'pin': pin}
    return {'parents': parents, 'children': children, 'change_sat': chg,
            'pin_needed_sat': pin_needed}, node.raw('getbestblockhash'), node.obj('getnetworkinfo')['subversion']


def trial(node, fx, tip, sess, D):
    if node.raw('getbestblockhash') != tip or node.obj('getrawmempool') != []:
        fail(['dirty start', sess['id']])
    info = node.obj('getnetworkinfo')
    pool = node.obj('getmempoolinfo')
    if not (280000 <= info['version'] < 290000):
        fail(['not Core 28', info['subversion']])
    policy = (sats(info['relayfee']), sats(info['incrementalfee']), sats(pool['mempoolminfee']))
    if policy != (M, R, M):
        fail(['policy', sess['id'], policy])
    kids = fx['children']
    st = {'held': None, 'desc': []}
    rows = []
    at_raise = None
    for kind, key, role in sess['steps']:
        if role == 'raise' and at_raise is None:
            at_raise = {'desc_fees': sum(kids[c]['fee_sat'] for c in st['desc']),
                        'own_desc_fees': sum(kids[c]['fee_sat'] for c in st['desc'] if kids[c]['owner']),
                        'held': st['held']}
        tx = fx['parents'][key] if kind == 'parent' else kids[key]
        res = node.call('sendrawtransaction', tx['hex'], check=False)
        ok = res.returncode == 0
        if kind == 'parent':
            model = admit(st['held'], sum(kids[c]['fee_sat'] for c in st['desc']), key, VS, R, M)
        else:
            need = tx['needs']
            present = (st['held'] == F0) if need == 'P2400' else (need in st['desc'])
            model = present and tx['fee_sat'] >= floor_sat(M, tx['vsize'])
        err = res.stderr.strip().splitlines()
        if ok != model:
            fail(['Core disagrees with descendant-aware model', sess['id'], kind, key, st, ok, err[-1:]])
        if ok:
            if kind == 'parent':
                st['held'], st['desc'] = key, []
            else:
                st['desc'].append(key)
        expect = sorted(([fx['parents'][st['held']]['txid']] if st['held'] is not None else [])
                        + [kids[c]['txid'] for c in st['desc']])
        if sorted(node.obj('getrawmempool')) != expect:
            fail(['mempool contents', sess['id'], key])
        rows.append({'kind': kind, 'tx': key, 'role': role, 'fee_sat': tx['fee_sat'], 'vsize': tx['vsize'],
                     'admitted': ok, 'reason': None if ok else (err[-1] if err else '')})
    core = sum(1 for x in rows if x['role'] == 'raise' and x['admitted'])
    jm = D.j_closed(RFEE, CEIL, VS, R, M)
    jP = j_from(RFEE, CEIL, VS, R, M, F0)
    jdev = j_from(RFEE, CEIL, VS, R, M, F0 + at_raise['own_desc_fees'])
    jor = j_from(RFEE, CEIL, VS, R, M, at_raise['held'] + at_raise['desc_fees'])
    if jor != core:
        fail(['j(m, held + descendants) differs from Core', sess['id'], jor, core])
    third_party = at_raise['desc_fees'] != at_raise['own_desc_fees']
    if not third_party and jdev != core:
        fail(['device bound differs from Core without third-party descendants', sess['id'], jdev, core])
    cpay = [x for x in rows if x['role'] == 'c_paying']
    esc = [x for x in rows if x['role'] == 'escape']
    return {'id': sess['id'], 'desc': sess['desc'], 'steps': rows,
            'descendant_fees_at_raise_sat': at_raise['desc_fees'],
            'owner_signed_descendant_fees_sat': at_raise['own_desc_fees'],
            'third_party_descendant': third_party, 'core_raise_admitted': core, 'scheduled': len(D.schedule(RFEE, CEIL, VS, R)),
            'j_m_r56_shown': jm, 'j_P_turn574': jP, 'j_H_device_fix': jdev, 'j_oracle': jor,
            'c_paying_admitted': cpay[0]['admitted'] if cpay else None,
            'owner_cpfp_escape_admitted': esc[0]['admitted'] if esc else None}


def main():
    D = load_draft()
    sched = D.schedule(RFEE, CEIL, VS, R)
    pins = (sched, D.j_closed(RFEE, CEIL, VS, R, M), D.replaceable_prior(CEIL, VS, R), D.step_sat(R, VS))
    if pins != ([4796, 6393, 7990, 9587], 4, 7991, 1597):
        fail(['draft constants', pins])
    g_text = D.RULE_TEXT['R5.6-g-prime']
    r56g_omits_prior = ('released' not in g_text) and ('highest' not in g_text)
    r56g_mentions_descendants = ('descendant' in g_text) or ('child' in g_text)
    approvals = {
        'own 3,330 at cap 5,730': D.child_guard(F0, 5730, [(5797600, True)], [('ret', 5797600 - OWN_FEE)], 'ret'),
    }
    h1 = D.child_guard(F0, 7330, [(5797600, True)], [('ret', 5797600 - HOP1_FEE)], 'ret')
    h2 = D.child_guard(h1[2], 7330, [(5797600 - HOP1_FEE, True)],
                       [('ret', 5797600 - HOP1_FEE - OWN_FEE)], 'ret')
    approvals['hop1 1,600 at cap 7,330'] = h1
    approvals['hop2 3,330 at cap 7,330'] = h2
    if not all(a[0] for a in approvals.values()) or h2[2] != 7330:
        fail(['R5.6-i should approve the owner children', approvals])
    g = grid(D)
    if g['oracle_mismatch'] or g['device_bound_over'] or not g['turn574_jP_over_with_descendants']:
        fail(['grid', g])
    z = z3_checks()
    if any(c['result'] != c['expected'] for c in z):
        fail(['z3', z])
    raise_steps = [('parent', f, 'raise') for f in sched]
    sessions = [
        {'id': 'S0', 'desc': 'control: parent 2,400 held, no descendant',
         'steps': [('parent', F0, 'history')] + raise_steps},
        {'id': 'S1', 'desc': 'owner child on sweep change, 3,330 sat, signed by R5.6-i at cap 5,730',
         'steps': [('parent', F0, 'history'), ('child', 'own', 'descendant')] + raise_steps},
        {'id': 'S2', 'desc': 'owner two-hop chain 1,600 + 3,330 sat, signed by R5.6-i at cap 7,330',
         'steps': [('parent', F0, 'history'), ('child', 'hop1', 'descendant'), ('child', 'hop2', 'descendant')]
         + raise_steps},
        {'id': 'S3', 'desc': 'recipient pin: ~6.1 kvB child at 1 sat/vB on one 400,000-sat recipient output, then C copy, then owner CPFP',
         'steps': [('parent', F0, 'history'), ('child', 'pin', 'descendant')] + raise_steps
         + [('parent', CEIL, 'c_paying'), ('child', 'own', 'escape')]},
    ]
    with tempfile.TemporaryDirectory(prefix='sitoshi-rt-desc-') as directory:
        node = Node(directory)
        with node.session():
            fx, tip, version = make_fixture(node, sorted({F0, CEIL, *sched}))
        rows = []
        for s in sessions:
            with node.session():
                rows.append(trial(node, fx, tip, s, D))
    over_m = [x['id'] for x in rows if x['j_m_r56_shown'] > x['core_raise_admitted']]
    over_p = [x['id'] for x in rows if x['j_P_turn574'] > x['core_raise_admitted']]
    over_dev = [x['id'] for x in rows if x['j_H_device_fix'] > x['core_raise_admitted']]
    s3 = rows[3]
    cs_falsified = (s3['c_paying_admitted'] is False) and F0 <= D.replaceable_prior(CEIL, VS, R)
    counts = '/'.join(str(x['core_raise_admitted']) for x in rows)
    if over_m:
        verdict = ('OVERSTATED: R5.6 shows %d bumps in every session; Core 28 admitted %s (S0..S3). j(m) and Turn 574 '
                   'j(m,P) overstate in %s; j(m, P + sealed child fees) matches S0-S2; only third-party pins (%s) '
                   'remain, so they must be labelled' % (rows[0]['j_m_r56_shown'], counts, ','.join(over_m),
                                                          ','.join(over_dev) or 'none'))
        blockers = [
            'R5.6-g-prime shows j(m) and drops the Turn 574 prior-version term; Turn 574 blocker is still open in R5.6',
            'Bump counts, the replace check and the C - s line must include descendant fees: use H = highest released '
            'parent fee + sealed R5.6-i child total; show j(m,H), fee >= H + ceil(r*V/1000), and C - s - (child fees)',
            'If any output pays a script outside the owner wallet, label the count conditional and show the pin '
            'threshold C - H - s + 1 sat; the R5.6-i change CPFP is the escape path',
        ]
    else:
        verdict = 'NO OVERSTATEMENT: R5.6 counts matched Core 28 in all %d sessions' % len(rows)
        blockers = []
    report = {
        'schema': 'sitoshi/redteam/sweep-0102-r56-descendant-fee/1',
        'target': 'SIT-BIP-0102 R5.6-g-prime and R5.6-i (Turn 578); Red-Team j(m,P) (Turn 574)',
        'core': version, 'draft_sha256': hashlib.sha256(DRAFT.read_bytes()).hexdigest(),
        'r56g_rule_omits_prior_P': r56g_omits_prior, 'r56g_rule_mentions_descendants': r56g_mentions_descendants,
        'r56i_approvals': {k: {'sign': v[0], 'sealed_total_sat': v[2]} for k, v in approvals.items()},
        'fixture': {'parent_vsize': VS, 'held_parent_fee': F0, 'raise_fee': RFEE, 'raise_ceiling': CEIL,
                    'schedule': sched, 'step_sat': step(R, VS), 'change_sat': fx['change_sat'],
                    'pin_vsize': fx['children']['pin']['vsize'], 'pin_fee_sat': fx['children']['pin']['fee_sat'],
                    'pin_threshold_sat': fx['pin_needed_sat'],
                    'child_vsizes': {k: c['vsize'] for k, c in fx['children'].items()}},
        'grid': g, 'z3': z, 'sessions': rows,
        'overstated_r56_jm': over_m, 'overstated_turn574_jP': over_p, 'overstated_device_fix_third_party_only': over_dev,
        'c_minus_s_line_falsified_in_S3': cs_falsified, 'verdict': verdict,
        'veto_status': {'r56_adoption_blockers': blockers,
                        'v0_4': 'unaffected: R5.4 is frozen and has no fee-bump display', 'v0_4_open_blockers': []},
        'scope': 'Core 28 regtest at 1 sat/vB floor and 1 sat/vB increment; standard Taproot fixture; recipient '
                 'simulated with a wallet key; simulated device; PQ witness and physical display not measured.',
        'verify_cmd': VERIFY,
    }
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    print('PASS 0102 R5.6 descendant-fee audit: Z3 %d checks; grid %d cases (%d with descendants) 0 oracle mismatches, '
          'device bound never over; %d Core 28 sessions match the descendant-aware BIP125 model; %s'
          % (len(z), g['cases'], g['with_descendants'], len(rows), verdict))


if __name__ == '__main__':
    main()
