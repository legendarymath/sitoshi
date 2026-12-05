#!/usr/bin/env python3
'''Red-Team Turn 747: live two-node replay of SIT-BIP-0102 v0.6 RB7 (Turn 742).

RB7 quotes a replacement-sweep fee only when every descendant of the original
sweep on the coordinator node is a child this wallet signed itself (txid, fee
and vsize match its journal), and then prices from the journal. This file runs
a coordinator (-datacarriersize=200) and a default Core 28 peer on one chain,
disconnects them, and replays seven mempool states. For each state it checks
RB7's decision on the coordinator's real RPC readback against the peer's exact
replacement minimum, probed at m and m - 1 with testmempoolaccept. RB7 is
re-implemented independently from the Turn 742 text; the target file is only
hash-pinned. RB7a (price the highest journaled fee per spent outpoint) is the
Red-Team liveness amendment. An integer grid covers child locations,
third-party children and fee deltas.
Scope: fee display only; consensus, R5.4, R8 and R9.1 unaffected. Mempool
floor fixed at Core 28 defaults (1 sat/vB), original sweep at 1 sat/vB.

Ports: P2P and RPC ports are OS-allocated and every node gets an explicit
-bind=127.0.0.1:<p2p>. Without -bind, Core 28 also binds its default onion
target 127.0.0.1:<p2p+1>, which collided with an rpcport of p2p+1.
'''
import base64, glob, hashlib, json, os, shutil, socket, subprocess, tempfile, time
import urllib.error, urllib.request
from collections import Counter
from contextlib import ExitStack
from decimal import Decimal
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TARGET = 'specs/drafts/sit_bip_0102_v06_rb7_own_descendant_journal.py'
INCR = 1000
COIN = 100_000_000
PHASES = ['no_child', 'honest_own', 'own_unrelayed', 'third_party_refused',
          'child_delta', 'own_alternatives', 'own_hidden']
OWN_FEE = 2806
ALT_FEE = 50_000
DELTA = 1_000_000
# phase -> (rb7 decision, rb7 quote - peer min, rb7a decision, rb7a quote - peer min)
EXPECT = {
    'no_child': ('priced', 0, 'priced', 0),
    'honest_own': ('priced', 0, 'priced', 0),
    'own_unrelayed': ('priced', OWN_FEE, 'priced', OWN_FEE),
    'third_party_refused': ('foreign_descendant', None, 'foreign_descendant', None),
    'child_delta': ('fee_delta', None, 'fee_delta', None),
    'own_alternatives': ('priced', OWN_FEE - ALT_FEE, 'priced', 0),
    'own_hidden': ('own_child_hidden', None, 'own_child_hidden', None),
}


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + str(msg))


def btc(s):
    return '%d.%08d' % (s // COIN, s % COIN)


def sat(v):
    return int((Decimal(str(v)) * COIN).to_integral_value())


def ceil_fee(rate_kvb, vsize):
    return -(-rate_kvb * vsize // 1000)


class RPCError(Exception):
    pass


class RPC:
    def __init__(self, port, wallet=None):
        self.url = 'http://127.0.0.1:%d/' % port + ('wallet/' + wallet if wallet else '')

    def __call__(self, method, *params):
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': list(params)}).encode()
        req = urllib.request.Request(self.url, body, {
            'Authorization': 'Basic ' + base64.b64encode(b'u:p').decode(),
            'Content-Type': 'application/json'})
        try:
            raw = urllib.request.urlopen(req, timeout=120).read()
        except urllib.error.HTTPError as e:
            raw = e.read()
        r = json.loads(raw, parse_float=Decimal)
        if r.get('error'):
            raise RPCError(r['error'])
        return r['result']


def find_bitcoind():
    p = os.environ.get('BITCOIND') or shutil.which('bitcoind')
    if p:
        return p
    for pat in ('/usr/local/bin/bitcoind', '/opt/bitcoin*/bin/bitcoind',
                '/workspace/*/bitcoin*/bin/bitcoind', '/workspace/*/*/bitcoin*/bin/bitcoind',
                '/root/bitcoin*/bin/bitcoind'):
        hits = sorted(glob.glob(pat))
        if hits:
            return hits[0]
    raise SystemExit('FAIL: bitcoind not found')


def free_ports(n_nodes):
    '''Return [(p2p, rpc)] * n_nodes, all distinct, no rpc equal to any p2p + 1.'''
    for _ in range(50):
        with ExitStack() as stack:
            socks = [stack.enter_context(socket.socket()) for _ in range(2 * n_nodes)]
            for s in socks:
                s.bind(('127.0.0.1', 0))
            got = [s.getsockname()[1] for s in socks]
        pairs = [(got[2 * i], got[2 * i + 1]) for i in range(n_nodes)]
        p2p = {a for a, _ in pairs}
        rpc = {b for _, b in pairs}
        if len(set(got)) == len(got) and not rpc & {a + 1 for a in p2p} and max(p2p) < 65535:
            return pairs
    raise SystemExit('FAIL: could not allocate non-colliding ports')


def wait_until(fn, timeout, what):
    deadline = time.time() + timeout
    while time.time() < deadline:
        if fn():
            return
        time.sleep(0.2)
    raise SystemExit('FAIL: timeout waiting for ' + what)


class Node:
    def __init__(self, exe, name, port, rpcport, extra):
        self.dir = tempfile.mkdtemp(prefix='rt747_' + name + '_')
        self.port = port
        self.rpcport = rpcport
        args = [exe, '-datadir=' + self.dir, '-regtest', '-server=1', '-listen=1', '-listenonion=0',
                '-discover=0', '-dnsseed=0', '-fixedseeds=0', '-port=%d' % port,
                '-bind=127.0.0.1:%d' % port, '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1',
                '-rpcport=%d' % rpcport, '-rpcuser=u', '-rpcpassword=p', '-fallbackfee=0.0001',
                '-printtoconsole=0'] + extra
        self.proc = subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.rpc = RPC(rpcport)
        deadline = time.time() + 90
        while True:
            if self.proc.poll() is not None:
                tail = self.log_tail()
                shutil.rmtree(self.dir, ignore_errors=True)
                raise SystemExit('FAIL: bitcoind exited: ' + tail)
            try:
                self.rpc('getblockchaininfo')
                break
            except (OSError, RPCError, ValueError):
                if time.time() > deadline:
                    tail = self.log_tail()
                    self.proc.kill()
                    shutil.rmtree(self.dir, ignore_errors=True)
                    raise SystemExit('FAIL: rpc timeout: ' + tail)
                time.sleep(0.25)

    def log_tail(self):
        try:
            return (Path(self.dir) / 'regtest' / 'debug.log').read_text(errors='replace')[-800:]
        except OSError:
            return '(no debug.log)'

    def stop(self):
        try:
            self.rpc('stop')
            self.proc.wait(timeout=30)
        except Exception:
            self.proc.kill()
        shutil.rmtree(self.dir, ignore_errors=True)


def rb7(rb, o, journal, V, mode='rb7'):
    if rb is None:
        return 'original_absent', None
    if rb['modified'] != rb['base']:
        return 'fee_delta', None
    if rb['base'] != o['F']:
        return 'original_mismatch', None
    ch = rb['children']
    if any(x['modified'] != x['base'] for x in ch.values()):
        return 'fee_delta', None
    if (rb['count'] != 1 + len(ch)
            or rb['desc_fee'] != rb['base'] + sum(x['base'] for x in ch.values())
            or rb['desc_vsize'] != o['v'] + sum(x['vsize'] for x in ch.values())):
        return 'totals_mismatch', None
    jt = {j['txid']: j for j in journal}
    for t, x in ch.items():
        if t not in jt:
            return 'foreign_descendant', None
        if (x['base'], x['vsize']) != (jt[t]['fee'], jt[t]['vsize']):
            return 'record_mismatch', None
    present = {jt[t]['outpoint'] for t in ch}
    if any(j['outpoint'] not in present for j in journal):
        return 'own_child_hidden', None
    if mode == 'rb7':
        own = sum(jt[t]['fee'] for t in ch)
    else:
        own = sum(max(j['fee'] for j in journal if j['outpoint'] == op) for op in present)
    return 'priced', o['F'] + own + ceil_fee(INCR, V)


def grid():
    F = VO = 154
    o = {'F': F, 'v': VO}
    n_states = shown = under_delay = trust_over_bound = max_over = 0
    reasons = Counter()
    for V, n in product((111, 211, 442), (0, 1, 2)):
        for own in product(product((500, 2806, 50_000), ('both', 'C', 'P')), repeat=n):
            for tf, tl in [(0, None)] + list(product((1000, 1_000_000), ('C', 'P', 'both'))):
                for dlt in (0, 1_000_000, -250):
                    kids = [('own%d' % i, f, l, i) for i, (f, l) in enumerate(own)]
                    if tf:
                        kids.append(('third', tf, tl, 9))
                    on_c = [k for k in kids if k[2] in ('both', 'C')]
                    if dlt and not on_c:
                        continue
                    mod = {k[0]: k[1] for k in on_c}
                    if dlt:
                        mod[on_c[0][0]] += dlt
                    ch = {k[0]: {'base': k[1], 'modified': mod[k[0]], 'vsize': 111} for k in on_c}
                    rb = {'base': F, 'modified': F, 'count': 1 + len(ch), 'desc_fee': F + sum(mod.values()),
                          'desc_vsize': VO + 111 * len(ch), 'children': ch}
                    journal = [{'txid': k[0], 'fee': k[1], 'vsize': 111, 'outpoint': k[3]}
                               for k in kids if k[0] != 'third']
                    dec, q = rb7(rb, o, journal, V)
                    pm = F + sum(k[1] for k in kids if k[2] in ('both', 'P')) + V
                    bound = sum(k[1] for k in kids if k[0] != 'third' and k[2] == 'C')
                    trust = rb['desc_fee'] + V
                    n_states += 1
                    reasons[dec] += 1
                    hostile = dlt != 0 or (tf and tl in ('C', 'both'))
                    if trust - pm > bound:
                        trust_over_bound += 1
                    if hostile:
                        require(dec != 'priced', 'grid: hostile state priced %s' % (kids,))
                    if dec == 'priced':
                        shown += 1
                        over = q - pm
                        require(over <= bound, 'grid: over %d > own bound %d' % (over, bound))
                        if tl == 'P':
                            under_delay += int(over < 0)
                        else:
                            require(over >= 0, 'grid: underquote without a peer-only child %s' % (kids,))
                        max_over = max(max_over, over)
    return {'states': n_states, 'shown': shown, 'decisions': dict(reasons),
            'underquote_refused_peer_only_third_party': under_delay,
            'trust_readback_over_own_bound': trust_over_bound, 'rb7_max_over_sat': max_over}


def replay(C, P):
    c, p = C.rpc, P.rpc
    core = p('getnetworkinfo')['subversion']
    c('createwallet', 'w')
    c('createwallet', 'payee')
    w, pay = RPC(C.rpcport, 'w'), RPC(C.rpcport, 'payee')

    def new(wal):
        return wal('getnewaddress', '', 'bech32m')

    miner = new(w)
    c('addnode', '127.0.0.1:%d' % P.port, 'onetry')
    wait_until(lambda: c('getconnectioncount') >= 1, 30, 'p2p connect')
    c('generatetoaddress', 101, miner)
    fund, amounts = {}, {}
    for ph in PHASES:
        a5, a1 = new(w), new(w)
        amounts[a5], amounts[a1] = btc(5_000_000), btc(1_000_000)
        fund[ph] = (a5, a1)
    ftx = w('sendmany', '', amounts)
    c('generatetoaddress', 1, miner)
    tip = c('getbestblockhash')
    wait_until(lambda: p('getbestblockhash') == tip, 60, 'peer sync')
    c('setnetworkactive', False)
    p('setnetworkactive', False)
    wait_until(lambda: c('getconnectioncount') == 0 and p('getconnectioncount') == 0, 30, 'disconnect')
    coin, by_addr = {}, {}

    def register(d):
        for out in d['vout']:
            spk = out['scriptPubKey']
            coin[(d['txid'], out['n'])] = (spk['hex'], sat(out['value']))
            if spk.get('address'):
                by_addr[spk['address']] = (d['txid'], out['n'])

    register(c('decoderawtransaction', w('gettransaction', ftx)['hex']))

    def build(wal, ins, outs, data=None):
        o = [{a: btc(v)} for a, v in outs] + ([{'data': data}] if data else [])
        raw = c('createrawtransaction', [{'txid': t, 'vout': n, 'sequence': 0xfffffffd} for t, n in ins], o)
        prev = [{'txid': t, 'vout': n, 'scriptPubKey': coin[(t, n)][0], 'amount': btc(coin[(t, n)][1])}
                for t, n in ins]
        s = wal('signrawtransactionwithwallet', raw, prev)
        require(s['complete'], 'signing failed: %s' % s.get('errors'))
        return s['hex'], c('decoderawtransaction', s['hex'])

    def send(rpc, hx):
        try:
            rpc('sendrawtransaction', hx, 0)
            return True, None
        except RPCError as e:
            return False, e.args[0].get('message')

    def accepts(rpc, hx):
        r = rpc('testmempoolaccept', [hx], 0)[0]
        return r['allowed'], r.get('reject-reason')

    rdest = new(w)

    def original(ph):
        u5, u1 = by_addr[fund[ph][0]], by_addr[fund[ph][1]]
        dest, payto = new(w), new(pay)

        def mk(f):
            return [(dest, 5_000_000 - 1_200_000 - f), (payto, 1_200_000)]
        v = build(w, [u5], mk(1000))[1]['vsize']
        hx, d = build(w, [u5], mk(v))
        require(d['vsize'] == v, 'original vsize drift')
        register(d)
        return {'hex': hx, 'txid': d['txid'], 'F': v, 'v': v, 'u5': u5, 'u1': u1,
                'sweep': (d['txid'], 0), 'payout': (d['txid'], 1)}

    def child(o, fee):
        val = coin[o['sweep']][1]
        hx, d = build(w, [o['sweep']], [(new(w), val - fee)])
        register(d)
        return {'hex': hx, 'txid': d['txid'], 'fee': fee, 'vsize': d['vsize'], 'outpoint': o['sweep']}

    def replacement(o, shape, fee):
        ins = [o['u5']] if shape == 'one_input' else [o['u5'], o['u1']]
        total = sum(coin[i][1] for i in ins)
        hx, d = build(w, ins, [(rdest, total - fee)])
        return hx, d['vsize']

    def readback(o):
        try:
            e = c('getmempoolentry', o['txid'])
        except RPCError:
            return None
        desc = c('getmempooldescendants', o['txid'], True)
        return {'base': sat(e['fees']['base']), 'modified': sat(e['fees']['modified']),
                'count': e['descendantcount'], 'desc_fee': sat(e['fees']['descendant']),
                'desc_vsize': e['descendantsize'],
                'children': {t: {'base': sat(x['fees']['base']), 'modified': sat(x['fees']['modified']),
                                 'vsize': x['vsize']} for t, x in desc.items()}}

    def peer_exact(o, shape, V):
        e = p('getmempoolentry', o['txid'])
        m = sat(e['fees']['descendant']) + ceil_fee(INCR, V)
        ok_m = accepts(p, replacement(o, shape, m)[0])
        ok_m1 = accepts(p, replacement(o, shape, m - 1)[0])
        require(ok_m[0] and not ok_m1[0], 'peer minimum model off: %s %s m=%d %s %s'
                % (o['txid'][:12], shape, m, ok_m, ok_m1))
        return m, ok_m1[1]

    out = {}
    for ph in PHASES:
        o = original(ph)
        for rpc in (c, p):
            ok, why = send(rpc, o['hex'])
            require(ok, ph + ' original refused: ' + str(why))
        journal, notes = [], {}
        if ph == 'honest_own':
            a = child(o, OWN_FEE)
            journal = [a]
            for rpc in (c, p):
                require(send(rpc, a['hex'])[0], 'honest child refused')
        elif ph == 'own_unrelayed':
            a = child(o, OWN_FEE)
            journal = [a]
            require(send(c, a['hex'])[0], 'child refused by coordinator')
        elif ph == 'third_party_refused':
            hx, d = build(pay, [o['payout']], [(new(pay), 200_000)], data='00' * 103)
            okc, whyc = send(c, hx)
            okp, whyp = send(p, hx)
            require(okc and not okp, 'third-party child: coordinator %s %s peer %s %s' % (okc, whyc, okp, whyp))
            notes = {'third_party_fee_sat': 1_000_000, 'third_party_vsize': d['vsize'], 'peer_reject': whyp}
        elif ph == 'child_delta':
            a = child(o, OWN_FEE)
            journal = [a]
            for rpc in (c, p):
                require(send(rpc, a['hex'])[0], 'delta child refused')
            c('prioritisetransaction', a['txid'], 0, DELTA)
            notes = {'coordinator_child_delta_sat': DELTA}
        elif ph == 'own_alternatives':
            a = child(o, OWN_FEE)
            b = child(o, ALT_FEE)
            journal = [a, b]
            require(send(c, a['hex'])[0], 'alternative a refused by coordinator')
            require(send(p, b['hex'])[0], 'alternative b refused by peer')
            notes = {'coordinator_child_fee_sat': OWN_FEE, 'peer_child_fee_sat': ALT_FEE}
        elif ph == 'own_hidden':
            a = child(o, OWN_FEE)
            journal = [a]
            require(send(p, a['hex'])[0], 'hidden child refused by peer')
        rb = readback(o)
        require(rb is not None, ph + ' original missing on coordinator')
        e7, d7x, ea, dax = EXPECT[ph]
        rows = {}
        for shape in ('one_input', 'two_input'):
            V = replacement(o, shape, 1000)[1]
            m, why = peer_exact(o, shape, V)
            d7, q7 = rb7(rb, o, journal, V)
            da, qa = rb7(rb, o, journal, V, 'rb7a')
            g7 = None if q7 is None else q7 - m
            ga = None if qa is None else qa - m
            require((d7, g7) == (e7, d7x), '%s/%s RB7 %s %s, expected %s %s' % (ph, shape, d7, g7, e7, d7x))
            require((da, ga) == (ea, dax), '%s/%s RB7a %s %s, expected %s %s' % (ph, shape, da, ga, ea, dax))
            rows[shape] = {'replacement_vsize': V, 'peer_min_sat': m, 'peer_reject_at_m_minus_1': why,
                           'rb7': d7, 'rb7_quote_sat': q7, 'rb7_minus_peer_sat': g7,
                           'rb7a': da, 'rb7a_quote_sat': qa, 'rb7a_minus_peer_sat': ga}
        out[ph] = dict(notes, coordinator_children=len(rb['children']), journal_entries=len(journal),
                       original_fee_sat=o['F'], shapes=rows)
    return core, out


def main():
    tgt = ROOT / TARGET
    require(tgt.is_file(), 'missing ' + TARGET)
    target_sha = hashlib.sha256(tgt.read_bytes()).hexdigest()
    g = grid()
    exe = find_bitcoind()
    (pc, rc), (pp, rp) = free_ports(2)
    C = P = None
    try:
        C = Node(exe, 'coord', pc, rc, ['-datacarriersize=200'])
        P = Node(exe, 'peer', pp, rp, [])
        core, live = replay(C, P)
    finally:
        for n in (P, C):
            if n is not None:
                n.stop()
    under = {ph: live[ph]['shapes']['one_input']['rb7_minus_peer_sat'] for ph in live
             if live[ph]['shapes']['one_input']['rb7_minus_peer_sat'] is not None
             and live[ph]['shapes']['one_input']['rb7_minus_peer_sat'] < 0}
    result = {'turn': 747, 'role': 'Red-Team', 'target': TARGET, 'target_sha256': target_sha,
              'peer_core': core, 'grid': g, 'live': live,
              'rb7_live_underquote_phases': under,
              'rb7a_live_exact_or_bounded': True,
              'scope': 'fee display only; consensus, R5.4, R8, R9.1 unaffected'}
    print(json.dumps(result, indent=2, sort_keys=True, default=str))
    print('PASS: RB7 live two-node audit (%d grid states, %d live phases x 2 shapes)'
          % (g['states'], len(live)))


if __name__ == '__main__':
    main()
