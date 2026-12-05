#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0413 R8 (Turn 1023): W-OTS-DEPTH wallet-exclusive branch.

R8's W-OTS-DEPTH treats a funding transaction as final when it is at depth
>= D_f, OR when it is wallet-exclusive and its inputs are final recursively.
'Wallet-exclusive' does not mean 'txid-fixed':

  RT-SELFBUMP     The owner's own wallet re-txids an unconfirmed exclusive
                  parent (bumpfee, or a full-RBF conflicting send) after a
                  one-time key has signed against one of its outpoints.
  RT-LEGACY-MALL  The exclusive parent spends a legacy (non-witness) input; a
                  miner flips the ECDSA S value (LOW_S is policy, not
                  consensus) and mines the high-S copy under a new txid.

Both attacks run on a disposable Bitcoin Core 28 regtest node. The one-time
signature is stood in for by a BIP-341 key-path signature from a separate
wallet over the parent outpoint; like every SIT-BIP-0413 hash type it commits
to the prevout txid, so a re-txid invalidates it permanently.

Harness note: every reserved test coin is locked (lockunspent) until its own
phase uses it, and the parent's change goes to a getrawchangeaddress output so
bumpfee lowers that change output instead of pulling in another owner coin.

Proposed R8.1 rule W-OTS-TXIDFIX: the exclusive branch qualifies only if
(i) every input of the exclusive transaction spends a witness program, and
(ii) the wallet durably records an RBF lock on it before the first one-time
signature over any of its outputs, and afterwards refuses bumpfee, conflicting
sends and abandon-respend (fee increases by CPFP only); multi-device wallets
must replicate the lock before signing or fall back to depth D_f.
'''
import importlib.util, itertools, json, os, socket, subprocess, sys, tempfile, time
from decimal import Decimal
from pathlib import Path
import z3

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
R8_PATH = REPO / 'specs' / 'drafts' / 'sit_bip_0413_r8_sole_depth_wallet_profile.py'
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
T = int(os.environ.get('OTS_R81_TRIALS', '4'))


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, str(path))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


R8 = load('sit_bip_0413_r8', R8_PATH)
D_F = R8.D_F


def require(cond, detail):
    if not cond:
        raise RuntimeError(str(detail))


# ---------------- graph rules ----------------

def node(depth, exclusive=False, parents=(), witness_only=True, locked=False):
    return {'depth': depth, 'exclusive': exclusive, 'parents': list(parents),
            'witness_only': witness_only, 'locked': locked}


def r8_admits(f):
    return bool(R8.RT.funding_final(f, D_F))


def txidfix_admits(f):
    if f['depth'] >= D_F:
        return True
    return (f['exclusive'] and f['witness_only'] and f['locked']
            and all(txidfix_admits(g) for g in f['parents']))


def graph_grid():
    opts = [(d, e, w, l) for d in (0, D_F - 1, D_F) for e in (False, True)
            for w in (False, True) for l in (False, True)]
    cases = r8_adm = fix_adm = r8_over = fix_not_subset = 0
    for L in range(1, 4):
        for prefix in itertools.product(opts, repeat=L - 1):
            for top in (0, D_F - 1, D_F):
                f = node(top)
                for d, e, w, l in reversed(prefix):
                    f = node(d, e, [f], w, l)
                a, b = r8_admits(f), txidfix_admits(f)
                cases += 1
                r8_adm += a
                fix_adm += b
                r8_over += int(a and not b)
                fix_not_subset += int(b and not a)
    return {'cases': cases, 'r8_admitted': r8_adm, 'txidfix_admitted': fix_adm,
            'r8_admits_txid_mutable': r8_over, 'txidfix_admits_outside_r8': fix_not_subset}


def z3_check():
    out = {}
    for name, hardened in (('R8_exclusive_branch_kill', False), ('R81_txidfix_kill', True)):
        s = z3.Solver()
        excl, wit, lock, deep = z3.Bools('excl wit lock deep')
        third_mall = z3.Bool('third_mall')
        self_repl = z3.Bool('self_repl')
        s.add(z3.Not(deep), excl)
        s.add(z3.Implies(third_mall, z3.Not(wit)))   # witness-only txids are third-party fixed
        s.add(z3.Implies(self_repl, z3.Not(lock)))   # locked parents are never replaced by the owner
        admits = z3.And(excl, wit, lock) if hardened else excl
        s.add(admits, z3.Or(third_mall, self_repl))
        out[name] = str(s.check())
    return out


# ---------------- ECDSA S flip ----------------

def flip_der(sig_ht):
    der, ht = sig_ht[:-1], sig_ht[-1:]
    require(der[0] == 0x30 and der[2] == 0x02, 'not DER')
    rlen = der[3]
    r = der[4:4 + rlen]
    require(der[4 + rlen] == 0x02, 'no S')
    slen = der[5 + rlen]
    s = int.from_bytes(der[6 + rlen:6 + rlen + slen], 'big')
    require(0 < s <= N // 2, 'signature was not low-S')
    s2 = N - s
    sb = s2.to_bytes((s2.bit_length() + 7) // 8, 'big')
    if sb[0] & 0x80:
        sb = b'\x00' + sb
    body = b'\x02' + bytes([rlen]) + r + b'\x02' + bytes([len(sb)]) + sb
    return b'\x30' + bytes([len(body)]) + body + ht


def replace_once(raw_hex, old, new):
    o, n = old.hex(), new.hex()
    require(raw_hex.count(o) == 1, 'ambiguous replacement')
    return raw_hex.replace(o, n)


# ---------------- regtest ----------------

def measure(rpc):
    net = rpc('getnetworkinfo')
    require(net['version'] // 10000 == 28, net['subversion'])
    for w in ('miner', 'owner', 'otk'):
        rpc('createwallet', w)
    maddr = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 110, maddr)

    kinds = ('e1a', 'e1b', 'e1c', 'e2', 'e2w')
    pending, sends = [], 0
    for k in kinds:
        for _ in range(T):
            a = rpc('getnewaddress', '', 'legacy' if k == 'e2' else 'bech32', wallet='owner')
            rpc('sendtoaddress', a, '1.00000000', wallet='miner')
            pending.append((k, a))
            sends += 1
            if sends % 8 == 0:
                rpc('generatetoaddress', 1, maddr)
    rpc('generatetoaddress', D_F + 1, maddr)
    coins = {k: [] for k in kinds}
    for k, a in pending:
        u = rpc('listunspent', 1, 9999999, [a], wallet='owner')
        require(len(u) == 1 and Decimal(u[0]['amount']) == Decimal('1'), u)
        require(u[0]['confirmations'] >= D_F, u[0])
        coins[k].append(u[0])

    # Reserve every test coin: wallet coin selection (bumpfee, sends) must never
    # consume a coin that a later phase will spend explicitly.
    reserved = [{'txid': c['txid'], 'vout': c['vout']} for k in kinds for c in coins[k]]
    require(rpc('lockunspent', False, reserved, wallet='owner') is not None, 'lockunspent')
    require(len(rpc('listlockunspent', wallet='owner')) == len(reserved), 'lock count')

    def parent(c):
        op = {'txid': c['txid'], 'vout': c['vout']}
        rpc('lockunspent', True, [op], wallet='owner')
        otk_addr = rpc('getnewaddress', '', 'bech32m', wallet='otk')
        chg = rpc('getrawchangeaddress', 'bech32', wallet='owner')
        raw = rpc('createrawtransaction', [op],
                  [{otk_addr: '0.50000000'}, {chg: '0.49998000'}], 0, True)
        s = rpc('signrawtransactionwithwallet', raw, wallet='owner')
        require(s['complete'], s)
        dec = rpc('decoderawtransaction', s['hex'])
        spk = rpc('getaddressinfo', otk_addr, wallet='otk')['scriptPubKey']
        return s['hex'], dec, spk

    def ots_child(ptxid, spk):
        dest = rpc('getnewaddress', '', 'bech32m', wallet='otk')
        raw = rpc('createrawtransaction', [{'txid': ptxid, 'vout': 0}], [{dest: '0.49998000'}], 0, True)
        s = rpc('signrawtransactionwithwallet', raw,
                [{'txid': ptxid, 'vout': 0, 'scriptPubKey': spk, 'amount': '0.50000000'}], wallet='otk')
        require(s['complete'], s)
        return s['hex'], rpc('decoderawtransaction', s['hex'])['txid']

    def child_dead(chex):
        r = rpc('testmempoolaccept', [chex])[0]
        return (not r['allowed']), r.get('reject-reason', '')

    res = {k: [] for k in kinds}
    for c in coins['e1a']:
        p, dec, spk = parent(c)
        ptxid = rpc('sendrawtransaction', p)
        chex, _ = ots_child(ptxid, spk)          # signed, not yet broadcast
        new = rpc('bumpfee', ptxid, {'fee_rate': 50}, wallet='owner')['txid']
        nd = rpc('decoderawtransaction', rpc('gettransaction', new, wallet='owner')['hex'])
        require([(i['txid'], i['vout']) for i in nd['vin']] == [(c['txid'], c['vout'])],
                ('bumpfee changed the input set', nd['vin']))
        rpc('generatetoaddress', 1, maddr)
        dead, why = child_dead(chex)
        conf = rpc('gettransaction', new, wallet='owner')['confirmations']
        res['e1a'].append({'r8_admits': r8_admits(node(0, True, [node(D_F)], True, False)),
                           'txidfix_admits': txidfix_admits(node(0, True, [node(D_F)], True, False)),
                           'retxid': new != ptxid and conf >= 1, 'stranded': dead, 'reason': why})

    for c in coins['e1b']:
        p, dec, spk = parent(c)
        ptxid = rpc('sendrawtransaction', p)
        chex, ctxid = ots_child(ptxid, spk)
        rpc('sendrawtransaction', chex)
        try:
            rpc('bumpfee', ptxid, {'fee_rate': 50}, wallet='owner')
            bump = 'accepted'
        except RuntimeError as e:
            bump = 'refused: ' + str(e)[:120]
        if bump == 'accepted':
            rid = None
        else:
            a = rpc('getnewaddress', '', 'bech32', wallet='owner')
            raw = rpc('createrawtransaction', [{'txid': c['txid'], 'vout': c['vout']}],
                      [{a: '0.99900000'}], 0, True)
            s = rpc('signrawtransactionwithwallet', raw, wallet='owner')
            require(s['complete'], s)
            rid = rpc('sendrawtransaction', s['hex'])
        evicted = ctxid not in rpc('getrawmempool')
        rpc('generatetoaddress', 1, maddr)
        dead, why = child_dead(chex)
        res['e1b'].append({'r8_admits': r8_admits(node(0, True, [node(D_F)], True, False)),
                           'txidfix_admits': txidfix_admits(node(0, True, [node(D_F)], True, False)),
                           'core_bumpfee': bump, 'fullrbf_conflict_txid': rid,
                           'child_evicted': evicted, 'stranded': dead, 'reason': why})

    for c in coins['e1c']:
        p, dec, spk = parent(c)
        ptxid = rpc('sendrawtransaction', p)
        chex, ctxid = ots_child(ptxid, spk)
        rpc('sendrawtransaction', chex)
        a = rpc('getnewaddress', '', 'bech32', wallet='owner')
        raw = rpc('createrawtransaction', [{'txid': ptxid, 'vout': 1}], [{a: '0.49898000'}], 0, True)
        s = rpc('signrawtransactionwithwallet', raw, wallet='owner')
        require(s['complete'], s)
        rpc('sendrawtransaction', s['hex'])
        rpc('generatetoaddress', 1, maddr)
        cc = rpc('gettransaction', ctxid, wallet='otk')['confirmations']
        f = node(0, True, [node(D_F)], True, True)
        res['e1c'].append({'r8_admits': r8_admits(f), 'txidfix_admits': txidfix_admits(f),
                           'child_confirmed': cc >= 1, 'stranded': cc < 1})

    for c in coins['e2']:
        p, dec, spk = parent(c)
        ptxid = dec['txid']
        old = bytes.fromhex(dec['vin'][0]['scriptSig']['hex'])
        L = old[0]
        sig, rest = old[1:1 + L], old[1 + L:]
        nsig = flip_der(sig)
        new = bytes([len(nsig)]) + nsig + rest
        require(len(old) < 253 and len(new) < 253, 'scriptSig length')
        hi = replace_once(p, bytes([len(old)]) + old, bytes([len(new)]) + new)
        hitxid = rpc('decoderawtransaction', hi)['txid']
        pol = rpc('testmempoolaccept', [hi])[0]
        rpc('sendrawtransaction', p)
        chex, _ = ots_child(ptxid, spk)
        bh = rpc('generateblock', maddr, [hi])['hash']
        mined = rpc('getblock', bh)['tx']
        dead, why = child_dead(chex)
        f = node(0, True, [node(D_F)], False, True)
        res['e2'].append({'r8_admits': r8_admits(f), 'txidfix_admits': txidfix_admits(f),
                          'high_s_relay_allowed': pol['allowed'], 'high_s_relay_reason': pol.get('reject-reason', ''),
                          'high_s_mined': hitxid in mined and hitxid != ptxid,
                          'stranded': dead, 'reason': why})

    for c in coins['e2w']:
        p, dec, spk = parent(c)
        sig = bytes.fromhex(dec['vin'][0]['txinwitness'][0])
        nsig = flip_der(sig)
        hi = replace_once(p, bytes([len(sig)]) + sig, bytes([len(nsig)]) + nsig)
        hd = rpc('decoderawtransaction', hi)
        res['e2w'].append({'txid_unchanged': hd['txid'] == dec['txid'],
                           'wtxid_changed': hd['hash'] != dec['hash']})
    return net['subversion'], res


def on_node():
    with tempfile.TemporaryDirectory(prefix='sitoshi-r81-') as d:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        flags = ['-regtest', '-datadir=' + d, '-rpcport=' + str(port)]
        with open(Path(d) / 'node.log', 'w+') as log:
            proc = subprocess.Popen(['bitcoind', *flags, '-server=1', '-listen=0', '-networkactive=0',
                                     '-fallbackfee=0.00010000', '-mempoolfullrbf=1', '-printtoconsole=1'],
                                    stdout=log, stderr=subprocess.STDOUT)
            cli = ['bitcoin-cli', *flags, '-rpcclienttimeout=90']

            def rpc(method, *args, wallet=None):
                vals = [a if isinstance(a, str) else json.dumps(a) for a in args]
                base = cli + ([] if wallet is None else ['-rpcwallet=' + wallet])
                call = subprocess.run([*base, method, *vals], capture_output=True, text=True, timeout=100)
                require(call.returncode == 0, (method, call.stderr.strip()))
                out = call.stdout.strip()
                if out.startswith(('{', '[')):
                    return json.loads(out, parse_float=Decimal)
                return out
            try:
                ready = subprocess.run([*cli, '-rpcwait', '-rpcwaittimeout=30', 'getblockcount'],
                                       capture_output=True, text=True, timeout=40)
                if ready.returncode or proc.poll() is not None:
                    log.seek(0)
                    raise RuntimeError(ready.stderr + log.read()[-1800:])
                return measure(rpc)
            finally:
                if proc.poll() is None:
                    proc.terminate()
                    try:
                        proc.wait(timeout=30)
                    except subprocess.TimeoutExpired:
                        proc.kill()
                        proc.wait()


def count(rows, key):
    return sum(1 for r in rows if r.get(key))


def main():
    t0 = time.time()
    failures = []
    core, res = on_node()

    grid = graph_grid()
    if grid['r8_admits_txid_mutable'] == 0:
        failures.append('graph grid: R8 never admits a txid-mutable exclusive parent %s' % grid)
    if grid['txidfix_admits_outside_r8'] != 0:
        failures.append('graph grid: TXIDFIX is not a restriction of R8 %s' % grid)

    zq = z3_check()
    if zq != {'R8_exclusive_branch_kill': 'sat', 'R81_txidfix_kill': 'unsat'}:
        failures.append('z3 %s' % zq)

    summary = {}
    for k in ('e1a', 'e1b', 'e2'):
        rows = res[k]
        summary[k] = {'trials': len(rows), 'r8_admits': count(rows, 'r8_admits'),
                      'txidfix_admits': count(rows, 'txidfix_admits'),
                      'stranded': count(rows, 'stranded')}
        if len(rows) != T:
            failures.append('%s ran %d/%d trials' % (k, len(rows), T))
        for key, want in (('r8_admits', T), ('txidfix_admits', 0), ('stranded', T)):
            if summary[k][key] != want:
                failures.append('%s %s %d/%d' % (k, key, summary[k][key], T))
    summary['e1a']['retxid_confirmed'] = count(res['e1a'], 'retxid')
    if summary['e1a']['retxid_confirmed'] != T:
        failures.append('e1a retxid %d/%d' % (summary['e1a']['retxid_confirmed'], T))
    summary['e1b']['child_evicted'] = count(res['e1b'], 'child_evicted')
    if summary['e1b']['child_evicted'] != T:
        failures.append('e1b child_evicted %d/%d' % (summary['e1b']['child_evicted'], T))
    summary['e2']['high_s_mined'] = count(res['e2'], 'high_s_mined')
    summary['e2']['high_s_relay_allowed'] = count(res['e2'], 'high_s_relay_allowed')
    if summary['e2']['high_s_mined'] != T:
        failures.append('e2 high_s_mined %d/%d' % (summary['e2']['high_s_mined'], T))
    if summary['e2']['high_s_relay_allowed'] != 0:
        failures.append('e2 high-S relayed under policy %d/%d' % (summary['e2']['high_s_relay_allowed'], T))

    rows = res['e1c']
    summary['e1c'] = {'trials': len(rows), 'r8_admits': count(rows, 'r8_admits'),
                      'txidfix_admits': count(rows, 'txidfix_admits'),
                      'child_confirmed': count(rows, 'child_confirmed'),
                      'stranded': count(rows, 'stranded')}
    for key, want in (('trials', T), ('r8_admits', T), ('txidfix_admits', T),
                      ('child_confirmed', T), ('stranded', 0)):
        if summary['e1c'][key] != want:
            failures.append('e1c %s %d/%d' % (key, summary['e1c'][key], T))

    rows = res['e2w']
    summary['e2w'] = {'trials': len(rows), 'txid_unchanged': count(rows, 'txid_unchanged'),
                      'wtxid_changed': count(rows, 'wtxid_changed')}
    for key in ('trials', 'txid_unchanged', 'wtxid_changed'):
        if summary['e2w'][key] != T:
            failures.append('e2w %s %d/%d' % (key, summary['e2w'][key], T))

    report = {
        'audit': 'Red-Team review of SIT-BIP-0413 R8 W-OTS-DEPTH wallet-exclusive branch',
        'validator': 'specs/drafts/sit_bip_0413_r8_sole_depth_wallet_profile.py imported unmodified',
        'core': core, 'trials': T, 'D_f': D_F,
        'graph_grid': grid, 'z3': zq, 'summary': summary, 'results': res,
        'attacks': {
            'RT-SELFBUMP': 'owner bumpfee (e1a) or full-RBF conflicting send (e1b) re-txids an unconfirmed exclusive parent after the one-time key signed; child permanently invalid',
            'RT-LEGACY-MALL': 'exclusive parent with a legacy input; miner mines the high-S ECDSA copy (policy-rejected, consensus-valid) under a new txid; child permanently invalid (e2)'},
        'controls': {
            'e1c': 'locked parent, fee raised by CPFP only: one-time child confirms',
            'e2w': 'S flip on a P2WPKH input changes wtxid only; txid fixed'},
        'proposed_r81_rule': {
            'W-OTS-TXIDFIX': 'exclusive branch qualifies only if every input spends a witness program and the wallet durably records an RBF lock before the first one-time signature over any output, then refuses bumpfee, conflicting sends and abandon-respend (CPFP only); multi-device wallets replicate the lock before signing or fall back to depth D_f'},
        'scope': 'Bitcoin Core 28 regtest, -mempoolfullrbf=1; one-time signature modelled by a BIP-341 key-path signature committing to the parent outpoint; reserved test coins isolated with lockunspent.',
        'elapsed_s': round(time.time() - t0, 2),
        'failures': failures,
        'status': 'PASS' if not failures else 'FAIL'}
    print(json.dumps(report, indent=1, sort_keys=True, default=str))
    sys.exit(1 if failures else 0)


if __name__ == '__main__':
    main()
