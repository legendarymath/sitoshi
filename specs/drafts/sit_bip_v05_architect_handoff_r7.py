#!/usr/bin/env python3
'''v0.5 Architect handoff R7: release signer replay on Core 28 wallet sweeps.

Release Editor Turn 701 left one v0.5 item open: release_signer_replay. Handoff R5
proved the display order on Surveyor's synthetic wire fixtures; handoff R6 proved
the sigma arithmetic matches Core's integer fee boundary from Benchmarker's
recorded sizes. This gate joins them on real bytes. For each of Turn 685's six
Taproot sweeps it builds the prior and replacement with a Core 28 wallet and
hands the release signer only raw transactions and raw funding transactions.
The signer, with no RPC access:
  1. reads each input's hash type from its witness and refuses unless all are
     DEFAULT (64-byte Schnorr) or ALL;
  2. strips witnesses and runs Surveyor's check_pair (Turn 692) on both
     transactions against funding bodies keyed by recomputed txid;
  3. derives the prior fee from the authenticated funding amounts, the weights
     from the serialized bytes and S from the output scripts;
  4. only then calls the frozen sigma display (Turn 683, [20,20]).
Core must admit the replacement at the displayed fee and refuse it 1 sat lower
in all 6 cases. Seven negative controls built from the same chain must be
withheld with no sigma call. Display rule only; no consensus change.
'''
import hashlib
import importlib.util
import json
import os
import shutil
import socket
import subprocess
import sys
import tempfile
import time
from decimal import Decimal
from io import BytesIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SELF = 'specs/drafts/sit_bip_v05_architect_handoff_r7.py'
SIGMA = 'specs/drafts/sit_bip_0102_r57_g4o_sigma_v05_freeze.py'
ELIG = 'implementation/crypto/sweep_pair_prevout_eligibility.py'
PINNED = {
    SIGMA: '2f1ceae9558c613d841d0f2f81d1ba98806ef089d220b93c8d4b5378bc17d03e',
    ELIG: '148217c77acf9b68c0cef51abf60f069e386f7714efdd0457e138fc9462bc69a',
}
COIN = 100_000_000
CASES = ((8, 50), (8, 1000), (32, 50), (32, 1000), (64, 50), (64, 1000))
# (prior vsize, replacement vsize, sigma display = Core minimum), from handoff R6 / Turn 685.
PINS = {
    (8, 50): (514, 516, 26216), (8, 1000): (514, 516, 516001),
    (32, 50): (1894, 1902, 96602), (32, 1000): (1894, 1902, 1902002),
    (64, 50): (3734, 3750, 190450), (64, 1000): (3734, 3750, 3750004),
}
STRICT_SHORT = {(32, 1000): 1, (64, 1000): 3}
SIGHASH_OK = (0x00, 0x01)
HT_MSG = 'device signature hash type not DEFAULT or ALL'
LOOKUP = 'missing or mismatched funding body'
NEG_WANT = {
    'p2wpkh_input': 'replacement input 8: ineligible funding script',
    'anyonecanpay': HT_MSG,
    'sighash_none': HT_MSG,
    'missing_parent': 'prior input 0: ' + LOOKUP,
    'substituted_parent': 'prior input 0: ' + LOOKUP,
    'unrelated': 'no direct conflict',
    'unstripped_body': 'expected stripped transaction with inputs',
}


def fail(msg):
    print('FAIL v0.5 Architect handoff R7: ' + msg)
    sys.exit(1)


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def sha(rel):
    path = ROOT / rel
    if not path.is_file():
        fail('missing ' + rel)
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(rel, name):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class Reader:
    def __init__(self, raw):
        self.s = BytesIO(raw)

    def take(self, k):
        d = self.s.read(k)
        if len(d) != k:
            raise ValueError('truncated transaction')
        return d

    def cs(self):
        t = self.take(1)[0]
        if t < 253:
            return t
        return int.from_bytes(self.take({253: 2, 254: 4, 255: 8}[t]), 'little')

    def var(self):
        return self.take(self.cs())


def split_tx(raw):
    '''Parse a serialized transaction: stripped bytes, inputs, outputs, witnesses, weight.'''
    r = Reader(raw)
    version = r.take(4)
    segwit = len(raw) > 6 and raw[4] == 0 and raw[5] == 1
    if segwit:
        r.take(2)
    start = r.s.tell()
    ins = []
    for _ in range(r.cs()):
        prev = r.take(32)
        idx = int.from_bytes(r.take(4), 'little')
        r.var()
        r.take(4)
        ins.append((prev, idx))
    outs = []
    for _ in range(r.cs()):
        value = int.from_bytes(r.take(8), 'little')
        outs.append((value, r.var()))
    end = r.s.tell()
    wits = []
    if segwit:
        for _ in ins:
            wits.append([r.var() for _ in range(r.cs())])
    lock = r.take(4)
    if r.s.read(1):
        raise ValueError('trailing transaction bytes')
    stripped = version + raw[start:end] + lock
    return {'stripped': stripped, 'ins': ins, 'outs': outs, 'wits': wits,
            'weight': 3 * len(stripped) + len(raw)}


def sigop_cost(spk):
    '''Core 28 legacy sigop count of one script (no key-count lookahead), times 4.'''
    n = i = 0
    while i < len(spk):
        op = spk[i]
        i += 1
        if 1 <= op <= 75:
            i += op
        elif op in (0x4c, 0x4d, 0x4e):
            w = {0x4c: 1, 0x4d: 2, 0x4e: 4}[op]
            if i + w > len(spk):
                break
            i += w + int.from_bytes(spk[i:i + w], 'little')
        elif op in (0xac, 0xad):
            n += 1
        elif op in (0xae, 0xaf):
            n += 20
    return 4 * n


class CountingStore(dict):
    lookups = 0

    def get(self, key, default=None):
        self.lookups += 1
        return super().get(key, default)


def make_signer(elig, sigma):
    '''Release display path: hash types, then authenticated prevouts, then sigma.'''
    stats = {'sigma_calls': 0}

    def hashtypes(tx):
        out = []
        for w in tx['wits']:
            if len(w) == 1 and len(w[0]) in (64, 65):
                out.append(0 if len(w[0]) == 64 else w[0][64])
            elif len(w) == 2 and len(w[1]) == 33 and w[0]:
                out.append(w[0][-1])
            else:
                raise elig.Withhold('unrecognised device witness')
        return out

    def signer(prior_raw, repl_raw, store):
        p, q = split_tx(prior_raw), split_tx(repl_raw)
        hts = hashtypes(p) + hashtypes(q)
        if not hts or any(h not in SIGHASH_OK for h in hts):
            raise elig.Withhold(HT_MSG)
        counts = elig.check_pair(p['stripped'], q['stripped'], store)
        value_in = sum(split_tx(store[prev])['outs'][idx][0] for prev, idx in p['ins'])
        fee = value_in - sum(v for v, _ in p['outs'])
        s_p = sum(sigop_cost(s) for _, s in p['outs'])
        s_r = sum(sigop_cost(s) for _, s in q['outs'])
        stats['sigma_calls'] += 1
        shown = sigma.display(fee, p['weight'], q['weight'], s_p, s_r, 20, 20)
        return {'counts': list(counts), 'prior_fee': fee, 'w_prior': p['weight'],
                'w_repl': q['weight'], 's_p': s_p, 's_r': s_r, 'display': shown}
    return signer, stats


def start_node(datadir):
    daemon = shutil.which(os.environ.get('BITCOIND', 'bitcoind'))
    cli = shutil.which(os.environ.get('BITCOIN_CLI', 'bitcoin-cli'))
    require(daemon and cli, 'bitcoind / bitcoin-cli not found')
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        port = sock.getsockname()[1]
    flags = ['-regtest', '-datadir=' + datadir, '-rpcport=%d' % port]
    node = subprocess.Popen([daemon, *flags, '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0',
                             '-printtoconsole=0', '-fallbackfee=0.0002',
                             '-incrementalrelayfee=0.00001000', '-minrelaytxfee=0.00001000'],
                            stdout=subprocess.DEVNULL)

    def rpc(method, *args):
        params = [a if isinstance(a, str) else json.dumps(a, separators=(',', ':')) for a in args]
        res = subprocess.run([cli, *flags, '-rpcwait', '-rpcwaittimeout=30', method, *params],
                             capture_output=True, text=True, timeout=60)
        require(res.returncode == 0, method + ': ' + res.stderr.strip())
        out = res.stdout.strip()
        return json.loads(out, parse_float=Decimal) if out.startswith(('{', '[')) else out
    return node, rpc


def stop_node(node):
    if node.poll() is None:
        node.terminate()
        try:
            node.wait(timeout=15)
        except subprocess.TimeoutExpired:
            node.kill()
            node.wait()


def replay(datadir, elig, sigma):
    node, rpc = start_node(datadir)
    try:
        info = rpc('getnetworkinfo')
        require(280000 <= info['version'] < 290000, 'expected Core 28.x')
        rpc('createwallet', 'h7')
        mine = rpc('getnewaddress', '', 'bech32m')
        rpc('generatetoaddress', 330, mine)
        wpkh_addr = rpc('getnewaddress', '', 'bech32')
        wpkh_txid = rpc('sendtoaddress', wpkh_addr, '1.0')
        rpc('generatetoaddress', 1, mine)
        coins = sorted((c for c in rpc('listunspent', 101)
                        if c['spendable'] and c['scriptPubKey'].startswith('5120')),
                       key=lambda c: (c['txid'], c['vout']))
        need = sum(n for n, _ in CASES) + 8
        require(len(coins) >= need, 'only %d mature Taproot coins' % len(coins))
        coins = coins[:need]
        wpkh = [c for c in rpc('listunspent', 1) if c['txid'] == wpkh_txid and c.get('address') == wpkh_addr]
        require(len(wpkh) == 1 and wpkh[0]['scriptPubKey'].startswith('0014'), 'P2WPKH control coin missing')
        store = CountingStore()
        for t in sorted({c['txid'] for c in coins} | {wpkh_txid}):
            body = split_tx(bytes.fromhex(rpc('gettransaction', t)['hex']))['stripped']
            key = elig.txid(body)
            require(key[::-1].hex() == t, 'funding body does not hash to ' + t)
            store[key] = body
        signer, stats = make_signer(elig, sigma)

        def sign(sub, fee, mode, dest):
            inputs = [{'txid': c['txid'], 'vout': c['vout'], 'sequence': 4294967293} for c in sub]
            total = sum(int(c['amount'] * COIN) for c in sub)
            raw = rpc('createrawtransaction', inputs, [{dest: format(Decimal(total - fee) / COIN, '.8f')}])
            signed = rpc('signrawtransactionwithwallet', raw, [], mode)
            require(signed['complete'], 'wallet could not sign (%s)' % mode)
            tx = rpc('decoderawtransaction', signed['hex'])
            require(total - int(tx['vout'][0]['value'] * COIN) == fee, 'signed fee mismatch')
            return bytes.fromhex(signed['hex']), tx

        def accept(raw):
            res, = rpc('testmempoolaccept', [raw.hex()])
            return res

        rows, neg, off = [], {}, 0
        for n, rate in CASES:
            sub = coins[off:off + n]
            off += n
            dest = rpc('getnewaddress', '', 'bech32m')
            _, pilot = sign(sub, 10000, 'DEFAULT', dest)
            prior_fee = rate * pilot['vsize']
            prior_raw, prior = sign(sub, prior_fee, 'DEFAULT', dest)
            prior_id = rpc('sendrawtransaction', prior_raw.hex())
            entry = rpc('getmempoolentry', prior_id)
            require(int(entry['fees']['base'] * COIN) == prior_fee, 'prior fee readback')
            draft_raw, draft = sign(sub, prior_fee + 1, 'ALL', dest)
            got = signer(prior_raw, draft_raw, store)
            shown = got['display']
            final_raw, final = sign(sub, shown, 'ALL', dest)
            again = signer(prior_raw, final_raw, store)
            at = accept(final_raw)
            below = accept(sign(sub, shown - 1, 'ALL', dest)[0])
            v, V = entry['vsize'], at.get('vsize', final['vsize'])
            strict = max(prior_fee + V, prior_fee * V // v + 1)
            strict_res = None
            if strict < shown - 1:
                strict_res = accept(sign(sub, strict, 'ALL', dest)[0])['allowed']
            elif strict == shown - 1:
                strict_res = below['allowed']
            rows.append({
                'inputs': n, 'prior_rate_sat_per_vb': rate,
                'prior_vsize': v, 'replacement_vsize': V,
                'prior_fee_core_sat': prior_fee, 'prior_fee_authenticated_sat': got['prior_fee'],
                'weights_signer': [got['w_prior'], got['w_repl']],
                'weights_core': [prior['weight'], draft['weight'], final['weight']],
                's_p': got['s_p'], 's_r': got['s_r'], 'counts': got['counts'],
                'display_sat': shown, 'display_on_final_bytes_sat': again['display'],
                'core_admits_display': at['allowed'],
                'one_below_admitted': below['allowed'], 'one_below_reason': below.get('reject-reason', ''),
                'strict_ratio_sat': strict, 'strict_ratio_admitted': strict_res,
            })
            if (n, rate) == (8, 50):
                def expect(label, fn):
                    before = stats['sigma_calls']
                    try:
                        fn()
                        neg[label] = {'reason': None, 'ok': False}
                    except elig.Withhold as exc:
                        neg[label] = {'reason': str(exc),
                                      'ok': str(exc) == NEG_WANT[label] and stats['sigma_calls'] == before}
                mixed_raw, _ = sign(sub + wpkh, prior_fee + 5000, 'ALL', dest)
                expect('p2wpkh_input', lambda: signer(prior_raw, mixed_raw, store))
                for label, mode in (('anyonecanpay', 'ALL|ANYONECANPAY'), ('sighash_none', 'NONE')):
                    odd_raw, _ = sign(sub, prior_fee + 1000, mode, dest)
                    empty = CountingStore()
                    expect(label, lambda: signer(prior_raw, odd_raw, empty))
                    neg[label]['funding_lookups'] = empty.lookups
                    neg[label]['ok'] = neg[label]['ok'] and empty.lookups == 0
                first = split_tx(prior_raw)['ins'][0][0]
                missing = CountingStore(store)
                del missing[first]
                expect('missing_parent', lambda: signer(prior_raw, final_raw, missing))
                swapped = CountingStore(store)
                swapped[first] = store[bytes.fromhex(coins[-1]['txid'])[::-1]]
                expect('substituted_parent', lambda: signer(prior_raw, final_raw, swapped))
                un_raw, _ = sign(coins[-8:], 10000, 'ALL', dest)
                expect('unrelated', lambda: signer(prior_raw, un_raw, store))
                expect('unstripped_body',
                       lambda: elig.check_pair(prior_raw, split_tx(final_raw)['stripped'], store))
            new_id = rpc('sendrawtransaction', final_raw.hex())
            pool = set(rpc('getrawmempool'))
            rows[-1]['replaced'] = new_id in pool and prior_id not in pool
        require(len(rpc('getrawmempool')) == len(CASES), 'expected one surviving replacement per case')
        return {'core': info['subversion'], 'rows': rows, 'negatives': neg,
                'sigma_calls': stats['sigma_calls'], 'funding_bodies': len(store),
                'funding_lookups': store.lookups}
    finally:
        stop_node(node)


def check(rows, pins, strict_short):
    probs = []
    seen = set()
    for r in rows:
        k = (r['inputs'], r['prior_rate_sat_per_vb'])
        seen.add(k)
        if k not in pins:
            probs.append('unpinned %r' % (k,))
            continue
        got = (r['prior_vsize'], r['replacement_vsize'], r['display_sat'])
        if got != pins[k]:
            probs.append('%r measured %r, pinned %r' % (k, got, pins[k]))
        if r['prior_fee_authenticated_sat'] != r['prior_fee_core_sat']:
            probs.append('%r authenticated prior fee differs from Core' % (k,))
        wc = r['weights_core']
        if r['weights_signer'] != wc[:2] or wc[1] != wc[2]:
            probs.append('%r signer weights %r vs Core %r' % (k, r['weights_signer'], wc))
        if r['s_p'] or r['s_r']:
            probs.append('%r nonzero sigop cost' % (k,))
        if r['counts'] != [k[0], k[0]]:
            probs.append('%r check_pair counts %r' % (k, r['counts']))
        if r['display_on_final_bytes_sat'] != r['display_sat']:
            probs.append('%r display changed on final bytes' % (k,))
        if not r['core_admits_display']:
            probs.append('%r Core refused the display' % (k,))
        if r['one_below_admitted'] or 'fee' not in r['one_below_reason'].lower():
            probs.append('%r display - 1 not refused for fee' % (k,))
        short = r['display_sat'] - r['strict_ratio_sat']
        if short != strict_short.get(k, 0):
            probs.append('%r strict-ratio short %d, pinned %d' % (k, short, strict_short.get(k, 0)))
        if short and r['strict_ratio_admitted'] is not False:
            probs.append('%r strict ratio not refused' % (k,))
        if not r.get('replaced'):
            probs.append('%r replacement did not displace the prior' % (k,))
    if seen != set(pins):
        probs.append('missing cases %r' % sorted(set(pins) - seen))
    return probs


def main():
    t0 = time.time()
    hashes = {}
    for rel, want in PINNED.items():
        got = sha(rel)
        if got != want:
            fail('%s sha256 %s differs from the handoff R5/R6 pin' % (rel, got[:12]))
        hashes[rel] = got
    hashes['self'] = sha(SELF)
    sigma = load(SIGMA, 'sitoshi_sigma_v05_r7')
    elig = load(ELIG, 'sitoshi_pair_elig_r7')
    with tempfile.TemporaryDirectory(prefix='sitoshi-h7-') as d:
        try:
            rep = replay(d, elig, sigma)
        except RuntimeError as exc:
            fail(str(exc))
    rows = rep['rows']
    probs = check(rows, PINS, STRICT_SHORT)
    bad_neg = sorted(k for k in NEG_WANT if not rep['negatives'].get(k, {}).get('ok'))
    if bad_neg:
        probs.append('negative controls not withheld cleanly: %s %s' % (bad_neg, json.dumps(rep['negatives'])))
    if rep['sigma_calls'] != 2 * len(CASES):
        probs.append('sigma called %d times, expected %d' % (rep['sigma_calls'], 2 * len(CASES)))
    pin_mut = pin_rej = 0
    for k in PINS:
        for i in range(3):
            p = dict(PINS)
            t = list(p[k])
            t[i] += 1
            p[k] = tuple(t)
            pin_mut += 1
            pin_rej += bool(check(rows, p, STRICT_SHORT))
    for k in STRICT_SHORT:
        s = dict(STRICT_SHORT)
        s[k] += 1
        pin_mut += 1
        pin_rej += bool(check(rows, PINS, s))
    if pin_rej != pin_mut:
        probs.append('self-test: %d/%d pin mutants rejected' % (pin_rej, pin_mut))
    big = [r for r in rows if (r['inputs'], r['prior_rate_sat_per_vb']) == (64, 1000)]
    out = {
        'schema': 'sitoshi/v05-architect-handoff/7',
        'core': rep['core'],
        'release_signer_replay': 'PASS' if not probs else 'FAIL',
        'decision': 'v0.5 fee display = SIT-BIP-0102 R5.7-g4o-sigma at [20,20], run by the release signer in the order hash types -> check_pair on stripped bytes -> fee from authenticated funding amounts -> sigma. R5.4 (v0.4), R8 and R9.1 unchanged.',
        'rows': rows,
        'negatives': rep['negatives'],
        'sigma_calls': rep['sigma_calls'],
        'funding_bodies': rep['funding_bodies'],
        'funding_lookups': rep['funding_lookups'],
        'self_test': {'pin_mutants': pin_mut, 'pin_rejected': pin_rej},
        'problems': probs,
        'source_sha256': hashes,
        'scope': 'Fee display only. Core 28 regtest wallet sweeps, P2TR key-path inputs, one P2TR output, DEFAULT prior and ALL replacement, one direct conflict. The signer sees only raw transactions and raw funding transactions. No consensus change.',
        'verify_cmd': 'python3 ' + SELF,
        'wall_seconds': round(time.time() - t0, 1),
    }
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if probs:
        fail('; '.join(probs[:8]))
    b = big[0]
    print('PASS v0.5 Architect handoff R7: release signer replay on %s: sigma display = Core minimum in %d/%d wallet sweeps '
          '(64 inputs at 1000 sat/vB: %d vB, displayed %d sat admitted, 1 sat less refused, strict ratio %d refused); '
          'prior fee from authenticated funding amounts %d/%d; negatives withheld %d/%d with 0 sigma calls '
          '(ANYONECANPAY and NONE with 0 funding lookups); %d funding bodies authenticated; pin mutants %d/%d; %.1fs' % (
              rep['core'], len(rows), len(CASES), b['replacement_vsize'], b['display_sat'], b['strict_ratio_sat'],
              sum(r['prior_fee_authenticated_sat'] == r['prior_fee_core_sat'] for r in rows), len(rows),
              sum(1 for v in rep['negatives'].values() if v.get('ok')), len(NEG_WANT), rep['funding_bodies'],
              pin_rej, pin_mut, time.time() - t0))


if __name__ == '__main__':
    main()
