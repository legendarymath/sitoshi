#!/usr/bin/env python3
# Red-Team regtest replay of bounty T-REDTEAM-CR-R1O-ANCHOR-PIN-01 (commit-reveal CR-R3).
#
# Question: under Bitcoin Core's real TRUC/RBF policy, can a keyless thief pin a
# committed P2A fee reserve R so the owner's 65 vB burn-all child is rejected, and
# does the pinned package still confirm at or above the modeled floor
# (R-65)/(parent_vB+1000) used by Turns 264/270/271?
#
# Each scenario uses a fresh v3 opening (0 fee) with a P2A output carrying R.
#   A owner-first: owner child relays; thief burn-all and thief skim cannot replace.
#   B race pin:    thief burn-all child, padded with exactly self-refunding inputs to
#                  <=1000 vB, relays first; owner child is rejected (insufficient fee);
#                  the pinned package confirms and pays the miner exactly R.
#   C skim race:   thief child that keeps the reserve relays first; owner replaces it.
# Every check is an assertion; any mismatch exits non-zero.
import base64, hashlib, json, os, shutil, socket, subprocess, sys, tempfile, time
import urllib.error, urllib.request
from decimal import Decimal

R = 100000
P2A_SPK = '51024e73'
SKIM_FEE = 3000
THIEF_UTXOS = 60
CHARSET = 'qpzry9x8gf2tvdw0s3jn54khce6mua7l'


def _polymod(values):
    gen = [0x3b6a57b2, 0x26508e6d, 0x1ea119fa, 0x3d4233dd, 0x2a1462b3]
    chk = 1
    for v in values:
        top = chk >> 25
        chk = ((chk & 0x1ffffff) << 5) ^ v
        for i in range(5):
            if (top >> i) & 1:
                chk ^= gen[i]
    return chk


def bech32m(hrp, witver, prog):
    acc, bits, data = 0, 0, [witver]
    for b in prog:
        acc = (acc << 8) | b
        bits += 8
        while bits >= 5:
            bits -= 5
            data.append((acc >> bits) & 31)
    if bits:
        data.append((acc << (5 - bits)) & 31)
    exp = [ord(c) >> 5 for c in hrp] + [0] + [ord(c) & 31 for c in hrp]
    pm = _polymod(exp + data + [0] * 6) ^ 0x2bc830a3
    chk = [(pm >> (5 * (5 - i))) & 31 for i in range(6)]
    return hrp + '1' + ''.join(CHARSET[d] for d in data + chk)


def sats(x):
    return int(Decimal(str(x)) * 100000000)


def btc(s):
    return '%d.%08d' % (s // 100000000, s % 100000000)


def v3(raw):
    assert raw[:8] == '02000000', raw[:8]
    return '03000000' + raw[8:]


class RPCError(Exception):
    pass


class Node:
    def __init__(self):
        exe = shutil.which('bitcoind')
        assert exe, 'bitcoind not found on PATH'
        self.dir = tempfile.mkdtemp(prefix='sit_rt_pin_')
        self.port = self._free()
        args = [exe, '-regtest', '-datadir=' + self.dir, '-rpcport=%d' % self.port,
                '-port=%d' % self._free(), '-listen=0', '-server=1',
                '-fallbackfee=0.0002', '-acceptnonstdtxn=0', '-printtoconsole=0']
        self.proc = subprocess.Popen(args, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        cookie = os.path.join(self.dir, 'regtest', '.cookie')
        for _ in range(240):
            if os.path.exists(cookie):
                try:
                    self.auth = base64.b64encode(open(cookie, 'rb').read().strip()).decode()
                    self.call('getblockchaininfo')
                    return
                except Exception:
                    pass
            time.sleep(0.25)
        raise RuntimeError('bitcoind did not start')

    @staticmethod
    def _free():
        s = socket.socket()
        s.bind(('127.0.0.1', 0))
        p = s.getsockname()[1]
        s.close()
        return p

    def call(self, method, *params, wallet=None):
        url = 'http://127.0.0.1:%d/' % self.port + ('wallet/' + wallet if wallet else '')
        body = json.dumps({'jsonrpc': '1.0', 'id': 1, 'method': method, 'params': list(params)}).encode()
        req = urllib.request.Request(url, body, {'Authorization': 'Basic ' + self.auth,
                                                 'Content-Type': 'application/json'})
        try:
            raw = urllib.request.urlopen(req, timeout=300).read()
        except urllib.error.HTTPError as e:
            raw = e.read()
        res = json.loads(raw, parse_float=Decimal)
        if res.get('error'):
            raise RPCError(res['error'].get('message', str(res['error'])))
        return res['result']

    def stop(self):
        try:
            self.call('stop')
            self.proc.wait(timeout=60)
        except Exception:
            self.proc.kill()
        shutil.rmtree(self.dir, ignore_errors=True)


class Lab:
    def __init__(self, n):
        self.n = n
        n.call('createwallet', 'owner')
        n.call('createwallet', 'thief')
        self.o = lambda m, *p: n.call(m, *p, wallet='owner')
        self.t = lambda m, *p: n.call(m, *p, wallet='thief')
        self.used = set()
        self.mine_addr = self.o('getnewaddress', '', 'bech32')
        n.call('generatetoaddress', 120, self.mine_addr)
        outs = {}
        for _ in range(THIEF_UTXOS):
            outs[self.t('getnewaddress', '', 'bech32')] = '0.01000000'
        self.o('sendmany', '', outs)
        self.mine()
        self.p2a = bech32m('bcrt', 1, bytes.fromhex('4e73'))
        info = n.call('validateaddress', self.p2a)
        assert info['isvalid'] and info['scriptPubKey'] == P2A_SPK, info

    def dec(self, h):
        return self.n.call('decoderawtransaction', h)

    def mine(self):
        h = self.n.call('generatetoaddress', 1, self.mine_addr)[0]
        txs = self.n.call('getblock', h)['tx']
        fee = int(self.n.call('getblockstats', h)['totalfee'])
        return h, txs, fee

    def parent(self):
        u = next(x for x in self.o('listunspent', 1)
                 if sats(x['amount']) >= 100000000 and (x['txid'], x['vout']) not in self.used)
        self.used.add((u['txid'], u['vout']))
        dest = self.o('getnewaddress', '', 'bech32')
        raw = self.n.call('createrawtransaction', [{'txid': u['txid'], 'vout': u['vout']}],
                          [{dest: btc(sats(u['amount']) - R)}, {self.p2a: btc(R)}])
        res = self.o('signrawtransactionwithwallet', v3(raw))
        assert res['complete'], res
        d = self.dec(res['hex'])
        assert d['version'] == 3, d['version']
        av = next(o['n'] for o in d['vout'] if o['scriptPubKey']['hex'] == P2A_SPK)
        return res['hex'], d['txid'], av, d['vsize']

    def owner_child(self, ptxid, av):
        raw = self.n.call('createrawtransaction', [{'txid': ptxid, 'vout': av}], [{'data': '435232'}])
        h = v3(raw)
        d = self.dec(h)
        assert d['size'] == 65 and d['vsize'] == 65, (d['size'], d['vsize'])
        return h, d['txid']

    def thief_burn(self, ptxid, av):
        pool = [u for u in self.t('listunspent', 1) if (u['txid'], u['vout']) not in self.used]
        change = self.t('getnewaddress', '', 'bech32')
        prev = [{'txid': ptxid, 'vout': av, 'scriptPubKey': P2A_SPK, 'amount': btc(R)}]
        for k in range(16, 0, -1):
            sel = pool[:k]
            assert len(sel) == k, 'thief pool exhausted'
            total = sum(sats(u['amount']) for u in sel)
            ins = [{'txid': ptxid, 'vout': av}] + [{'txid': u['txid'], 'vout': u['vout']} for u in sel]
            raw = self.n.call('createrawtransaction', ins, [{change: btc(total)}])
            res = self.t('signrawtransactionwithwallet', v3(raw), prev)
            errs = [e for e in res.get('errors', []) if not (e['txid'] == ptxid and e['vout'] == av)]
            assert not errs, errs
            d = self.dec(res['hex'])
            if d['vsize'] <= 1000:
                for u in sel:
                    self.used.add((u['txid'], u['vout']))
                out_sum = sum(sats(v['value']) for v in d['vout'])
                assert out_sum == total, (out_sum, total)
                return res['hex'], d['txid'], d['vsize'], k, total
        raise AssertionError('no thief child fits the TRUC 1000 vB child limit')

    def thief_skim(self, ptxid, av):
        dest = self.t('getnewaddress', '', 'bech32')
        raw = self.n.call('createrawtransaction', [{'txid': ptxid, 'vout': av}], [{dest: btc(R - SKIM_FEE)}])
        h = v3(raw)
        d = self.dec(h)
        return h, d['txid'], d['vsize']

    def package(self, hexes):
        res = self.n.call('submitpackage', hexes)
        assert res.get('package_msg') == 'success', res

    def send(self, h):
        try:
            return True, self.n.call('sendrawtransaction', h)
        except RPCError as e:
            return False, str(e)


def main():
    src = hashlib.sha256(open(__file__, 'rb').read()).hexdigest()
    node = Node()
    try:
        net = node.call('getnetworkinfo')
        assert net['version'] >= 280000, net['subversion']
        lab = Lab(node)
        out = {'bounty': 'T-REDTEAM-CR-R1O-ANCHOR-PIN-01', 'core': net['subversion'],
               'reserve_sat': R, 'p2a_address': lab.p2a}

        # A: owner child relays first
        ph, pt, av, pvb = lab.parent()
        oh, ot = lab.owner_child(pt, av)
        lab.package([ph, oh])
        th, tt, tvb, k, tin = lab.thief_burn(pt, av)
        ok_burn, why_burn = lab.send(th)
        sh, st, svb = lab.thief_skim(pt, av)
        ok_skim, why_skim = lab.send(sh)
        assert not ok_burn and 'insufficient fee' in why_burn, why_burn
        assert not ok_skim and 'insufficient fee' in why_skim, why_skim
        bh, txs, fee = lab.mine()
        assert pt in txs and ot in txs and fee == R, (txs, fee)
        out['A_owner_first'] = {'parent_vb': pvb, 'thief_burn_vb': tvb, 'thief_burn_replace': why_burn[:160],
                                'thief_skim_replace': why_skim[:160], 'mined_fee_sat': fee}

        # B: keyless thief pins first with a burn-all padded child
        ph, pt, av, pvb = lab.parent()
        th, tt, tvb, k, tin = lab.thief_burn(pt, av)
        lab.package([ph, th])
        node.call('getmempoolentry', tt)
        oh, ot = lab.owner_child(pt, av)
        ok_own, why_own = lab.send(oh)
        assert not ok_own and 'insufficient fee' in why_own, why_own
        pinned = R / (pvb + tvb)
        floor = (R - 65) / (pvb + 1000)
        owner_rate = R / (pvb + 65)
        assert pinned >= floor, (pinned, floor)
        bh, txs, fee = lab.mine()
        assert pt in txs and tt in txs and ot not in txs and fee == R, (txs, fee)
        out['B_race_pin'] = {'parent_vb': pvb, 'thief_vb': tvb, 'thief_padding_inputs': k,
                             'thief_padding_value_sat': tin, 'thief_own_funds_sat': 0,
                             'owner_replace': why_own[:160], 'pinned_pkg_sat_vb': round(pinned, 3),
                             'modeled_floor_sat_vb': round(floor, 3), 'owner_pkg_sat_vb': round(owner_rate, 3),
                             'feerate_loss_x': round(owner_rate / pinned, 3), 'mined_fee_sat': fee}

        # C: skimming thief relays first; owner must replace it
        ph, pt, av, pvb = lab.parent()
        sh, st, svb = lab.thief_skim(pt, av)
        lab.package([ph, sh])
        oh, ot = lab.owner_child(pt, av)
        ok_own, res = lab.send(oh)
        assert ok_own, res
        mp = node.call('getrawmempool')
        assert st not in mp and ot in mp and pt in mp, mp
        bh, txs, fee = lab.mine()
        assert pt in txs and ot in txs and st not in txs and fee == R, (txs, fee)
        out['C_skim_race'] = {'parent_vb': pvb, 'skim_vb': svb, 'skim_fee_sat': SKIM_FEE,
                              'owner_replaced_skim': True, 'mined_fee_sat': fee}

        out['finding'] = ('Core TRUC/RBF matches the CR-R3 model: a keyless burn-all pin blocks the owner child '
                          'at 0 thief funds but still confirms paying R; skims are replaced; reserve sizing must '
                          'use the pinned floor (R-65)/(parent_vB+1000).')
        out['source_sha256'] = src
        print(json.dumps(out, indent=1, default=str))
        b = out['B_race_pin']
        print('PASS anchor pin regtest: A owner-first holds; B pin blocks owner (%s) at 0 thief funds, pinned %.3f >= floor %.3f sat/vB, loss x%.3f, mined R=%d; C skim replaced'
              % (b['owner_replace'][:40], b['pinned_pkg_sat_vb'], b['modeled_floor_sat_vb'], b['feerate_loss_x'], R))
        return 0
    finally:
        node.stop()


if __name__ == '__main__':
    sys.exit(main())
