#!/usr/bin/env python3
'''Red-Team audit: can a CR-R3 owner broadcast the keyless reserve child?

Turn 277 showed on Core 28 regtest that the owner wins the anchor race only if
its 65 vB burn-all child relays first. Turn 276 showed Core's submitpackage fee
guard refusing a 14,335,151-sat child. This file measures the guard on isolated
regtest: which caps refuse the canonical child, whether the largest standard
keyless child (one P2A input, one 83-byte OP_RETURN) can stay under the guard,
the exact guard boundary, and whether maxfeerate=0 admits, relays and mines it.
Every expectation is an assertion; the file exits non-zero if Core differs.
'''
import base64, hashlib, json, os, shutil, socket, struct, subprocess, tempfile, time
import urllib.error, urllib.request

COIN = 100_000_000
R_CANON = 14_335_151              # Turn 271/275: R_min(100 BTC, phi=0.99)
DEFAULT_CAP = 10_000_000          # submitpackage default maxfeerate, sat/kvB
MAX_CAP = 99_999_999              # largest cap Core accepts (< 1 BTC/kvB)
TRUC_CHILD_VB = 1_000
MAX_KEYLESS_CHILD_VB = 143        # 60 + 83-byte OP_RETURN script
P2A_SPK = bytes.fromhex('51024e73')
HEX = set('0123456789abcdef')


def rmin(v_sat):
    return -(-(2060 * v_sat * 100) // (144 * 997_940)) + 65


def guard_pass(r, vb, cap):
    return (r * 1000) // vb <= cap


def min_child_vb(r, cap):
    v = 65
    while not guard_pass(r, v, cap):
        v += 1
    return v


def vmax_sat(cap, vb):
    lo, hi = 0, 21_000_000 * COIN
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if guard_pass(rmin(mid), vb, cap):
            lo = mid
        else:
            hi = mid - 1
    return lo


def cs(n):
    assert n < 253
    return bytes([n])


def ser_tx(version, vin, vout):
    b = struct.pack('<I', version) + cs(len(vin))
    for txid, n in vin:
        b += bytes.fromhex(txid)[::-1] + struct.pack('<I', n) + bytes(1) + struct.pack('<I', 0xFFFFFFFD)
    b += cs(len(vout))
    for value, spk in vout:
        b += struct.pack('<q', value) + cs(len(spk)) + spk
    return b + struct.pack('<I', 0)


def marker_script(total_len):
    if total_len == 5:
        return bytes.fromhex('6a03') + b'CR2'
    n = total_len - 3
    assert 76 <= n <= 255
    return bytes.fromhex('6a4c') + bytes([n]) + b'CR2' + bytes(n - 3)


class RPCError(Exception):
    def __init__(self, err):
        super().__init__(json.dumps(err))
        self.err = err


def free_port():
    s = socket.socket()
    s.bind(('127.0.0.1', 0))
    p = s.getsockname()[1]
    s.close()
    return p


def find_bitcoind():
    for p in (shutil.which('bitcoind'), '/usr/local/bin/bitcoind', '/usr/bin/bitcoind', '/opt/bitcoin/bin/bitcoind'):
        if p and os.path.exists(p):
            return p
    raise SystemExit('bitcoind not found')


class Node:
    def __init__(self, exe, root, name):
        self.dir = os.path.join(root, name)
        os.makedirs(self.dir)
        self.rpcport, self.port = free_port(), free_port()
        self.proc = subprocess.Popen([exe, '-regtest', '-datadir=' + self.dir,
            '-rpcport=%d' % self.rpcport, '-port=%d' % self.port, '-bind=127.0.0.1',
            '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-rpcuser=u', '-rpcpassword=p',
            '-server=1', '-listen=1', '-listenonion=0', '-dnsseed=0', '-fixedseeds=0',
            '-discover=0', '-fallbackfee=0.0001', '-whitelist=noban,relay@127.0.0.1',
            '-printtoconsole=0'], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        deadline = time.time() + 90
        while True:
            try:
                self.rpc('getblockchaininfo')
                return
            except (OSError, RPCError):
                if self.proc.poll() is not None:
                    raise RuntimeError(name + ' bitcoind exited: ' + self.log_tail())
                if time.time() > deadline:
                    raise
                time.sleep(0.25)

    def log_tail(self):
        try:
            with open(os.path.join(self.dir, 'regtest', 'debug.log'), errors='replace') as f:
                return f.read()[-2000:]
        except OSError:
            return '(no debug.log)'

    def rpc(self, method, *params, wallet=None):
        url = 'http://127.0.0.1:%d/' % self.rpcport + ('wallet/' + wallet if wallet else '')
        body = json.dumps({'jsonrpc': '1.0', 'id': 'rt', 'method': method, 'params': list(params)}).encode()
        req = urllib.request.Request(url, data=body, headers={
            'Authorization': 'Basic ' + base64.b64encode(b'u:p').decode(),
            'Content-Type': 'application/json'})
        try:
            with urllib.request.urlopen(req, timeout=120) as r:
                resp = json.loads(r.read())
        except urllib.error.HTTPError as e:
            raw = e.read()
            try:
                resp = json.loads(raw)
            except ValueError:
                raise OSError('http %d' % e.code)
        if resp.get('error'):
            raise RPCError(resp['error'])
        return resp['result']

    def stop(self):
        try:
            self.rpc('stop')
            self.proc.wait(timeout=60)
        except Exception:
            self.proc.kill()


def strings(x):
    if isinstance(x, dict):
        return [s for v in x.values() for s in strings(v)]
    if isinstance(x, list):
        return [s for v in x for s in strings(v)]
    return [x] if isinstance(x, str) else []


def wait_for(pred, timeout):
    t0 = time.time()
    while time.time() - t0 < timeout:
        try:
            if pred():
                return round(time.time() - t0, 2)
        except (OSError, RPCError):
            pass
        time.sleep(0.5)
    return None


def main():
    exe = find_bitcoind()
    analysis = {
        'rmin_100btc_sat': rmin(100 * COIN),
        'canonical_child_vb': 65,
        'canonical_child_sat_kvb': R_CANON * 1000 // 65,
        'min_child_vb_max_cap': min_child_vb(R_CANON, MAX_CAP),
        'min_child_vb_default_cap': min_child_vb(R_CANON, DEFAULT_CAP),
        'max_keyless_child_vb': MAX_KEYLESS_CHILD_VB,
        'vmax_btc_default_cap_143vb': vmax_sat(DEFAULT_CAP, 143) / COIN,
        'vmax_btc_max_cap_143vb': vmax_sat(MAX_CAP, 143) / COIN,
        'vmax_btc_max_cap_1000vb': vmax_sat(MAX_CAP, 1000) / COIN,
    }
    assert analysis['rmin_100btc_sat'] == R_CANON, analysis
    assert analysis['min_child_vb_max_cap'] == MAX_KEYLESS_CHILD_VB + 1, analysis
    assert analysis['min_child_vb_default_cap'] > TRUC_CHILD_VB, analysis
    assert analysis['vmax_btc_max_cap_143vb'] < 100, analysis
    assert guard_pass(14_299_999, 143, MAX_CAP) and not guard_pass(14_300_000, 143, MAX_CAP)

    root = tempfile.mkdtemp(prefix='cr3_guard_')
    a = b = None
    try:
        a = Node(exe, root, 'a')
        b = Node(exe, root, 'b')
        a.rpc('createwallet', 'rt')
        mine_addr = a.rpc('getnewaddress', '', 'bech32', wallet='rt')
        a.rpc('generatetoaddress', 120, mine_addr)
        a.rpc('addnode', '127.0.0.1:%d' % b.port, 'onetry')
        coins = iter(sorted(a.rpc('listunspent', 100, wallet='rt'), key=lambda u: (u['txid'], u['vout'])))

        def build(reserve, script_len):
            u = next(coins)
            value = round(u['amount'] * COIN)
            addr = a.rpc('getnewaddress', '', 'bech32', wallet='rt')
            change_spk = bytes.fromhex(a.rpc('getaddressinfo', addr, wallet='rt')['scriptPubKey'])
            unsigned = ser_tx(3, [(u['txid'], u['vout'])], [(reserve, P2A_SPK), (value - reserve, change_spk)])
            signed = a.rpc('signrawtransactionwithwallet', unsigned.hex(), wallet='rt')
            assert signed['complete'], signed
            pdec = a.rpc('decoderawtransaction', signed['hex'])
            assert pdec['version'] == 3, pdec['version']
            child = ser_tx(3, [(pdec['txid'], 0)], [(0, marker_script(script_len))])
            cdec = a.rpc('decoderawtransaction', child.hex())
            return {'parent_hex': signed['hex'], 'parent_txid': pdec['txid'], 'parent_vb': pdec['vsize'],
                    'child_hex': child.hex(), 'child_txid': cdec['txid'], 'child_vb': cdec['vsize']}

        rows, pkgs = [], {}

        def case(name, reserve, script_len, cap, expect):
            pkg = build(reserve, script_len)
            params = [[pkg['parent_hex'], pkg['child_hex']]]
            if cap is not None:
                params.append(cap)
            res, err = None, None
            try:
                res = a.rpc('submitpackage', *params)
            except RPCError as e:
                err = e.err
            pool = set(a.rpc('getrawmempool'))
            parent_in, child_in = pkg['parent_txid'] in pool, pkg['child_txid'] in pool
            msgs = sorted({m for m in strings(res) + strings(err) if not (len(m) == 64 and set(m) <= HEX)})
            maxfee = any('max feerate' in m or 'max-fee' in m for m in msgs)
            row = {'name': name, 'reserve_sat': reserve, 'parent_vb': pkg['parent_vb'], 'child_vb': pkg['child_vb'],
                   'cap_btc_per_kvb': cap if cap is not None else 'default',
                   'child_sat_kvb': reserve * 1000 // pkg['child_vb'],
                   'accepted': parent_in and child_in, 'max_feerate_msg': maxfee, 'messages': msgs[:6]}
            rows.append(row)
            pkgs[name] = pkg
            if expect == 'accept':
                assert res and res.get('package_msg') == 'success' and parent_in and child_in, row
            else:
                assert not parent_in and not child_in, row
                if expect == 'max_feerate':
                    assert maxfee, row
                elif expect == 'cap_arg_rejected':
                    assert err is not None and err.get('code') == -8, row
                elif expect == 'nonstandard':
                    assert not maxfee, row
            return row

        case('A_65vB_default_cap', R_CANON, 5, None, 'max_feerate')
        case('B_65vB_cap_0.99999999', R_CANON, 5, 0.99999999, 'max_feerate')
        case('C_143vB_max_op_return_cap_0.99999999', R_CANON, 83, 0.99999999, 'max_feerate')
        case('D_65vB_cap_1.0', R_CANON, 5, 1.0, 'cap_arg_rejected')
        case('E_144vB_op_return_84B_guard_off', R_CANON, 84, 0, 'nonstandard')
        case('F_143vB_boundary_14299999', 14_299_999, 83, 0.99999999, 'accept')
        case('G_143vB_boundary_14300000', 14_300_000, 83, 0.99999999, 'max_feerate')
        assert [r['child_vb'] for r in rows] == [65, 65, 143, 65, 144, 143, 143], rows

        synced_s = wait_for(lambda: b.rpc('getblockcount') == a.rpc('getblockcount')
                            and not b.rpc('getblockchaininfo')['initialblockdownload'], 90)
        case('H_65vB_canonical_guard_off', R_CANON, 5, 0, 'accept')
        h = pkgs['H_65vB_canonical_guard_off']
        f = pkgs['F_143vB_boundary_14299999']
        relay_s = wait_for(lambda: h['child_txid'] in set(b.rpc('getrawmempool')), 60) if synced_s is not None else None
        f_on_peer = f['child_txid'] in set(b.rpc('getrawmempool'))

        blk = a.rpc('generatetoaddress', 1, mine_addr)[0]
        block = a.rpc('getblock', blk, 2)
        fees = {t['txid']: round(t['fee'] * COIN) for t in block['tx'][1:]}
        expect_fees = {h['parent_txid']: 0, h['child_txid']: R_CANON, f['parent_txid']: 0, f['child_txid']: 14_299_999}
        assert fees == expect_fees, (fees, expect_fees)
        coinbase_sat = sum(round(o['value'] * COIN) for o in block['tx'][0]['vout'])
        assert coinbase_sat == 50 * COIN + R_CANON + 14_299_999, coinbase_sat
        assert a.rpc('getrawmempool') == []

        with open(__file__, 'rb') as fh:
            src = hashlib.sha256(fh.read()).hexdigest()
        out = {
            'analysis': analysis,
            'cases': rows,
            'peer_relay_informational': {'synced_s': synced_s, 'canonical_child_relayed_s': relay_s,
                                         'boundary_child_on_peer': f_on_peer},
            'mined': {'block': blk, 'coinbase_sat': coinbase_sat, 'canonical_child_fee_sat': fees[h['child_txid']]},
            'core': a.rpc('getnetworkinfo')['subversion'],
            'finding': ('Core submitpackage refuses the canonical 100 BTC reserve child at every accepted cap; '
                        'the largest standard keyless child (143 vB) misses the 0.99999999 BTC/kvB cap by 1 vB. '
                        'CR-R3 wallets must broadcast with maxfeerate=0 after checking child fee == committed reserve '
                        'and outputs == one zero-value OP_RETURN, or they forfeit owner-first relay.'),
            'source_sha256': src,
        }
        print(json.dumps(out, indent=1))
        print('PASS reserve broadcast guard: default/max caps refuse 65 vB and 143 vB children at R=14335151; '
              '144 vB nonstandard; boundary 14299999 ok / 14300000 refused; maxfeerate=0 mined fee=R')
    finally:
        for n in (a, b):
            if n:
                n.stop()
        shutil.rmtree(root, ignore_errors=True)


if __name__ == '__main__':
    main()
