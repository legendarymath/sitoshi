'''Red-Team: can a third party re-witness a signed Taproot payment without any key?

Turn 764 recommended that a detached PQ approval meant to identify the exact
signed witness should authenticate the wtxid. BIP341/342 script-path signatures
commit to the tapleaf hash, not to the leaf's position in the tree. When one
leaf script appears twice in a wallet's tree, anyone who sees the signed spend
can swap the 65-byte control block for the 97-byte one of the other copy. The
txid and the signature stay the same; the wtxid and vsize change.

This file builds tr(H,{pk(A),{pk(B),pk(A)}}) with the BIP341 NUMS internal key
in a Core regtest wallet that holds only A's private key. Core signs with the
shortest control block. The script recomputes every leaf, branch and tweak in
pure Python, checks the funded scriptPubKey byte for byte, swaps the control
block without using any key, and then runs two phases:
  third_party: the swapped witness reaches the mempool first and is mined;
  signer:      the signer's witness reaches the mempool first and is mined.
Detached ML-DSA-44 approvals over three subjects are checked against each view:
txid, wtxid, and a committed-witness digest (txid, every witness item except
the control block, funded scriptPubKey). A SIGHASH_ALL re-signature by the
wallet is the control for a signer-made witness change.
Scope: one regtest node, single-key leaves, no annex. Script-specific
malleability in other leaf scripts is outside this test.
'''
import base64
import hashlib
import json
import secrets
import socket
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path
from urllib.error import HTTPError
from urllib.request import Request, urlopen

import oqs

P = 2**256 - 2**32 - 977
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
G = (0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
     0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8)
NUMS_HEX = '50929b74c1a04954b78b4b6035e97a5e078a5a0f28ec96d547bfee9ace803ac0'
LEAF_VERSION = 0xc0
FEE = Decimal('0.00002000')
LABEL = b'Sitoshi/redteam-approval-subject/v1' + bytes([0])
B58 = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
VERIFY_CMD = 'python3 implementation/redteam/hybrid_approval_duplicate_leaf_rewitness_audit.py'


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def point_add(a, b):
    if a is None:
        return b
    if b is None:
        return a
    if a[0] == b[0] and (a[1] + b[1]) % P == 0:
        return None
    if a == b:
        lam = 3 * a[0] * a[0] * pow(2 * a[1], P - 2, P) % P
    else:
        lam = (b[1] - a[1]) * pow(b[0] - a[0], P - 2, P) % P
    x = (lam * lam - a[0] - b[0]) % P
    return (x, (lam * (a[0] - x) - a[1]) % P)


def point_mul(pt, k):
    acc = None
    while k:
        if k & 1:
            acc = point_add(acc, pt)
        pt = point_add(pt, pt)
        k >>= 1
    return acc


def lift_x(x):
    c = (pow(x, 3, P) + 7) % P
    y = pow(c, (P + 1) // 4, P)
    require(y * y % P == c, 'x not on curve')
    return (x, y if y % 2 == 0 else P - y)


def tagged(tag, msg):
    t = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(t + t + msg).digest()


def sha256d(b):
    return hashlib.sha256(hashlib.sha256(b).digest()).digest()


def wif(secret):
    payload = bytes([0xef]) + secret.to_bytes(32, 'big') + bytes([1])
    data = payload + sha256d(payload)[:4]
    n = int.from_bytes(data, 'big')
    out = ''
    while n:
        n, r = divmod(n, 58)
        out = B58[r] + out
    pad = len(data) - len(data.lstrip(bytes([0])))
    return '1' * pad + out


def leaf_script(xonly):
    return bytes([0x20]) + xonly + bytes([0xac])


def leaf_hash(script):
    return tagged('TapLeaf', bytes([LEAF_VERSION, len(script)]) + script)


def branch(a, b):
    return tagged('TapBranch', min(a, b) + max(a, b))


def fresh_key():
    while True:
        k = secrets.randbelow(N)
        if k:
            return k, point_mul(G, k)[0].to_bytes(32, 'big')


@contextmanager
def regtest():
    with tempfile.TemporaryDirectory(prefix='rt-rewitness-') as temp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(temp, 'regtest', '.cookie')
        node = subprocess.Popen(['bitcoind', '-regtest', '-server=1', '-listen=0', '-connect=0',
                                 '-dnsseed=0', '-discover=0', '-printtoconsole=0',
                                 '-fallbackfee=0.0002', f'-datadir={temp}', f'-rpcport={port}'])

        def rpc(method, *params, wallet=None):
            route = f'/wallet/{wallet}' if wallet else '/'
            auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            request = Request(f'http://127.0.0.1:{port}{route}',
                              data=json.dumps({'id': 1, 'method': method, 'params': params}).encode(),
                              headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(request, timeout=60) as reply:
                    result = json.load(reply, parse_float=Decimal)
            except HTTPError as exc:
                raise RuntimeError(f'{method}: {exc.read().decode()}') from exc
            if result.get('error'):
                raise RuntimeError(f'{method}: {result["error"]}')
            return result['result']

        try:
            deadline = time.monotonic() + 60
            while True:
                if node.poll() is not None:
                    raise RuntimeError(f'private bitcoind exited with {node.returncode}')
                try:
                    rpc('getblockchaininfo')
                    break
                except (OSError, RuntimeError):
                    if time.monotonic() >= deadline:
                        raise
                    time.sleep(0.1)
            yield rpc
        finally:
            if node.poll() is None:
                node.terminate()
            try:
                node.wait(timeout=15)
            except subprocess.TimeoutExpired:
                node.kill()
                node.wait()


def subjects(dec, spk):
    txid = bytes.fromhex(dec['txid'])
    wtxid = bytes.fromhex(dec['hash'])
    h = hashlib.sha256(LABEL + b'committed' + bytes([0]) + txid)
    for vin in dec['vin']:
        items = [bytes.fromhex(x) for x in vin['txinwitness']]
        for item in items[:-1]:
            h.update(len(item).to_bytes(4, 'little') + item)
    h.update(spk)
    return {'txid': hashlib.sha256(LABEL + b'txid' + bytes([0]) + txid).digest(),
            'wtxid': hashlib.sha256(LABEL + b'wtxid' + bytes([0]) + wtxid).digest(),
            'committed': h.digest()}


def run_phase(rpc, name, coin, miner_addr, leaf_a, cb_short, cb_long):
    inputs = [{'txid': coin['txid'], 'vout': coin['vout'], 'sequence': 4294967293}]
    outputs = [{miner_addr: format(coin['amount'] - FEE, '.8f')}]
    unsigned = rpc('createrawtransaction', inputs, outputs)
    signed = rpc('signrawtransactionwithwallet', unsigned, [], 'DEFAULT', wallet='dup')
    require(signed['complete'], name + ': wallet did not sign')
    orig_hex = signed['hex']
    orig = rpc('decoderawtransaction', orig_hex)
    wit = [bytes.fromhex(x) for x in orig['vin'][0]['txinwitness']]
    require(len(wit) == 3, name + ': expected sig, script, control block')
    sig, script, cb = wit
    require(len(sig) == 64, name + ': expected SIGHASH_DEFAULT signature')
    require(script == leaf_a, name + ': wallet signed an unexpected leaf')
    require(cb == cb_short, name + ': Core did not choose the shortest control block')
    raw = bytes.fromhex(orig_hex)
    require(raw[-70:-4] == bytes([65]) + cb, name + ': control block not at witness end')
    alt_hex = (raw[:-70] + bytes([97]) + cb_long + raw[-4:]).hex()
    alt = rpc('decoderawtransaction', alt_hex)
    require(alt['txid'] == orig['txid'] and alt['hash'] != orig['hash'], name + ': swap must keep txid and change wtxid')
    require(alt['vin'][0]['txinwitness'][0] == orig['vin'][0]['txinwitness'][0], name + ': signature must be untouched')
    resigned = rpc('signrawtransactionwithwallet', unsigned, [], 'ALL', wallet='dup')
    require(resigned['complete'], name + ': ALL re-sign incomplete')
    all_hex = resigned['hex']
    alls = rpc('decoderawtransaction', all_hex)
    require(len(bytes.fromhex(alls['vin'][0]['txinwitness'][0])) == 65, name + ': expected 65-byte ALL signature')
    require(alls['txid'] == orig['txid'] and alls['hash'] not in (orig['hash'], alt['hash']), name + ': ALL control identity')
    admit = {}
    for label, hx in (('signer', orig_hex), ('third_party', alt_hex), ('signer_resigned_all', all_hex)):
        res, = rpc('testmempoolaccept', [hx])
        require(res.get('allowed') is True, f'{name}/{label}: {res}')
        admit[label] = int(res['vsize'])
    require(admit['third_party'] - admit['signer'] == 8, f'{name}: expected +8 vB, got {admit}')
    hexes = {'signer': orig_hex, 'third_party': alt_hex}
    decs = {'signer': orig, 'third_party': alt}
    first = name
    second = 'signer' if first == 'third_party' else 'third_party'
    rpc('sendrawtransaction', hexes[first])
    entry = rpc('getmempoolentry', orig['txid'])
    require(entry['wtxid'] == decs[first]['hash'], name + ': mempool holds the wrong witness')
    late, = rpc('testmempoolaccept', [hexes[second]])
    require(late.get('allowed') is False, f'{name}: late witness admitted {late}')
    try:
        late_send = {'returned_same_txid': rpc('sendrawtransaction', hexes[second]) == orig['txid']}
    except RuntimeError as exc:
        late_send = {'error': str(exc)[:160]}
    entry = rpc('getmempoolentry', orig['txid'])
    require(entry['wtxid'] == decs[first]['hash'], name + ': late broadcast changed the mempool witness')
    block = rpc('generatetoaddress', 1, miner_addr)[0]
    mined = rpc('getrawtransaction', orig['txid'], True, block)
    require(mined['hash'] == decs[first]['hash'], name + ': mined witness differs from first seen')
    record = {'first_broadcast': first, 'txid': orig['txid'],
              'wtxid': {'signer': orig['hash'], 'third_party': alt['hash'], 'signer_resigned_all': alls['hash']},
              'vsize': admit, 'control_block_bytes': {'signer': len(cb_short), 'third_party': len(cb_long)},
              'late_testmempoolaccept_reject': late.get('reject-reason'), 'late_sendrawtransaction': late_send,
              'mined_wtxid_is': first}
    return record, orig, alt, alls, mined


def approvals(spk, orig, alt, alls, mined, mined_label):
    views = {'signer_witness': orig, 'third_party_witness': alt, 'signer_resigned_all': alls, 'mined': mined}
    expected = {
        'txid': {'signer_witness': True, 'third_party_witness': True, 'signer_resigned_all': True, 'mined': True},
        'wtxid': {'signer_witness': True, 'third_party_witness': False, 'signer_resigned_all': False,
                  'mined': mined_label == 'signer'},
        'committed': {'signer_witness': True, 'third_party_witness': True, 'signer_resigned_all': False, 'mined': True},
    }
    table = {}
    sig_bytes = 0
    with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
        pk = signer.generate_keypair()
        own = subjects(orig, spk)
        for mode in ('txid', 'wtxid', 'committed'):
            approval = signer.sign(own[mode])
            sig_bytes = len(approval)
            table[mode] = {v: bool(verifier.verify(subjects(d, spk)[mode], approval, pk)) for v, d in views.items()}
    require(table == expected, f'approval matrix {mined_label}: {table}')
    return table, sig_bytes


def main():
    t0 = time.monotonic()
    a, xa = fresh_key()
    _, xb = fresh_key()
    require(xa != xb, 'keys collided')
    leaf_a, leaf_b = leaf_script(xa), leaf_script(xb)
    ha, hb = leaf_hash(leaf_a), leaf_hash(leaf_b)
    root = branch(ha, branch(hb, ha))
    require(root == branch(branch(ha, hb), ha), 'both copies of leaf A must reach one root')
    internal = bytes.fromhex(NUMS_HEX)
    tweak = int.from_bytes(tagged('TapTweak', internal + root), 'big')
    require(tweak < N, 'tweak overflow')
    q = point_add(lift_x(int.from_bytes(internal, 'big')), point_mul(G, tweak))
    spk = bytes([0x51, 0x20]) + q[0].to_bytes(32, 'big')
    head = bytes([LEAF_VERSION | (q[1] & 1)]) + internal
    cb_short = head + branch(hb, ha)
    cb_long = head + hb + ha
    desc = 'tr(' + NUMS_HEX + ',{pk(' + wif(a) + '),{pk(' + xb.hex() + '),pk(' + wif(a) + ')}})'
    with regtest() as rpc:
        core = rpc('getnetworkinfo')['subversion']
        rpc('createwallet', 'miner')
        miner_addr = rpc('getnewaddress', '', 'bech32m', wallet='miner')
        rpc('generatetoaddress', 101, miner_addr)
        info = rpc('getdescriptorinfo', desc)
        rpc('createwallet', 'dup', False, True)
        res = rpc('importdescriptors', [{'desc': desc + '#' + info['checksum'], 'timestamp': 'now', 'label': 'dup'}], wallet='dup')
        require(all(r.get('success') for r in res), f'import failed: {res}')
        dup_addr = rpc('deriveaddresses', info['descriptor'])[0]
        for _ in range(2):
            rpc('sendtoaddress', dup_addr, 1.0, wallet='miner')
        rpc('generatetoaddress', 1, miner_addr)
        coins = rpc('listunspent', 1, 9999999, [dup_addr], wallet='dup')
        require(len(coins) == 2, f'expected 2 funded coins, got {len(coins)}')
        for c in coins:
            require(bytes.fromhex(c['scriptPubKey']) == spk, 'Core output key differs from Python recomputation')
        phases = []
        sig_bytes = 0
        for coin, name in zip(coins, ('third_party', 'signer')):
            record, orig, alt, alls, mined = run_phase(rpc, name, coin, miner_addr, leaf_a, cb_short, cb_long)
            record['approvals'], sig_bytes = approvals(spk, orig, alt, alls, mined, name)
            phases.append(record)
    out = {'role': 'Red-Team', 'schema': 'sitoshi/redteam-duplicate-leaf-rewitness/1', 'result': 'PASS', 'core': core,
           'descriptor_shape': 'tr(NUMS,{pk(A),{pk(B),pk(A)}}); wallet holds only A',
           'output_key_matches_python': True, 'approval_profile': 'ML-DSA-44',
           'approval_signature_bytes': sig_bytes, 'phases': phases,
           'finding': 'A third party with no key can produce a second valid witness for the same txid by choosing the other control block of a duplicated leaf. A wtxid-bound approval then fails on a payment the signer made. The committed-witness digest (txid, witness items except the control block, scriptPubKey) survives the swap and still rejects a signer-made SIGHASH_ALL re-signature.',
           'scope': 'Single regtest node; single-key leaves; no annex. Wallet-approval identity only; no funds at risk; consensus, R6.20 and v0.6 fee display unchanged.',
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 1)}
    print(json.dumps(out, indent=1, sort_keys=True))
    p0, p1 = phases
    print('PASS Red-Team duplicate-leaf re-witness: control block 65 -> 97 B, vsize +8 vB, same txid; '
          f'third-party-first mined {p0["mined_wtxid_is"]}, late reject {p0["late_testmempoolaccept_reject"]}; '
          f'signer-first mined {p1["mined_wtxid_is"]}; wtxid approval on third-party mined {p0["approvals"]["wtxid"]["mined"]}, '
          f'committed {p0["approvals"]["committed"]["mined"]}, committed vs ALL re-sign {p0["approvals"]["committed"]["signer_resigned_all"]}; '
          f'{out["wall_seconds"]}s')


if __name__ == '__main__':
    main()
