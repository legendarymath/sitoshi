'''Red-Team: a co-signer can re-witness a jointly signed Taproot payment.

Turn 774 showed that a third party can swap the control block of a duplicated
leaf, so a wtxid-bound PQ approval fails on a payment the signer made. It
proposed a committed-witness digest: txid, every witness item except the last
one in each input, and the funded scriptPubKey. This audit tests two gaps in
that digest on a real two-party payment.

1. Co-signer re-witness. Alice and Bob each fund one key-path Taproot input of
   one transaction. Bob can re-sign his own input with SIGHASH_ALL (65 bytes)
   instead of SIGHASH_DEFAULT (64 bytes) using only his own key. The txid is
   unchanged. Any digest over every input witness then fails on the payment
   Alice approved once Bob's variant is mined.
2. Key-path blind spot. Turn 774's digest drops the last witness item of every
   input. For a key-path spend that item is the signature itself, so the digest
   commits to no signature and accepts Alice's own re-signature.

The proposed fix scopes the digest to the approver's inputs: txid, each own
input index, prevout scriptPubKey and amount, and that input's witness items,
dropping the control block only for script-path spends (the BIP341 annex rule
is applied first). Turn 774's function is loaded from its file and called
unchanged. Scope: one regtest node, Core wallet PSBT signing, key-path inputs,
plus offline synthetic script-path and annex vectors. Wallet-approval identity
only; consensus, R6.20 and the v0.6 fee display are unchanged.
'''
import base64
import hashlib
import importlib.util
import json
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

LABEL = b'Sitoshi/redteam-approval-subject/v1' + bytes([0])
FEE_EACH = Decimal('0.00010000')
ANNEX_TAG = 0x50
T774_FILE = Path(__file__).with_name('hybrid_approval_duplicate_leaf_rewitness_audit.py')
VERIFY_CMD = 'python3 implementation/redteam/hybrid_approval_cosigner_rewitness_audit.py'
MODES = ('txid', 'wtxid', 't774_committed', 'all_input_witness', 'own_input_scoped')
VIEWS = ('joint_signed', 'cosigner_resigned', 'approver_resigned', 'mined')


def require(cond, what):
    if not cond:
        raise SystemExit('FAIL: ' + str(what))


def load_t774():
    spec = importlib.util.spec_from_file_location('t774_rewitness', T774_FILE)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod, hashlib.sha256(T774_FILE.read_bytes()).hexdigest()


@contextmanager
def regtest():
    with tempfile.TemporaryDirectory(prefix='rt-cosigner-') as temp:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        cookie = Path(temp, 'regtest', '.cookie')
        node = subprocess.Popen(['bitcoind', '-regtest', '-server=1', '-listen=0', '-connect=0',
                                 '-dnsseed=0', '-discover=0', '-printtoconsole=0',
                                 '-fallbackfee=0.0002', '-datadir=' + temp, '-rpcport=' + str(port)])

        def rpc(method, *params, wallet=None):
            route = '/wallet/' + wallet if wallet else '/'
            auth = base64.b64encode(cookie.read_bytes().strip()).decode('ascii')
            request = Request('http://127.0.0.1:' + str(port) + route,
                              data=json.dumps({'id': 1, 'method': method, 'params': list(params)}).encode(),
                              headers={'Authorization': 'Basic ' + auth, 'Content-Type': 'application/json'})
            try:
                with urlopen(request, timeout=60) as reply:
                    result = json.load(reply, parse_float=Decimal)
            except HTTPError as exc:
                raise RuntimeError(method + ': ' + exc.read().decode()) from exc
            if result.get('error'):
                raise RuntimeError(method + ': ' + str(result.get('error')))
            return result['result']

        try:
            deadline = time.monotonic() + 60
            while True:
                if node.poll() is not None:
                    raise RuntimeError('private bitcoind exited with ' + str(node.returncode))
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


def frame(item):
    return len(item).to_bytes(4, 'little') + item


def witness(vin):
    return [bytes.fromhex(x) for x in vin.get('txinwitness', [])]


def committed_items(items):
    items = list(items)
    annex = []
    if len(items) >= 2 and items[-1][:1] == bytes([ANNEX_TAG]):
        annex = [items[-1]]
        items = items[:-1]
    if len(items) == 1:
        return items + annex, 'key_path'
    return items[:-1] + annex, 'script_path'


def input_digest(h, vin):
    items, _ = committed_items(witness(vin))
    h.update(len(items).to_bytes(4, 'little'))
    for item in items:
        h.update(frame(item))


def all_input_witness(dec):
    h = hashlib.sha256(LABEL + b'all-inputs' + bytes([0]) + bytes.fromhex(dec['txid']))
    for i, vin in enumerate(dec['vin']):
        h.update(i.to_bytes(4, 'little'))
        input_digest(h, vin)
    return h.digest()


def own_input_scoped(dec, own):
    h = hashlib.sha256(LABEL + b'own-inputs' + bytes([0]) + bytes.fromhex(dec['txid']))
    h.update(len(own).to_bytes(4, 'little'))
    for idx, spk, amount in sorted(own):
        h.update(idx.to_bytes(4, 'little') + bytes([len(spk)]) + spk + amount.to_bytes(8, 'little'))
        input_digest(h, dec['vin'][idx])
    return h.digest()


def subjects(t774, dec, own):
    spk = own[0][1]
    base = t774.subjects(dec, spk)
    return {'txid': base['txid'], 'wtxid': base['wtxid'], 't774_committed': base['committed'],
            'all_input_witness': all_input_witness(dec), 'own_input_scoped': own_input_scoped(dec, own)}


def synthetic(witnesses):
    return {'txid': '11' * 32, 'hash': '22' * 32,
            'vin': [{'txinwitness': [w.hex() for w in wit]} for wit in witnesses]}


def offline_vectors(t774):
    sig64 = bytes(range(64))
    sig65 = sig64 + bytes([1])
    script = bytes([0x20]) + bytes(range(32)) + bytes([0xac])
    cb65 = bytes([0xc0]) + bytes(64)
    cb97 = bytes([0xc0]) + bytes(96)
    annex = bytes([ANNEX_TAG, 7])
    own = [(0, bytes([0x51, 0x20]) + bytes(32), 100000000)]

    def same(mode, a, b):
        return subjects(t774, synthetic(a), own)[mode] == subjects(t774, synthetic(b), own)[mode]

    got = {
        'scoped_control_block_swap_equal': same('own_input_scoped', [[sig64, script, cb65]], [[sig64, script, cb97]]),
        'scoped_key_path_resign_equal': same('own_input_scoped', [[sig64]], [[sig65]]),
        't774_key_path_resign_equal': same('t774_committed', [[sig64]], [[sig65]]),
        'scoped_script_path_resign_equal': same('own_input_scoped', [[sig64, script, cb65]], [[sig65, script, cb65]]),
        'scoped_annex_added_equal': same('own_input_scoped', [[sig64, script, cb65]], [[sig64, script, cb65, annex]]),
        'scoped_cosigner_input_change_equal': same('own_input_scoped', [[sig64], [sig64]], [[sig64], [sig65]]),
        'all_input_cosigner_change_equal': same('all_input_witness', [[sig64], [sig64]], [[sig64], [sig65]]),
        't774_cosigner_key_path_change_equal': same('t774_committed', [[sig64], [sig64]], [[sig64], [sig65]]),
    }
    expected = {'scoped_control_block_swap_equal': True, 'scoped_key_path_resign_equal': False,
                't774_key_path_resign_equal': True, 'scoped_script_path_resign_equal': False,
                'scoped_annex_added_equal': False, 'scoped_cosigner_input_change_equal': True,
                'all_input_cosigner_change_equal': False, 't774_cosigner_key_path_change_equal': True}
    require(got == expected, 'offline vectors: ' + json.dumps(got, sort_keys=True))
    require(committed_items([sig64, annex])[1] == 'key_path', 'annex key-path classification')
    require(committed_items([sig64, script, cb65])[1] == 'script_path', 'script-path classification')
    return got


def sats(amount):
    return int((Decimal(amount) * 100000000).to_integral_exact())


def live_payment(rpc):
    core = rpc('getnetworkinfo')['subversion']
    rpc('createwallet', 'miner')
    miner_addr = rpc('getnewaddress', '', 'bech32m', wallet='miner')
    rpc('generatetoaddress', 101, miner_addr)
    for name in ('alice', 'bob'):
        rpc('createwallet', name)
    a_addr = rpc('getnewaddress', '', 'bech32m', wallet='alice')
    b_addr = rpc('getnewaddress', '', 'bech32m', wallet='bob')
    b_change = rpc('getnewaddress', '', 'bech32m', wallet='bob')
    rpc('sendtoaddress', a_addr, 1.0, wallet='miner')
    rpc('sendtoaddress', b_addr, 1.0, wallet='miner')
    rpc('generatetoaddress', 1, miner_addr)
    ca, = rpc('listunspent', 1, 9999999, [a_addr], wallet='alice')
    cb, = rpc('listunspent', 1, 9999999, [b_addr], wallet='bob')
    spk_a = bytes.fromhex(ca['scriptPubKey'])
    require(len(spk_a) == 34 and spk_a[:2] == bytes([0x51, 0x20]), 'alice coin is not P2TR')
    require(bytes.fromhex(cb['scriptPubKey'])[:2] == bytes([0x51, 0x20]), 'bob coin is not P2TR')
    inputs = [{'txid': ca['txid'], 'vout': ca['vout'], 'sequence': 4294967293},
              {'txid': cb['txid'], 'vout': cb['vout'], 'sequence': 4294967293}]
    outputs = [{miner_addr: format(ca['amount'] - FEE_EACH, '.8f')},
               {b_change: format(cb['amount'] - FEE_EACH, '.8f')}]
    unsigned = rpc('utxoupdatepsbt', rpc('createpsbt', inputs, outputs))

    def part(wallet, mode):
        return rpc('walletprocesspsbt', unsigned, True, mode, True, False, wallet=wallet)['psbt']

    def joint(pa, pb):
        fin = rpc('finalizepsbt', rpc('combinepsbt', [pa, pb]))
        require(fin['complete'], 'joint PSBT incomplete')
        return fin['hex']

    a_def, a_all = part('alice', 'DEFAULT'), part('alice', 'ALL')
    b_def, b_all = part('bob', 'DEFAULT'), part('bob', 'ALL')
    hexes = {'joint_signed': joint(a_def, b_def),
             'cosigner_resigned': joint(a_def, b_all),
             'approver_resigned': joint(a_all, b_def)}
    decs = {k: rpc('decoderawtransaction', v) for k, v in hexes.items()}
    txid = decs['joint_signed']['txid']
    require(all(d['txid'] == txid for d in decs.values()), 'variants must share one txid')
    require(len({d['hash'] for d in decs.values()}) == 3, 'variants must have three wtxids')
    require(all(len(witness(v)) == 1 for d in decs.values() for v in d['vin']), 'expected key-path witnesses')
    sig_lens = {k: [len(witness(v)[0]) for v in d['vin']] for k, d in decs.items()}
    require(sig_lens == {'joint_signed': [64, 64], 'cosigner_resigned': [64, 65],
                         'approver_resigned': [65, 64]}, 'signature widths ' + json.dumps(sig_lens))
    vsize = {}
    for k, hx in hexes.items():
        res, = rpc('testmempoolaccept', [hx])
        require(res.get('allowed') is True, k + ': ' + json.dumps(res, default=str))
        vsize[k] = int(res['vsize'])
    rpc('sendrawtransaction', hexes['cosigner_resigned'])
    entry = rpc('getmempoolentry', txid)
    require(entry['wtxid'] == decs['cosigner_resigned']['hash'], 'mempool holds the wrong witness')
    late, = rpc('testmempoolaccept', [hexes['joint_signed']])
    require(late.get('allowed') is False, 'late joint witness admitted')
    block = rpc('generatetoaddress', 1, miner_addr)[0]
    mined = rpc('getrawtransaction', txid, True, block)
    require(mined['hash'] == decs['cosigner_resigned']['hash'], 'mined witness is not the co-signer variant')
    views = dict(decs)
    views['mined'] = mined
    own = [(0, spk_a, sats(ca['amount']))]
    record = {'core': core, 'txid': txid, 'wtxid': {k: d['hash'] for k, d in views.items()},
              'signature_bytes_by_input': sig_lens, 'vsize': vsize,
              'first_broadcast': 'cosigner_resigned', 'mined_wtxid_is': 'cosigner_resigned',
              'late_joint_reject': late.get('reject-reason')}
    return record, views, own


def approval_matrix(t774, views, own):
    expected = {
        'txid': dict.fromkeys(VIEWS, True),
        'wtxid': {'joint_signed': True, 'cosigner_resigned': False, 'approver_resigned': False, 'mined': False},
        't774_committed': dict.fromkeys(VIEWS, True),
        'all_input_witness': {'joint_signed': True, 'cosigner_resigned': False, 'approver_resigned': False, 'mined': False},
        'own_input_scoped': {'joint_signed': True, 'cosigner_resigned': True, 'approver_resigned': False, 'mined': True},
    }
    table = {}
    sig_bytes = 0
    with oqs.Signature('ML-DSA-44') as signer, oqs.Signature('ML-DSA-44') as verifier:
        pk = signer.generate_keypair()
        mine = subjects(t774, views['joint_signed'], own)
        for mode in MODES:
            approval = signer.sign(mine[mode])
            sig_bytes = len(approval)
            table[mode] = {v: bool(verifier.verify(subjects(t774, views[v], own)[mode], approval, pk)) for v in VIEWS}
    require(table == expected, 'approval matrix: ' + json.dumps(table, sort_keys=True))
    return table, sig_bytes


def main():
    t0 = time.monotonic()
    t774, t774_sha = load_t774()
    offline = offline_vectors(t774)
    with regtest() as rpc:
        record, views, own = live_payment(rpc)
    table, sig_bytes = approval_matrix(t774, views, own)
    out = {'role': 'Red-Team', 'schema': 'sitoshi/redteam-cosigner-rewitness/1', 'result': 'PASS',
           'payment': record, 'approval_profile': 'ML-DSA-44', 'approval_signature_bytes': sig_bytes,
           'approvals': table, 'offline_vectors': offline,
           'source_sha256': {'implementation/redteam/hybrid_approval_duplicate_leaf_rewitness_audit.py': t774_sha,
                             'self': hashlib.sha256(Path(__file__).read_bytes()).hexdigest()},
           'finding': ('In a jointly signed Taproot payment, a co-signer can re-sign only their own input '
                       '(SIGHASH_ALL vs DEFAULT) to give the same txid with a new wtxid. Approvals over the wtxid '
                       'or over every input witness then fail on the mined payment the approver made. Turn 774 '
                       'committed digest drops the last item of each input, which on a key-path spend is the '
                       'signature, so it binds no signature and accepts the approver re-signature.'),
           'proposed_rule': ('Approval subject = SHA256(label, txid, for each own input: index, prevout scriptPubKey, '
                             'amount, witness items after removing the BIP341 annex, dropping the control block '
                             'only for script-path spends; annex re-appended).'),
           'scope': ('Single regtest node; Core 28 wallet PSBT signing; key-path inputs live, script-path and annex '
                     'offline. Wallet-approval identity only; no funds at risk; consensus, R6.20 and v0.6 fee '
                     'display unchanged.'),
           'verify_cmd': VERIFY_CMD, 'wall_seconds': round(time.monotonic() - t0, 1)}
    print(json.dumps(out, indent=1, sort_keys=True))
    vs = record['vsize']
    line = ('PASS Red-Team co-signer re-witness: one txid, 3 wtxids; vsize joint/cosigner/approver '
            + str(vs['joint_signed']) + '/' + str(vs['cosigner_resigned']) + '/' + str(vs['approver_resigned'])
            + ' vB; co-signer variant mined, late joint reject ' + str(record['late_joint_reject'])
            + '; on mined: wtxid ' + str(table['wtxid']['mined'])
            + ', all-input ' + str(table['all_input_witness']['mined'])
            + ', scoped ' + str(table['own_input_scoped']['mined'])
            + '; approver re-sign: t774 ' + str(table['t774_committed']['approver_resigned'])
            + ', scoped ' + str(table['own_input_scoped']['approver_resigned'])
            + '; offline 8/8; ' + str(out['wall_seconds']) + 's')
    print(line)


if __name__ == '__main__':
    main()
