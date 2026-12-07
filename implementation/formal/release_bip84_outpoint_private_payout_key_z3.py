"""Compare an outpoint-derived P2WSH payout with the T2782 confirmed spend.

All keys are public test fixtures. Bitcoin Core runs on an isolated regtest.
The experimental derivation path is part of the backup format. The origin
means the deposit spent by the rollover, never the rollover's own txid.
"""
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import shutil
import socket
import subprocess
import sys
import tempfile

import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
HARD = 1 << 31
ORDER = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SEED = hashlib.sha512(b'Sitoshi public regtest fixture: outpoint payout v1').digest()
PUBLIC_HASH = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'


def sha(data):
    return hashlib.sha256(data).digest()


def b58check(payload):
    data = payload + sha(sha(payload))[:4]
    alphabet = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz'
    n = int.from_bytes(data, 'big')
    digits = []
    while n:
        n, d = divmod(n, 58)
        digits.append(alphabet[d])
    return '1' * (len(data) - len(data.lstrip(b'\0'))) + ''.join(reversed(digits))


def word(n):
    return n.to_bytes(4, 'big')


def wif(secret):
    return b58check(b'\xef' + secret + b'\x01')


class Core:
    def __init__(self, datadir, port):
        self.options = ['-regtest', '-datadir=' + str(datadir), '-rpcport=' + str(port)]

    def rpc(self, method, *args, wallet=None):
        cmd = ['bitcoin-cli', *self.options, '-rpcclienttimeout=30', '-stdin']
        if wallet:
            cmd.append('-rpcwallet=' + wallet)
        lines = [a if isinstance(a, str) else json.dumps(a, separators=(',', ':')) for a in args]
        result = subprocess.run([*cmd, method], input=''.join(a + '\n' for a in lines), text=True, capture_output=True, timeout=40)
        if result.returncode:
            raise RuntimeError(method + ' failed: ' + result.stderr.strip())
        raw = result.stdout.strip()
        if raw.startswith(('{', '[')):
            return json.loads(raw)
        return raw

    def address(self, expr):
        check = self.rpc('getdescriptorinfo', expr)['checksum']
        return self.rpc('deriveaddresses', expr + '#' + check)[0]

    def pub(self, key):
        desc = self.rpc('getdescriptorinfo', 'pk(' + wif(key) + ')')['descriptor']
        match = re.fullmatch(r'pk\(((?:02|03)[0-9a-f]{64})\)#[a-z0-9]{8}', desc)
        if not match:
            raise ValueError('Core did not return a compressed public key descriptor')
        return bytes.fromhex(match[1])


def master(seed):
    digest = hmac.digest(b'Bitcoin seed', seed, 'sha512')
    assert 0 < int.from_bytes(digest[:32], 'big') < ORDER
    return digest[:32], digest[32:]


def child(core, parent, index):
    secret, chain = parent
    data = b'\0' + secret if index & HARD else core.pub(secret)
    digest = hmac.digest(chain, data + word(index), 'sha512')
    delta = int.from_bytes(digest[:32], 'big')
    value = (delta + int.from_bytes(secret, 'big')) % ORDER
    if delta >= ORDER or value == 0:
        raise ValueError('Invalid BIP32 child at the specified path. Stop before funding.')
    return value.to_bytes(32, 'big'), digest[32:]


def old_keys(core, seed):
    node = master(seed)
    for n in (84, 1):
        node = child(core, node, HARD + n)
    parent_pub = core.pub(node[0])
    fingerprint = hashlib.new('ripemd160', sha(parent_pub)).digest()[:4]
    account = child(core, node, HARD)
    account_xpub = b58check(bytes.fromhex('043587cf03') + fingerprint + word(HARD) + account[1] + core.pub(account[0]))
    deposit = child(core, child(core, account, 0), 0)[0]
    return deposit, account_xpub


def payout(core, seed, txid, vout):
    origin = bytes.fromhex(txid)[::-1] + vout.to_bytes(4, 'little')
    assert len(origin) == 36
    node = master(seed)
    # 0x534954 is an experimental branch label. All twelve outpoint words
    # are used. There is no truncated wallet index or external index table.
    path = [0x534954, 1] + [int.from_bytes(origin[i:i+3], 'big') for i in range(0, 36, 3)]
    for n in path:
        node = child(core, node, HARD + n)
    public = core.pub(node[0])
    script = b'\x21' + public + b'\xac'
    return node[0], script


def formal():
    origin = z3.BitVec('serialized_outpoint', 288)
    words = [z3.Extract(i + 23, i, origin) for i in range(264, -1, -24)]
    indices = [z3.Concat(z3.BitVecVal(128, 8), w) for w in words]
    recovered = z3.Concat(*[z3.Extract(23, 0, index) for index in indices])
    solver = z3.Solver()
    solver.add(z3.Or(recovered != origin, *[z3.Extract(31, 31, i) != 1 for i in indices]))
    assert solver.check() == z3.unsat
    stripped, new_sig, old_sig = z3.Ints('stripped new_sig old_sig')
    # BIP141, one input, two witness items. Both CompactSize lengths fit in one byte.
    def weight(sig, script_len):
        return 4 * stripped + 2 + 1 + 1 + sig + 1 + script_len
    solver = z3.Solver()
    solver.add(stripped > 0, new_sig >= 9, new_sig <= 73, old_sig >= 9, old_sig <= 73)
    solver.add((weight(old_sig, 69) - old_sig) - (weight(new_sig, 35) - new_sig) != 34)
    assert solver.check() == z3.unsat


def restored_signer():
    r = json.load(sys.stdin)
    core = Core(r['datadir'], r['port'])
    key, script = payout(core, bytes.fromhex(r['seed']), r['origin_txid'], r['origin_vout'])
    prev = r['prev']
    if '0020' + sha(script).hex() != prev['scriptPubKey']:
        raise ValueError('Restored script does not open the funded witness program')
    result = core.rpc('signrawtransactionwithkey', r['raw'], [wif(key)], [dict(prev, witnessScript=script.hex())])
    assert result['complete']
    print(result['hex'])


def panel(core, directory, port):
    core.rpc('createwallet', 'miner')
    dest = core.rpc('getnewaddress', '', 'bech32', wallet='miner')
    def mine(count=1):
        return core.rpc('generatetoaddress', count, dest)[-1]
    mine(101)
    old_key, xpub = old_keys(core, SEED)
    watched = core.address('wpkh(' + xpub + '/0/0)')
    assert watched == core.address('wpkh(' + core.pub(old_key).hex() + ')')
    origin_txid = core.rpc('sendtoaddress', watched, 1, wallet='miner')
    block = mine()
    origin_tx = core.rpc('getrawtransaction', origin_txid, True, block)
    origins = [v['n'] for v in origin_tx['vout'] if v['scriptPubKey'].get('address') == watched]
    assert len(origins) == 1
    origin_vout = origins[0]
    _, script = payout(core, SEED, origin_txid, origin_vout)
    program = '0020' + sha(script).hex()
    address = core.rpc('decodescript', program)['address']
    source = [{'txid': origin_txid, 'vout': origin_vout}]
    rollover = core.rpc('createrawtransaction', source, [{address: 0.9999}])
    signed = core.rpc('signrawtransactionwithkey', rollover, [wif(old_key)])
    assert signed['complete']
    roll_id = core.rpc('sendrawtransaction', signed['hex'])
    block = mine()
    assert roll_id in core.rpc('getblock', block)['tx']
    utxo = core.rpc('gettxout', roll_id, 0)
    assert utxo['scriptPubKey']['hex'] == program and utxo['value'] == 0.9999
    prev = {'txid': roll_id, 'vout': 0, 'scriptPubKey': program, 'amount': utxo['value']}
    raw = core.rpc('createrawtransaction', [{'txid': roll_id, 'vout': 0}], [{dest: 0.9998}])
    old_only = core.rpc('signrawtransactionwithkey', raw, [wif(old_key)], [dict(prev, witnessScript=script.hex())])
    assert old_only['complete'] is False
    for seed, txid, index in [(sha(SEED), origin_txid, origin_vout), (SEED, origin_txid, origin_vout ^ 1), (SEED, f'{int(origin_txid,16)^1:064x}', origin_vout)]:
        _, other = payout(core, seed, txid, index)
        assert sha(other) != sha(script)
    request = dict(datadir=str(directory), port=port, seed=SEED.hex(), origin_txid=origin_txid, origin_vout=origin_vout, prev=prev, raw=raw)
    child_process = subprocess.run([sys.executable, __file__, '--restore'], input=json.dumps(request), text=True, capture_output=True, timeout=50)
    if child_process.returncode:
        raise RuntimeError(child_process.stderr)
    spend = child_process.stdout.strip()
    tx = core.rpc('decoderawtransaction', spend)
    signature, opened = map(bytes.fromhex, tx['vin'][0]['txinwitness'])
    assert opened == script and len(opened) == 35
    txid = core.rpc('sendrawtransaction', spend)
    spend_block = mine()
    confirmed = core.rpc('getrawtransaction', txid, True, spend_block)
    assert confirmed['hash'] == tx['hash'] and confirmed['weight'] == tx['weight']
    # Direct comparison to the measured T2782 row, including its actual DER length.
    normalized = confirmed['weight'] - len(signature)
    saving = (474 - 72) - normalized
    assert saving == 34 and normalized == 439 - 71
    return dict(core=core.rpc('getnetworkinfo')['version'], deposit=origin_txid, origin_vout=origin_vout, rollover=roll_id, confirmed_spend=txid, spend_block=spend_block, spend_WU=confirmed['weight'], signature_B=len(signature), script_B=len(script), normalized_saving_WU=saving, old_key_alone_complete=old_only['complete'], mismatched_restores=3)


def public_hashes():
    releases = ROOT / 'specs/releases'
    manifest = {}
    for line in (releases / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip():
            continue
        digest, filename = line.split(maxsplit=1)
        name = Path(filename.lstrip('*')).name
        assert name not in manifest and re.fullmatch('[0-9a-f]{64}', digest)
        manifest[name] = digest
    actual = {p.name: sha(p.read_bytes()).hex() for p in releases.glob('*.pdf')}
    assert actual == manifest and actual['Sitoshi-PQ-BTC-v1.3.pdf'] == PUBLIC_HASH
    return len(actual)


def archive(result):
    heading = '= Restoring a fresh P2WSH payout key from the spent BIP84 outpoint'
    old = DRAFT.read_bytes()
    if heading.encode() in old:
        return 'previously archived'
    text = f'''\n\n{heading}

Stock Bitcoin Core confirmed a rollover from a BIP84 deposit and a spend signed in a fresh process from the same backup seed and the original deposit outpoint. The original account xpub reproduced the deposit address. The payout used a separate hardened BIP32 branch and a 35-byte pay-to-public-key witness script inside P2WSH. Its spend weighed {result['spend_WU']} WU with a {result['signature_B']}-byte signature. At equal signature length it saved 34 WU against the 69-byte witness script confirmed in Turn 2782. Both comparisons use one input and one P2WPKH destination.

The funding coordinator needs only the witness program. Sharing the fresh public key, a descriptor containing it, or the witness script ends concealment. The first broadcast of the spend also reveals the key. In this fixture the original deposit key alone could not sign the payout. Security depends on the seed remaining private, the fresh key staying concealed and the owner completing the rollover. A wallet restoring this experimental branch needs the derivation rule and the original deposit outpoint. Z3 checked lossless outpoint indexing and signature-adjusted weight. The test supplies no post-quantum signature or owner precedence for a deposit exposed before rollover.
'''
    with tempfile.TemporaryDirectory() as out:
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
            candidate = Path(staged.name)
        try:
            candidate.write_bytes(old + text.encode())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(out) / 'draft.pdf')], check=True, timeout=120)
            if DRAFT.read_bytes() != old:
                raise RuntimeError('Archival source changed during compilation. Retry against the latest source.')
            shutil.copymode(DRAFT, candidate)
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'archival draft compiled'


def main():
    formal()
    count = public_hashes()
    with tempfile.TemporaryDirectory() as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        core = Core(directory, port)
        with subprocess.Popen(['bitcoind', *core.options, '-server=1', '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-printtoconsole=0', '-fallbackfee=0.0002']) as node:
            try:
                subprocess.run(['bitcoin-cli', *core.options, '-rpcwait', '-rpcwaittimeout=25', 'getblockcount'], check=True, capture_output=True, timeout=30)
                result = panel(core, directory, port)
            finally:
                if node.poll() is None:
                    node.terminate()
                    try:
                        node.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        node.kill()
    result.update(public_PDF_hashes_checked=count, z3_counterexample_queries_unsat=2, draft=archive(result))
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    if sys.argv[1:] == ['--restore']:
        restored_signer()
    else:
        main()
