"""Compare three stock P2WSH payout encodings for SIT-BIP-0501 on private regtest.

The funded origin is a mature regtest coinbase. This isolates payout encoding
from BIP84 derivation and sponsorship, which have separate T2779 evidence.
OpenSSL creates a disposable signing key. A separate 32-byte backup supplies
an origin-bound opening. Only the three witness programs are needed to fund.
Run from any directory with Python, Z3, Core, OpenSSL and Typst on PATH.
"""
import hashlib
import hmac
import json
import os
import re
import socket
import struct
import subprocess
import sys
import tempfile
from decimal import Decimal
from pathlib import Path

from z3 import If, Ints, Or, Solver, sat, unsat

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
RELEASES = ROOT / 'specs/releases'
V13 = '857942bd84acbf6e10a75cb063d13a45b0cb03610101ac26832b05dab4b286f8'
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
MODES = ('plain', 'hashlock', 'script_opening')
VALUE = 1000000
FEE = 1500
MARK = '// release-editor: p2wsh-script-opening-weight-v1'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def double(data):
    return sha(sha(data))


def u32(n):
    return struct.pack('<I', n)


def u64(n):
    return struct.pack('<Q', n)


def short(data):
    require(len(data) < 253, 'fixture exceeds single-byte CompactSize')
    return bytes([len(data)]) + data


def point(txid, index):
    return bytes.fromhex(txid)[::-1] + u32(index)


def program(script):
    return b'\x00\x20' + sha(script)


def scripts(keyfile, seed, origin):
    require(len(origin) == 36 and len(seed) == 32, 'incorrect backup or outpoint size')
    der = subprocess.check_output(['openssl', 'ec', '-in', str(keyfile), '-pubout', '-conv_form', 'compressed', '-outform', 'DER'], stderr=subprocess.DEVNULL)
    key = der[-33:]
    require(key[0] in (2, 3) and der[-36:-33] == b'\x03\x22\x00', 'expected compressed SEC1 public key')
    opening = hmac.digest(seed, b'Sitoshi/P2WSH/opening/v1\x00' + origin, 'sha256')
    plain = short(key) + b'\xac'
    old = b'\xa8' + short(sha(opening)) + b'\x88' + plain
    folded = short(opening) + b'\x75' + plain
    return opening, dict(zip(MODES, (plain, old, folded)))


def low_s(der):
    require(der[:1] == b'\x30' and der[1] == len(der) - 2 and der[2] == 2, 'invalid ECDSA sequence')
    pos = 4 + der[3]
    require(der[pos] == 2 and pos + 2 + der[pos + 1] == len(der), 'invalid ECDSA scalar')
    r = int.from_bytes(der[4:pos], 'big')
    s = int.from_bytes(der[pos + 2:], 'big')
    require(0 < r < N and 0 < s < N, 'ECDSA scalar outside group')
    def integer(x):
        raw = x.to_bytes((x.bit_length() + 7) // 8, 'big')
        if raw[0] & 128:
            raw = b'\x00' + raw
        return b'\x02' + short(raw)
    return b'\x30' + short(integer(r) + integer(min(s, N - s)))


def restored_spends(req):
    keyfile = Path(req['signing_backup'])
    origin = bytes.fromhex(req['origin'])
    opening, policies = scripts(keyfile, bytes.fromhex(req['opening_backup']), origin)
    destination = bytes.fromhex(req['destination'])
    require(len(destination) == 22 and destination[:2] == b'\x00\x14', 'expected P2WPKH spend destination')
    results = {}
    for mode, script in policies.items():
        coin = req['coins'][mode]
        require(program(script).hex() == coin['program'], 'backup does not match funded program')
        prev = point(req['funding'], coin['index'])
        sequence = u32(0xffffffff)
        output = u64(VALUE - FEE) + short(destination)
        preimage = (u32(2) + double(prev) + double(sequence) + prev + short(script) + u64(VALUE)
                    + sequence + double(output) + u32(0) + u32(1))
        der = subprocess.check_output(['openssl', 'dgst', '-sha256', '-sign', str(keyfile)], input=sha(preimage))
        signature = low_s(der) + b'\x01'
        stack = [signature, opening, script] if mode == 'hashlock' else [signature, script]
        witness = bytes([len(stack)]) + b''.join(short(item) for item in stack)
        body = b'\x01' + prev + b'\x00' + sequence + b'\x01' + output
        stripped = u32(2) + body + u32(0)
        raw = u32(2) + b'\x00\x01' + body + witness + u32(0)
        results[mode] = {'raw': raw.hex(), 'script': script.hex(), 'signature_B': len(signature),
                         'computed_WU': 3 * len(stripped) + len(raw)}
    return results


def formal():
    a, b, c, stripped = Ints('plain_sig hashlock_sig folded_sig stripped_bytes')
    solver = Solver()
    solver.add(stripped > 0, *[condition for s in (a, b, c) for condition in (s >= 9, s <= 73)])
    def compact_len(n):
        return If(n < 253, 1, If(n < 65536, 3, If(n < 4294967296, 5, 9)))
    def weight(items):
        return 4 * stripped + 2 + compact_len(len(items)) + sum(compact_len(x) + x for x in items)
    pk_script = 1 + 33 + 1
    hash_script = 1 + 1 + 32 + 1 + pk_script
    folded_script = 1 + 32 + 1 + pk_script
    p = weight([a, pk_script]) - a
    h = weight([b, 32, hash_script]) - b
    f = weight([c, folded_script]) - c
    require(solver.check() == sat, 'empty BIP141 framing domain')
    solver.add(Or(h - p != 68, f - p != 34, h - f != 34))
    require(solver.check() == unsat, 'counterexample to signature-adjusted fixed costs')


def free_port():
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        return sock.getsockname()[1]


def btc(sats):
    return format(Decimal(sats) / Decimal(100000000), '.8f')


def panel(tmp):
    datadir = tmp / 'core'
    datadir.mkdir()
    options = ['-regtest', '-datadir=' + str(datadir), '-rpcport=' + str(free_port())]
    def rpc(name, *args):
        params = [arg if isinstance(arg, str) else json.dumps(arg, separators=(',', ':')) for arg in args]
        raw = subprocess.check_output(['bitcoin-cli', *options, '-rpcclienttimeout=60', name, *params], text=True).strip()
        try:
            return json.loads(raw, parse_float=Decimal)
        except ValueError:
            return raw
    with (tmp / 'node.log').open('wb') as log:
        node = subprocess.Popen(['bitcoind', *options, '-listen=0', '-discover=0', '-connect=0', '-printtoconsole=1'], stdout=log, stderr=log)
        try:
            subprocess.run(['bitcoin-cli', *options, '-rpcwait', '-rpcwaittimeout=45', 'getblockcount'], stdout=subprocess.DEVNULL, check=True, timeout=50)
            rpc('createwallet', 'replay')
            miner = rpc('getnewaddress', '', 'bech32')
            rpc('generatetoaddress', 101, miner)
            src = next(u for u in rpc('listunspent', 100) if u['spendable'] and u['amount'] > Decimal('1'))
            origin = point(src['txid'], src['vout'])
            keyfile = tmp / 'signing-backup.pem'
            subprocess.run(['openssl', 'ecparam', '-name', 'secp256k1', '-genkey', '-noout', '-out', str(keyfile)], check=True)
            seed = os.urandom(32)
            opening, policies = scripts(keyfile, seed, origin)
            programs = {mode: program(script).hex() for mode, script in policies.items()}
            require(len(set(programs.values())) == 3, 'funding programs coincide')
            require(opening not in policies['hashlock'] and policies['script_opening'][1:33] == opening, 'opening exposure mismatch')
            require(all(opening.hex() not in spk for spk in programs.values()), 'opening occurs in funding manifest')
            # Fund from programs alone. Each raw descriptor contains only the public scriptPubKey.
            outputs = []
            for spk in programs.values():
                desc = rpc('getdescriptorinfo', 'raw(' + spk + ')')['descriptor']
                address, = rpc('deriveaddresses', desc)
                outputs.append({address: btc(VALUE)})
            change = int(src['amount'] * 100000000) - 3 * VALUE - FEE
            outputs.append({rpc('getnewaddress', '', 'bech32'): btc(change)})
            unsigned = rpc('createrawtransaction', [{'txid': src['txid'], 'vout': src['vout']}], outputs)
            signed = rpc('signrawtransactionwithwallet', unsigned)
            require(signed['complete'], 'failed to sign funding transaction')
            funding = rpc('sendrawtransaction', signed['hex'])
            funding_block, = rpc('generatetoaddress', 1, miner)
            tx = rpc('getrawtransaction', funding, True, funding_block)
            coins = {}
            for mode, spk in programs.items():
                out, = [v for v in tx['vout'] if v['scriptPubKey']['hex'] == spk]
                require(out['value'] * 100000000 == VALUE, 'funded value mismatch')
                coins[mode] = {'index': out['n'], 'program': spk}
            dest = rpc('getaddressinfo', rpc('getnewaddress', '', 'bech32'))['scriptPubKey']
            request = {'funding': funding, 'coins': coins, 'destination': dest, 'origin': origin.hex(),
                       'signing_backup': str(keyfile), 'opening_backup': seed.hex()}
            restored = json.loads(subprocess.check_output([sys.executable, __file__, '--restore'], input=json.dumps(request), text=True, timeout=30))
            rows = {}
            for mode in MODES:
                row = restored[mode]
                result, = rpc('testmempoolaccept', [row['raw']])
                require(result['allowed'], 'Core rejected ' + mode + ': ' + str(result))
                txid = rpc('sendrawtransaction', row['raw'])
                seen = rpc('getrawtransaction', txid, True)
                witness = seen['vin'][0]['txinwitness']
                require(witness[-1] == policies[mode].hex() and len(bytes.fromhex(witness[0])) == row['signature_B'], 'mempool witness mismatch')
                if mode == 'hashlock':
                    require(witness[1] == opening.hex() and len(witness) == 3, 'hashlock opening mismatch')
                if mode == 'script_opening':
                    require(len(witness) == 2 and bytes.fromhex(witness[-1])[1:33] == opening, 'script opening mismatch')
                require(seen['weight'] == row['computed_WU'], 'Core and independent weight disagree')
                rows[mode] = {'txid': txid, 'weight_WU': seen['weight'], 'sig_B': row['signature_B'], 'script_B': len(policies[mode])}
            block, = rpc('generatetoaddress', 1, miner)
            confirmed = rpc('getblock', block)['tx']
            require(all(r['txid'] in confirmed for r in rows.values()), 'missing confirmed spend')
            adjusted = {k: v['weight_WU'] - v['sig_B'] for k, v in rows.items()}
            require(adjusted['hashlock'] - adjusted['plain'] == 68 and adjusted['script_opening'] - adjusted['plain'] == 34, 'measured delta mismatch')
            return {'core_version': rpc('getnetworkinfo')['version'], 'funding_txid': funding, 'spend_block': block, 'spends': rows}
        finally:
            if node.poll() is None:
                try:
                    subprocess.run(['bitcoin-cli', *options, 'stop'], capture_output=True, timeout=5)
                    node.wait(timeout=15)
                except subprocess.TimeoutExpired:
                    node.terminate()
                    node.wait(timeout=15)


def public_hashes():
    expected = {}
    for line in (RELEASES / 'SHA256SUMS.txt').read_text().splitlines():
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        digest, name = line.split(None, 1)
        require(re.fullmatch('[0-9a-fA-F]{64}', digest), 'bad manifest digest')
        name = Path(name.lstrip('*').strip()).name
        require(name not in expected, 'duplicate manifest entry')
        expected[name] = digest.lower()
    actual = {p.name: sha(p.read_bytes()).hex() for p in RELEASES.glob('*.pdf')}
    require(expected == actual and actual.get('Sitoshi-PQ-BTC-v1.3.pdf') == V13, 'public PDF checksum mismatch')
    return len(actual)


def archive(panel_result, tmp):
    original = DRAFT.read_bytes()
    rows = panel_result['spends']
    samples = ', '.join(f"{k.replace('_', ' ')} {v['weight_WU']} WU ({v['sig_B']} signature bytes)" for k, v in rows.items())
    note = ('\n\n' + MARK + '\n== Stock P2WSH rollover opening\n\n'
            'T2777 and T2779 confirmed restored hashlocked spends on stock Core. Both measured 68 WU above a plain P2WSH signature spend after adjusting for DER signature length. T2779 moved two payouts of 1,000,000 sat apiece with a 4,500 sat sponsor fee. Its observed spends weighed 440 and 507 WU with signature items of 72 and 71 bytes.\n\n'
            'A separate payout experiment funded three equal outputs and confirmed all three spends after restoring the signer in a fresh process. Core measured ' + samples + '. All three used 34-byte funding scripts. Placing the 32-byte outpoint-bound opening directly in the witness script before OP_DROP saves 34 WU per spend after adjusting for signature length. The P2WSH witness program commits to the entire script with SHA-256. Z3 checked the witness framing across signature lengths of 9 through 73 bytes.\n\n'
            'Wallet disclosure changes with this encoding. The recipient may share the final P2WSH address. The full descriptor or PSBT witness script containing the literal gives its recipient the opening before broadcast. Restoration in this fixture requires the opening backup, the original outpoint and the signing key. This experiment establishes stock spending and weight for an optional payout. The seed proof, protection before rollover and the R6.5 block CPU gate remain open.\n')
    contents = original if MARK.encode() in original else original + note.encode()
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, prefix='p2wsh-check-', suffix='.typ', delete=False) as f:
        candidate = Path(f.name)
        f.write(contents)
    try:
        subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(tmp / 'draft.pdf')], cwd=ROOT, check=True)
        require((tmp / 'draft.pdf').read_bytes().startswith(b'%PDF-'), 'missing compiled draft')
        require(DRAFT.read_bytes() == original, 'draft changed during compile')
        if contents != original:
            os.chmod(candidate, DRAFT.stat().st_mode & 0o777)
            os.replace(candidate, DRAFT)
    finally:
        candidate.unlink(missing_ok=True)
    return 'first verified panel archived' if contents != original else 'archival section present and recompiled'


def main():
    if sys.argv[1:] == ['--restore']:
        print(json.dumps(restored_spends(json.load(sys.stdin))))
        return
    formal()
    sibling = Path(__file__).with_name('redteam_bip84_paired_column_carries.py')
    subprocess.run([sys.executable, str(sibling)], cwd=ROOT, check=True, timeout=90)
    hashes = public_hashes()
    with tempfile.TemporaryDirectory(prefix='sitoshi-opening-') as directory:
        tmp = Path(directory)
        result = panel(tmp)
        result['draft'] = archive(result, tmp)
    result.update(status='verified', public_pdf_hashes_checked=hashes, v1_3_sha256=V13,
                  bip141_fixed_delta_counterexample='unsat', adjusted_saving_WU=34,
                  original_replay=sibling.name, scope='Stock payout encoding, private regtest and restored spend. R6.5 first-connection CPU is outstanding.')
    print(json.dumps(result))


if __name__ == '__main__':
    main()
