"""Measure the policy size of identical signed sweeps under three Core 28 settings."""
import hashlib
import json
import os
import shutil
import socket
import struct
import subprocess
import tempfile
import time
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks/sweep_policy_vsize_across_nodes.json'
VERIFY = 'python3 implementation/regtest/sweep_policy_vsize_across_nodes.py'
SETTINGS = (('default', 20), ('explicit-10', 10), ('explicit-40', 40))
MODES = ('DEFAULT', 'ALL')
FEE_SAT = 50000


def check(condition, message):
    if not condition:
        raise RuntimeError(message)


def executable(name):
    for candidate in (os.environ.get(name.upper().replace('-', '_')), shutil.which(name),
                      '/opt/bitcoin/bin/' + name, '/workspace/sitoshi/bitcoin-28.0/bin/' + name):
        if candidate and os.path.isfile(candidate) and os.access(candidate, os.X_OK):
            return str(Path(candidate).resolve())
    raise RuntimeError('Missing executable: ' + name)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def unused_port():
    with socket.socket() as sock:
        sock.bind(('127.0.0.1', 0))
        return sock.getsockname()[1]


@contextmanager
def node(datadir, daemon, client, setting, price):
    port = unused_port()
    common = ['-regtest', '-datadir=' + str(datadir), '-rpcport=' + str(port)]
    args = [daemon, *common, '-server=1', '-listen=0', '-connect=0', '-persistmempool=0',
            '-acceptnonstdtxn=0', '-rpcbind=127.0.0.1', '-rpcallowip=127.0.0.1', '-printtoconsole=1']
    if setting != 'default':
        args.append('-bytespersigop=' + str(price))

    def rpc(method, *params, wallet=False):
        command = [client, *common, '-rpcclienttimeout=30']
        if wallet:
            command.append('-rpcwallet=bench')
        command += [method, *map(str, params)]
        reply = subprocess.run(command, capture_output=True, text=True, timeout=45)
        if reply.returncode:
            raise RuntimeError(method + ': ' + reply.stderr.strip())
        raw = reply.stdout.strip()
        try:
            return json.loads(raw, parse_float=Decimal)
        except ValueError:
            return raw

    log = datadir / 'bench-console.log'
    with log.open('wb') as stream:
        proc = subprocess.Popen(args, stdout=stream, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 40
            while time.monotonic() < deadline:
                if proc.poll() is not None:
                    raise RuntimeError(log.read_text(errors='replace')[-2000:])
                try:
                    rpc('getblockcount')
                    break
                except RuntimeError:
                    time.sleep(0.15)
            else:
                raise RuntimeError('Core startup timed out')
            yield rpc
        finally:
            if proc.poll() is None:
                try:
                    rpc('stop')
                    proc.wait(timeout=30)
                finally:
                    if proc.poll() is None:
                        proc.kill()
                        proc.wait()


def unsigned_payment(coins, script):
    # These fixtures use fewer than 253 inputs and output scripts shorter than 253 bytes.
    check(0 < len(coins) < 253 and len(script) < 253, 'fixture exceeds one-byte CompactSize')
    tx = bytearray(struct.pack('<iB', 2, len(coins)))
    total = 0
    for coin in coins:
        tx.extend(bytes.fromhex(coin['txid'])[::-1])
        tx.extend(struct.pack('<IBI', coin['vout'], 0, 0xfffffffd))
        total += int(coin['amount'] * 100000000)
    tx.extend(struct.pack('<BqB', 1, total - FEE_SAT, len(script)))
    tx.extend(script)
    tx.extend(struct.pack('<I', 0))
    return bytes(tx)


def fixtures(rpc):
    rpc('createwallet', 'bench')
    tap = rpc('getnewaddress', 'tap', 'bech32m', wallet=True)
    legacy = rpc('getnewaddress', 'legacy', 'legacy', wallet=True)
    tap_info = rpc('getaddressinfo', tap, wallet=True)
    legacy_info = rpc('getaddressinfo', legacy, wallet=True)
    tap_script = bytes.fromhex(tap_info['scriptPubKey'])
    legacy_script = bytes.fromhex(legacy_info['scriptPubKey'])
    pub = bytes.fromhex(legacy_info['pubkey'])
    check(len(pub) == 33, 'expected compressed wallet key')
    multi_script = bytes([0x51, len(pub)]) + pub + bytes([0x51, 0xae])
    rpc('generatetoaddress', 121, tap)
    coins = sorted(rpc('listunspent', 101, wallet=True), key=lambda c: (c['txid'], c['vout']))
    shapes = [('p2tr-1', 1, tap_script, 0), ('p2pkh-1', 1, legacy_script, 4),
              ('bare-1', 1, multi_script, 80), ('bare-8', 8, multi_script, 80)]
    result = []
    for name, count, script, sigop_cost in shapes:
        selected, coins = coins[:count], coins[count:]
        check(len(selected) == count and all(c['scriptPubKey'] == tap_script.hex() for c in selected),
              'expected distinct mature Taproot coins')
        body = unsigned_payment(selected, script)
        lower_wu = 4 * len(body) + 2 + 66 * count
        upper_wu = lower_wu + count
        copies = {}
        for mode in MODES:
            signed = rpc('signrawtransactionwithwallet', body.hex(), '[]', mode, wallet=True)
            check(signed['complete'], 'incomplete wallet signature')
            decoded = rpc('decoderawtransaction', signed['hex'])
            width = 64 if mode == 'DEFAULT' else 65
            check(all(len(v['txinwitness']) == 1 and len(bytes.fromhex(v['txinwitness'][0])) == width
                      for v in decoded['vin']), name + ' signature width')
            expected = lower_wu if mode == 'DEFAULT' else upper_wu
            check(decoded['weight'] == expected, name + ' pre-signing weight bound')
            copies[mode] = dict(raw=signed['hex'], txid=decoded['txid'], wtxid=decoded['hash'],
                                weight=decoded['weight'], decoded_vsize=decoded['vsize'])
        check(copies['DEFAULT']['txid'] == copies['ALL']['txid'], 'signed bodies differ')
        check(copies['DEFAULT']['wtxid'] != copies['ALL']['wtxid'], 'expected different witnesses')
        result.append(dict(name=name, count=count, output_script=script.hex(), cost=sigop_cost,
                           lower_wu=lower_wu, upper_wu=upper_wu, copies=copies))
    return result


def policy_vsize(weight, sigop_cost, price):
    return (max(weight, sigop_cost * price) + 3) // 4


def observe(rpc, case, mode, setting, price):
    copy = case['copies'][mode]
    txid = rpc('sendrawtransaction', copy['raw'])
    entry = rpc('getmempoolentry', txid)
    check(txid == copy['txid'] and entry['wtxid'] == copy['wtxid'], 'mempool copy mismatch')
    check(entry['weight'] == copy['weight'] and entry['fees']['base'] * 100000000 == FEE_SAT,
          'unexpected mempool weight or fee')
    lower = policy_vsize(case['lower_wu'], case['cost'], price)
    upper = policy_vsize(case['upper_wu'], case['cost'], price)
    size = entry['vsize']
    check(lower <= size <= upper, case['name'] + ' policy bound misses observed size')
    check(size == (lower if mode == 'DEFAULT' else upper), case['name'] + ' endpoint mismatch')
    return dict(shape=case['name'], inputs=case['count'], signature_mode=mode, setting=setting,
                bytes_per_sigop=price, fixture_sigop_cost=case['cost'], script_pubkey=case['output_script'],
                txid=txid, wtxid=entry['wtxid'], weight_wu=entry['weight'], fee_sat=FEE_SAT,
                decoded_vsize=copy['decoded_vsize'], mempool_vsize=size,
                presign_lower_vb=lower, presign_upper_vb=upper)


def main():
    daemon, client = executable('bitcoind'), executable('bitcoin-cli')
    rows = []
    with tempfile.TemporaryDirectory(prefix='sitoshi-policy-size-') as temp:
        datadir = Path(temp)
        cases = None
        for setting, price in SETTINGS:
            for mode in MODES:
                with node(datadir, daemon, client, setting, price) as rpc:
                    version = rpc('getnetworkinfo')
                    check(version['version'] == 280000, 'requires Bitcoin Core 28.0')
                    check(rpc('getrawmempool') == [], 'mempool must start empty')
                    if cases is None:
                        cases = fixtures(rpc)
                    for case in cases:
                        rows.append(observe(rpc, case, mode, setting, price))
    spans = []
    for case in cases:
        for mode in MODES:
            group = [r for r in rows if r['shape'] == case['name'] and r['signature_mode'] == mode]
            check(len(group) == 3 and len({r['wtxid'] for r in group}) == 1, 'unpaired observations')
            sizes = {r['bytes_per_sigop']: r['mempool_vsize'] for r in group}
            if case['name'] in ('p2tr-1', 'p2pkh-1'):
                check(len(set(sizes.values())) == 1, 'weight-dominated control changed')
            if case['name'] == 'bare-1':
                check(sizes[10] < sizes[20] < sizes[40], 'policy sensitivity control was flat')
            spans.append(dict(shape=case['name'], signature_mode=mode, vsize_by_bytes_per_sigop=sizes))
    report = dict(schema='sitoshi/sweep-policy-vsize-across-nodes/1', result='PASS', verify_cmd=VERIFY,
                  core=version['subversion'], bitcoind_sha256=sha256(Path(daemon).read_bytes()),
                  source_sha256=sha256(Path(__file__).read_bytes()), measurements=rows, paired_sizes=spans,
                  scope='Core 28.0 regtest mempool policy size for confirmed Taproot key-path inputs and one known output. Each setting uses the same chain and signed bytes. Fee replacement and peer policy discovery require separate evidence.')
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(mode='w', encoding='utf-8', dir=DATASET.parent, delete=False) as out:
        staged = Path(out.name)
        json.dump(report, out, indent=2, sort_keys=True)
        out.write('\n')
    try:
        check(len(json.loads(staged.read_text())['measurements']) == 24, 'incomplete dataset')
        os.replace(staged, DATASET)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps(dict(result='PASS', dataset=str(DATASET.relative_to(ROOT)), core=version['subversion'],
                          entries=len(rows), paired_sizes=spans)))


if __name__ == '__main__':
    main()
