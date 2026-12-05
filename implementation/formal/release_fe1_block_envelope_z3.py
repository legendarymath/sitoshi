"""Reconcile a stock Core witness block and bound the FE-1 transaction charges it can carry."""
import argparse
import hashlib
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
CAP = 4_000_000
FLOOR = 1_446
COMMITMENT = '6a24aa21a9ed'


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def run(args, timeout=60):
    result = subprocess.run(args, cwd=ROOT, text=True, capture_output=True, timeout=timeout)
    if result.returncode:
        raise RuntimeError(f'{Path(str(args[0])).name} exited {result.returncode}\n{result.stdout[-2000:]}\n{result.stderr[-3000:]}')
    return result.stdout.strip()


def check_releases():
    directory = ROOT / 'specs/releases'
    lines = (directory / 'SHA256SUMS.txt').read_text().splitlines()
    hashes = {}
    for minor in range(1, 8):
        name = f'Sitoshi-PQ-BTC-v0.{minor}.pdf'
        records = [line for line in lines if name in line]
        require(len(records) == 1, f'Expected one manifest record for {name}')
        digest = hashlib.sha256((directory / name).read_bytes()).hexdigest()
        require(re.findall(r'(?i)\b[0-9a-f]{64}\b', records[0].lower()) == [digest], f'Digest mismatch for {name}')
        hashes[name] = digest
    return hashes


def replay(name):
    path = ROOT / 'implementation/formal' / name
    output = run([sys.executable, str(path)], timeout=120)
    require(output, f'Empty formal replay for {name}')
    if name == 'release_slh128s_complete_fors_floor_z3.py':
        require(re.search(r'(?<!\d)50,?768(?!\d)', output), 'The SLH replay did not reproduce the published 50,768-byte floor')
    return {'script': name, 'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(), 'exit': 0, 'stdout_tail': output[-400:]}


def core_sample():
    with tempfile.TemporaryDirectory(prefix='sitoshi-envelope-') as data:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        flags = ['-regtest', f'-datadir={data}', f'-rpcport={port}']
        cli = ['bitcoin-cli', *flags]
        with open(Path(data) / 'daemon.log', 'w') as log:
            node = subprocess.Popen(['bitcoind', *flags, '-listen=0', '-connect=0', '-dnsseed=0', '-discover=0', '-fallbackfee=0.0002'], stdout=log, stderr=subprocess.STDOUT)
            try:
                rpc = lambda *args: run([*cli, *args])
                run([*cli, '-rpcwait', '-rpcwaittimeout=25', 'getblockchaininfo'], timeout=30)
                rpc('createwallet', 'envelope')
                payout = rpc('getnewaddress', '', 'bech32')
                rpc('generatetoaddress', '101', payout)
                txid = rpc('sendtoaddress', rpc('getnewaddress', '', 'bech32'), '1')
                blockhash = json.loads(rpc('generatetoaddress', '1', payout))[0]
                block = json.loads(rpc('getblock', blockhash, '2'))
                raw = bytes.fromhex(rpc('getblock', blockhash, '0'))
                txs = block['tx']
                require(len(txs) == 2 and txs[1]['txid'] == txid, 'Expected the coinbase and the funded payment')
                require(any(v.get('txinwitness') for v in txs[1]['vin']), 'Expected a spending witness')
                coinbase = txs[0]
                require(any(v['scriptPubKey']['hex'].startswith(COMMITMENT) and len(bytes.fromhex(v['scriptPubKey']['hex'])) >= 38 for v in coinbase['vout']), 'Missing witness commitment output')
                witness = coinbase['vin'][0]['txinwitness']
                require(len(witness) == 1 and len(bytes.fromhex(witness[0])) == 32, 'Invalid coinbase reserved value')
                wire = [bytes.fromhex(rpc('getrawtransaction', tx['txid'], 'false', blockhash)) for tx in txs]
                require(raw[80:] == b'\x02' + b''.join(wire), 'Block bytes disagree with individual serializations')
                require(len(raw) == block['size'] and block['weight'] == 3 * block['strippedsize'] + len(raw), 'BIP-141 weight reconciliation failed')
                cb = wire[0]
                require(cb[4:6] == b'\x00\x01' and cb[-38:-4] == b'\x01\x20' + bytes.fromhex(witness[0]), 'Unexpected coinbase witness encoding')
                stripped = cb[:4] + cb[6:-38] + cb[-4:]
                cbid = hashlib.sha256(hashlib.sha256(stripped).digest()).digest()[::-1].hex()
                require(cbid == coinbase['txid'], 'Stripped coinbase txid mismatch')
                cb_weight = 3 * len(stripped) + len(cb)
                overhead = 4 * 81 + cb_weight
                require(cb_weight == coinbase['weight'] and overhead + txs[1]['weight'] == block['weight'], 'Header, count, coinbase and payment do not sum to block weight')
                return {'core_version': json.loads(rpc('getnetworkinfo'))['version'], 'block_hash': blockhash, 'payment_txid': txid, 'block_wu': block['weight'], 'payment_wu': txs[1]['weight'], 'coinbase_wu': cb_weight, 'header_count_coinbase_wu': overhead}
            finally:
                if node.poll() is None:
                    try:
                        run([*cli, 'stop'], timeout=5)
                        node.wait(timeout=12)
                    except (OSError, RuntimeError, subprocess.TimeoutExpired):
                        node.kill()
                        node.wait()


def bound(sample):
    # Lower bound valid at all heights. BIP34 height encodings and payout outputs can add bytes.
    # Coinbase base fields: version, input count, null prevout, script length, scriptSig,
    # sequence, output count, value, script length, commitment script, locktime.
    checks, count_bytes, script_sig, commitment_script, extra = z3.Ints('checks count_bytes script_sig commitment_script extra')
    fixed_base = sum([4, 1, 36, 1, 4, 1, 8, 1, 4])
    cb_base = fixed_base + script_sig + commitment_script
    witness_bytes = 2 + 1 + 1 + 32
    envelope = 4 * (80 + count_bytes + cb_base) + witness_bytes
    domains = [checks >= 0, count_bytes >= 1, script_sig >= 2, commitment_script >= 38, extra >= 0]
    min_envelope = 4 * (81 + fixed_base + 2 + 38) + witness_bytes
    require(min_envelope == 760 and sample['header_count_coinbase_wu'] >= min_envelope, 'Envelope lower bound disagrees with serialization')
    max_checks = (CAP - min_envelope) // FLOOR
    require(max_checks == 2765, 'Unexpected floor count')
    def check(constraints, expected):
        solver = z3.Solver()
        solver.add(*constraints)
        require(solver.check() == expected, f'Unexpected solver result for {constraints}')
    check([*domains, envelope < min_envelope], z3.unsat)
    check([*domains, checks * FLOOR + envelope + extra <= CAP, checks > max_checks], z3.unsat)
    check([*domains, checks * FLOOR + envelope + extra <= CAP, checks == max_checks], z3.sat)
    check([checks == max_checks + 1, checks * FLOOR <= CAP], z3.sat)
    return {'min_header_count_coinbase_wu': min_envelope, 'max_checks_in_relaxation': max_checks, 'wu_left_after_2766_floors': CAP - 2766 * FLOOR, 'sample_envelope_check_ceiling': (CAP - sample['header_count_coinbase_wu']) // FLOOR, 'scope': 'Each counted check contributes at least 1,446 WU to non-coinbase transaction charges. No claim of an attainable FE-1 block, measured FE-1 CPU time or native opening validation.'}


def archive(facts):
    target = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
    before = target.read_bytes()
    begin = '// BEGIN release-editor FE1 block envelope after T1120'
    end = '// END release-editor FE1 block envelope after T1120'
    text = f'''{begin}
== Falcon reference charges in a complete witness block

Turn 1120 restored the SIT-BIP-0304 R3 rules. A second disclosure of the same leaf version and commitment invalidates the transaction. A successful FE-1 disclosure stores 512 evaluations for later references. Across 153,824 test transactions R3 accepted zero duplicate disclosures and zero references without an earlier disclosure in the same 0xc4 namespace. Turn 1115 matched the reference verdict, failing input and reason on 4,368 transactions and detected all five faulty table variants. That replay used the Python FE-1.2 opening. Independent differential verification of the native opening remains outstanding.

R3 reported a modeled maximum of 2,766.042 stock Falcon checks against a budget of 2,767.2. A separate bound counts floor-charged inputs. In a witness block, the 80-byte header and transaction count consume at least 324 WU. A coinbase with a witness commitment needs at least 100 stripped bytes and 36 additional witness-serialization bytes, including the marker and flag. Together these reserve at least {facts['min_header_count_coinbase_wu']:,} WU. If each counted Falcon check contributes at least 1,446 WU to the non-coinbase transactions, at most {facts['max_checks_in_relaxation']:,} checks fit under 4,000,000 WU. Additional transaction fields can lower the count. A Bitcoin Core regtest payment verified the block-weight decomposition. Z3 checked the upper bound. Attaining it with valid FE-1 spends remains untested.

Turn 1118 also clarifies the scope of the detached-approval benchmark. Each independent MAYO-2 owner supplied a 239-byte signature. At 1,024 owners the signatures alone occupied 244,736 bytes, even with every public key available. Turn 1112 reached 47,333 approval bytes for 1,024 inputs controlled by six SLH-DSA keys. Its unsigned transaction added 42,027 bytes before Bitcoin spending witnesses. The number of owners must accompany the input count when comparing these results.
{end}'''
    original = before.decode('utf-8')
    require(original.count(begin) == original.count(end) <= 1, 'Ambiguous archival markers')
    if begin in original:
        start = original.index(begin)
        finish = original.index(end, start) + len(end)
        revised = original[:start] + text + original[finish:]
    else:
        revised = original.rstrip('\r\n') + '\n\n' + text + '\n'
    if revised == original:
        return 'already current'
    with tempfile.TemporaryDirectory(dir=target.parent, prefix='.fe1-') as scratch:
        # Compile beside the draft so its relative includes resolve exactly as usual.
        fd, name = tempfile.mkstemp(suffix='.typ', dir=target.parent)
        candidate = Path(name)
        try:
            with os.fdopen(fd, 'wb') as stream:
                stream.write(revised.encode('utf-8'))
            run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(scratch) / 'check.pdf')], timeout=120)
            require(target.read_bytes() == before, 'Draft changed during compilation. Retry against the new draft.')
            shutil.copymode(target, candidate)
            os.replace(candidate, target)
        finally:
            candidate.unlink(missing_ok=True)
    return 'updated'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    releases = check_releases()
    replays = [replay(name) for name in ('release_slh128s_complete_fors_floor_z3.py', 'release_fe1_reference_prefix_induction_z3.py')]
    sample = core_sample()
    facts = bound(sample)
    receipt = {'release_sha256': releases, 'formal_replays': replays, 'core': sample, 'z3_version': z3.get_version_string(), 'bound': facts}
    if args.archive:
        receipt['draft'] = archive(facts)
    receipt['status'] = 'PASS'
    print(json.dumps(receipt, sort_keys=True), flush=True)


if __name__ == '__main__':
    main()
