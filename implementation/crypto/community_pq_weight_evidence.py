"""Check the units and evidentiary scope of the community digest supplied after Turn 407.

Run from the repository root with bitcoind and bitcoin-cli on PATH, or set
BITCOIND and BITCOIN_CLI to their executable paths. Uses an isolated regtest
node. Community artifact identifiers are digest prefixes supplied by the feed.
"""
import hashlib
import json
import os
from decimal import Decimal
from pathlib import Path
import shutil
import socket
import subprocess
import tempfile


# Shard, supplied source prefix, feed verdict, reported block_wu, reported ratio.
# Preserve decimal literals exactly. A fractional weight cannot be rounded into evidence.
T005 = (
    (24, '668f4862463b', 'PROVEN_SAFE', '120548667059', '0.06868603467941284'),
    (23, 'ff5549160966', 'PROVEN_SAFE', '2960000', '0.74'),
    (22, 'f22431304f85', 'PROVEN_SAFE', '1499668', '0.4499004'),
    (18, '3f504dc1ddb3', 'PROVEN_SAFE', '2960000', '0.888'),
    (21, 'cd542a0a8742', 'EXPLOIT_FOUND', '6750648', '0.04948724922407449'),
    (20, '8e151556626f', 'PROVEN_SAFE', '2960000', '0.888'),
    (19, 'ccec24f62b35', 'PROVEN_SAFE', '5993567680', '1798.0704838070483'),
    (17, 'e7aca32a720b', 'PROVEN_SAFE', '5068', '0.23941881952285765'),
    (16, '624d6ad4f69b', 'PROVEN_SAFE', '5515451', '40.5810625466691'),
    (15, 'f3993e288116', 'EXPLOIT_FOUND', '1670000000', '417.5'),
    (14, '7db2c4165d6e', 'EXPLOIT_FOUND', '1150.283066343314', '1.150283066343314'),
    (6, 'cd6e510e3b82', 'PROVEN_SAFE', '3200000', '1.115113794711237'),
    (12, 'ecd180c78a36', 'EXPLOIT_FOUND', '4002289.800000002', '1.2006870600687067'),
    (13, '09835e7e80cc', 'EXPLOIT_FOUND', '39021000000', '9755.25'),
)

# Shard, supplied source prefix, inclusive seed range, tested, violations, max_ratio.
T002 = (
    (204, '58181040b445', 2040000, 2049999, 10000, 6766, '4.72'),
    (25, '6e5edf0aa5ec', 250000, 259999, 10000, 10000, '0.9666666666666667'),
    (11, 'b17fd4798738', 110000, 119999, 10000, 5307, '522'),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def executable(variable, name, sibling=None):
    if os.environ.get(variable):
        return os.environ[variable]
    found = shutil.which(name)
    if found:
        return found
    if sibling and Path(sibling).with_name(name).is_file():
        return str(Path(sibling).with_name(name))
    raise FileNotFoundError(f'Set {variable} to the {name} executable')


def core_reference():
    daemon = executable('BITCOIND', 'bitcoind')
    cli = executable('BITCOIN_CLI', 'bitcoin-cli', daemon)
    with tempfile.TemporaryDirectory(prefix='sitoshi-weight-') as data:
        with socket.socket() as probe:
            probe.bind(('127.0.0.1', 0))
            port = probe.getsockname()[1]
        flags = ['-regtest', f'-datadir={data}', f'-rpcport={port}']
        with open(Path(data) / 'node.log', 'w+b') as log:
            node = subprocess.Popen([daemon, *flags, '-server=1', '-listen=0', '-connect=0', '-discover=0', '-dnsseed=0', '-listenonion=0', '-printtoconsole=1'], stdout=log, stderr=subprocess.STDOUT)

            def call(*args):
                proc = subprocess.run([cli, *flags, *args], capture_output=True, text=True, timeout=45)
                if proc.returncode:
                    raise RuntimeError(proc.stderr.strip() or 'bitcoin-cli failed')
                return proc.stdout.strip()

            try:
                info = json.loads(call('-rpcwait', '-rpcwaittimeout=30', 'getblockchaininfo'))
                require(info['chain'] == 'regtest', 'expected isolated regtest')
                descriptor = json.loads(call('getdescriptorinfo', 'raw(51)'))['descriptor']
                block_hash, = json.loads(call('generatetodescriptor', '1', descriptor))
                template = json.loads(call('getblocktemplate', json.dumps({'rules': ['segwit']})))
                block = json.loads(call('getblock', block_hash, '1'))
                wire = bytes.fromhex(call('getblock', block_hash, '0'))
                require(len(wire) == block['size'], 'raw block size disagrees with RPC')
                header_id = hashlib.sha256(hashlib.sha256(wire[:80]).digest()).digest()[::-1].hex()
                require(header_id == block_hash == block['hash'], 'raw block identity mismatch')
                measured = 3 * block['strippedsize'] + len(wire)
                require(measured == block['weight'], 'serialized weight disagrees with Core')
                limit = template['weightlimit']
                require(type(limit) is int and limit == 4000000, 'unexpected template weight limit')
                return {'core_version': json.loads(call('getnetworkinfo'))['version'], 'blockhash': block_hash, 'serialized_bytes': len(wire), 'core_stripped_bytes': block['strippedsize'], 'block_wu': measured, 'template_weightlimit': limit}
            except Exception as exc:
                if node.poll() is not None:
                    log.seek(0)
                    tail = log.read()[-2000:].decode(errors='replace')
                    raise RuntimeError(f'isolated node exited: {tail}') from exc
                raise
            finally:
                if node.poll() is None:
                    node.terminate()
                    try:
                        node.wait(timeout=15)
                    except subprocess.TimeoutExpired:
                        node.kill()
                        node.wait()


def weight_issues(text, limit):
    weight = Decimal(text)
    require(weight.is_finite(), 'nonfinite weight')
    issues = []
    if weight != weight.to_integral_value():
        issues.append('fractional_wu')
    if weight <= 0:
        issues.append('nonpositive_wu')
    if weight > limit:
        issues.append('above_block_limit')
    return issues


def classify(limit):
    require(not weight_issues(str(limit), limit), 'inclusive upper boundary failed')
    require(weight_issues(str(limit + 1), limit) == ['above_block_limit'], 'upper boundary failed')
    require(weight_issues(f'{limit}.00001', limit) == ['fractional_wu', 'above_block_limit'], 'decimal precision lost')
    require(weight_issues('0', limit) == ['nonpositive_wu'], 'zero boundary failed')
    rows = []
    for shard, prefix, verdict, weight, ratio in T005:
        issues = weight_issues(weight, limit)
        rows.append({'shard': shard, 'source_prefix': prefix, 'feed_verdict': verdict, 'reported_block_wu': weight, 'reported_work_ratio': ratio, 'weight_issues': issues, 'disposition': 'clarify units or candidate scope' if issues else 'weight passes numeric screen only'})
    flags = {r['shard'] for r in rows if r['feed_verdict'] == 'EXPLOIT_FOUND'}
    require(len(rows) == len({r['shard'] for r in rows}) == 14, 'T-005 snapshot coverage mismatch')
    require(flags == {12, 13, 14, 15, 21}, 'flagged T-005 coverage mismatch')
    require(all(r['weight_issues'] for r in rows if r['shard'] in flags), 'flagged row needs separate disposition')
    require({r['shard'] for r in rows if not r['weight_issues']} == {6, 17, 18, 20, 22, 23}, 'numeric screen mismatch')
    counts = []
    for shard, prefix, first, last, tested, violations, ratio in T002:
        require(last - first + 1 == tested and 0 < violations <= tested, 'inconsistent reported count')
        counts.append({'shard': shard, 'source_prefix': prefix, 'seed_start': first, 'seed_end': last, 'reported_seeds_tested': tested, 'reported_violations': violations, 'reported_max_ratio': ratio, 'disposition': 'count arithmetic consistent; predicate and individual case pending'})
    return rows, counts


def main():
    core = core_reference()
    weights, counts = classify(core['template_weightlimit'])
    report = {'schema': 'sitoshi/community-pq-weight-evidence/1', 'digest_after_turn': 407, 'core_reference': core, 'T-005': weights, 'T-002': counts, 'required_T005_evidence': ['identify whether block_wu means serialized weight, charged weight, or an aggregate across candidates', 'supply the adopted rule revision, a public serialized case or frozen vector identifier, and the normalized-work denominator'], 'required_T002_evidence': ['supply the tested rule revision, ratio numerator and denominator, threshold and comparison direction, and an individual public case identifier'], 'scope': 'Snapshot metadata and Bitcoin Core serialization units. The Core block calibrates the unit only. Community assertions and Sitoshi charged-weight verdicts await independent case evidence.'}
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
