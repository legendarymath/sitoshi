"""Check the numeric evidence supplied with the Turn 407 community alerts."""

import hashlib
import json
import os
import shutil
import socket
import subprocess
import tempfile
from contextlib import contextmanager
from decimal import Decimal
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
DATASET = ROOT / 'benchmarks' / 'community_alert_weight_receipt_407.json'
WORK_LIMIT = Decimal('1.20')
# Keep the decimal spelling from the digest. Each artifact appears once even
# when it appeared both in the emergency header and in the shard listing.
WEIGHT_ALERTS = (
    (21, 'cd542a0a8742', 2, '6750648', '0.04948724922407449'),
    (15, 'f3993e288116', 3, '1670000000', '417.5'),
    (14, '7db2c4165d6e', 2, '1150.283066343314', '1.150283066343314'),
    (12, 'ecd180c78a36', 2, '4002289.800000002', '1.2006870600687067'),
    (13, '09835e7e80cc', 2, '39021000000', '9755.25'),
)
RATIO_ALERTS = (
    (204, '58181040b445', 3, 10000, 6766, '4.72'),
    (25, '6e5edf0aa5ec', 3, 10000, 10000, '0.9666666666666667'),
    (11, 'b17fd4798738', 3, 10000, 5307, '522'),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def bitcoin_binary(name):
    override = os.environ.get({'bitcoind': 'BITCOIND', 'bitcoin-cli': 'BITCOIN_CLI'}[name])
    if override:
        found = shutil.which(override)
        if not found:
            raise FileNotFoundError(override)
        return found
    found = shutil.which(name)
    if found:
        return found
    for directory in ('/opt/bitcoin/bin', '/workspace/sitoshi/bitcoin/bin', '/workspace/bitcoin/bin'):
        path = Path(directory) / name
        if path.is_file() and os.access(path, os.X_OK):
            return str(path)
    raise FileNotFoundError(name)


@contextmanager
def isolated_core():
    daemon = bitcoin_binary('bitcoind')
    cli = bitcoin_binary('bitcoin-cli')
    with tempfile.TemporaryDirectory(prefix='sitoshi-weight-receipt-') as directory:
        with socket.socket() as sock:
            sock.bind(('127.0.0.1', 0))
            port = sock.getsockname()[1]
        base = ['-regtest', f'-datadir={directory}', f'-rpcport={port}']
        with (Path(directory) / 'node.log').open('w+b') as log:
            node = subprocess.Popen([daemon, *base, '-server=1', '-listen=0', '-connect=0', '-discover=0', '-disablewallet=1', '-rpcbind=127.0.0.1', '-printtoconsole=1'], stdout=log, stderr=subprocess.STDOUT)

            def rpc(*args):
                result = subprocess.run([cli, *base, '-rpcwait', '-rpcwaittimeout=25', *args], capture_output=True, text=True, timeout=40)
                if result.returncode:
                    raise RuntimeError(f'{args[0]} failed: {result.stderr.strip()}')
                return result.stdout.strip()

            try:
                info = json.loads(rpc('getblockchaininfo'))
                require(info['chain'] == 'regtest' and info['blocks'] == 0, 'expected a new regtest chain')
                yield rpc
            except Exception:
                if node.poll() is not None:
                    log.seek(0)
                    raise RuntimeError(log.read().decode(errors='replace')[-2000:])
                raise
            finally:
                if node.poll() is None:
                    node.terminate()
                    try:
                        node.wait(timeout=20)
                    except subprocess.TimeoutExpired:
                        node.kill()
                        node.wait()


def core_control():
    with isolated_core() as rpc:
        # Public testnet/regtest P2PKH address. The fixture never spends the reward.
        hashes = json.loads(rpc('generatetoaddress', '1', 'mipcBbFg9gMiCh81Kj8tqqdgoZub1ZJRfn'))
        require(len(hashes) == 1, 'expected one mined control block')
        tip = hashes[0]
        template = json.loads(rpc('getblocktemplate', '{"rules":["segwit"]}'))
        block = json.loads(rpc('getblock', tip, '1'))
        raw = bytes.fromhex(rpc('getblock', tip, '0'))
        header_hash = hashlib.sha256(hashlib.sha256(raw[:80]).digest()).digest()[::-1].hex()
        require(header_hash == block['hash'] == tip == template['previousblockhash'], 'template and block identity disagree')
        require(len(raw) == block['size'], 'raw and decoded block length disagree')
        weight = len(raw) + 3 * block['strippedsize']
        require(weight == block['weight'], 'BIP141 weight identity failed')
        limit = template['weightlimit']
        require(type(limit) is int and weight <= limit == 4000000, 'unexpected template limit')
        return {'core_version': json.loads(rpc('getnetworkinfo'))['version'], 'block_hash': tip, 'height': block['height'], 'raw_bytes': len(raw), 'core_stripped_bytes': block['strippedsize'], 'weight_wu': weight, 'template_weight_limit_wu': limit}


def check_weight(weight_text, ratio_text, limit):
    weight = Decimal(weight_text)
    ratio = Decimal(ratio_text)
    require(weight.is_finite() and ratio.is_finite(), 'non-finite report')
    require(weight > 0 and ratio >= 0, 'invalid measurement domain')
    reasons = []
    if weight != weight.to_integral_value():
        reasons.append('fractional_block_wu')
    if weight > limit:
        reasons.append('above_template_limit')
    if ratio <= WORK_LIMIT:
        reasons.append('work_ratio_at_or_below_threshold')
    return reasons


def check_boundaries(limit):
    # These are classifier test inputs, never community measurements.
    cases = [
        (str(limit), '1.20', ['work_ratio_at_or_below_threshold']),
        (str(limit), '1.20000000000000000001', []),
        (str(limit + 1), '1.21', ['above_template_limit']),
        (str(Decimal(limit) - Decimal('0.5')), '1.21', ['fractional_block_wu']),
        (str(Decimal(limit) + Decimal('0.5')), '1.21', ['fractional_block_wu', 'above_template_limit']),
    ]
    for weight, ratio, expected in cases:
        require(check_weight(weight, ratio, limit) == expected, f'boundary failed for {weight}, {ratio}')
    return len(cases)


def report_rows(limit):
    rows = []
    for shard, sha, peers, weight, ratio in WEIGHT_ALERTS:
        reasons = check_weight(weight, ratio, limit)
        rows.append({'task': 'T-005', 'shard': shard, 'reported_sha_prefix': sha, 'peer_ok': peers, 'reported_block_wu': weight, 'reported_normalized_work_ratio': ratio, 'numeric_exclusions': reasons, 'passes_numeric_screen': not reasons, 'evidence_needed': 'Weight definition, block serialization or complete transaction inventory, work numerator, reference denominator and units.'})
    for shard, sha, peers, seeds, violations, ratio in RATIO_ALERTS:
        require(0 < violations <= seeds, 'invalid reported seed counts')
        rows.append({'task': 'T-002', 'shard': shard, 'reported_sha_prefix': sha, 'peer_ok': peers, 'reported_seeds_tested': seeds, 'reported_violations': violations, 'reported_max_ratio': ratio, 'passes_numeric_screen': None, 'evidence_needed': 'Property under test, ratio numerator and denominator, units, violation predicate and a per-case measurement.'})
    keys = {(r['task'], r['shard']) for r in rows}
    require(len(keys) == len(rows) == 8, 'snapshot missing or duplicating an alert')
    return rows


def main():
    control = core_control()
    limit = control['template_weight_limit_wu']
    tests = check_boundaries(limit)
    rows = report_rows(limit)
    result = {'schema': 'sitoshi/community-alert-weight-receipt/1', 'digest_through_turn': 407, 'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(), 'core_control': control, 'classifier_boundary_cases_passed': tests, 'strict_work_ratio_threshold': str(WORK_LIMIT), 'rows': rows, 't005_rows_passing_numeric_screen': sum(r['passes_numeric_screen'] is True for r in rows), 't002_rows_awaiting_metric_definition': sum(r['passes_numeric_screen'] is None for r in rows), 'scope': 'Numeric screening of quoted summaries. T-005 comparisons assume block_wu denotes serialized BIP141 weight and normalized_work_ratio uses the council reference denominator. The fresh Core block checks the weight units. Shard artifacts, denominators, proposed consensus charges and release eligibility remain unverified.'}
    payload = (json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    DATASET.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=DATASET.parent, delete=False) as stream:
        pending = Path(stream.name)
        try:
            stream.write(payload)
            stream.flush()
            os.fsync(stream.fileno())
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    try:
        require(json.loads(pending.read_bytes()) == result, 'dataset round trip failed')
        os.replace(pending, DATASET)
    finally:
        pending.unlink(missing_ok=True)
    print(json.dumps({'dataset': str(DATASET.relative_to(ROOT)), 'dataset_sha256': hashlib.sha256(payload).hexdigest(), 'core_control': control, 't005_rows_passing_numeric_screen': result['t005_rows_passing_numeric_screen'], 't002_rows_awaiting_metric_definition': result['t002_rows_awaiting_metric_definition'], 'classifier_boundary_cases_passed': tests}, sort_keys=True))


if __name__ == '__main__':
    main()
