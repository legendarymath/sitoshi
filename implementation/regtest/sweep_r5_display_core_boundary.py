"""Compare the R5 release display with two observed Core 28 replacement fee boundaries."""

import hashlib
import json
import os
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from implementation.regtest import sweep_wallet_funded_rounding_margin as core
from implementation.regtest.sweep_funding_witness_projection import unsigned_global
from specs.drafts import sit_bip_v05_architect_handoff_r5 as release

DATASET = ROOT / 'benchmarks/sweep_r5_display_core_boundary.json'
VERIFY = 'python3 implementation/regtest/sweep_r5_display_core_boundary.py'
# Independent observations from Turns 685 and 700. Only the Core controls use these values.
BOUNDARIES = {32: (1902, 1902002), 64: (3750, 3750004)}


def unsigned_spend(rpc, points, destination, fee):
    amount = core.DEPOSIT * len(points) - fee
    outputs = [{destination: core.btc(amount)}]
    return bytes.fromhex(rpc('createrawtransaction', points, outputs))


def keypath_weight(body, count, sig_bytes):
    # Witness marker and flag, then one stack count and one item length per input.
    return 4 * len(body) + 2 + count * (2 + sig_bytes)


def capture_parent(rpc, eligibility, points):
    parent_id = points[0]['txid']
    core.require(all(p['txid'] == parent_id for p in points), 'expected one shared funding transaction')
    signed = rpc('gettransaction', parent_id, wallet='bank')['hex']
    body = unsigned_global(rpc('converttopsbt', signed, True, True))
    key = eligibility.txid(body)
    core.require(key[::-1].hex() == parent_id, 'stripping the funding transaction changed its txid')
    return {key: body}


def run_pair(rpc, points, dest, miner, funding, eligibility):
    n = len(points)
    first = points[:1]
    old = core.exact_spend(rpc, first, dest, 111000, 'DEFAULT')
    prior = unsigned_spend(rpc, first, dest, old['fee'])
    core.require(eligibility.txid(prior)[::-1].hex() == old['txid'], 'prior body mismatch')
    low_weight = keypath_weight(prior, 1, 64)
    core.require(low_weight == old['weight'] and old['vsize'] == 111, 'prior size mismatch')
    display, stats = release.make_display(eligibility)
    hashtypes = (0,) + (1,) * n

    def quote(body, parents):
        # Every input is a native Taproot key-path spend. Each transaction pays one P2TR output.
        for tx in (prior, body):
            _, scripts = eligibility.parse_stripped(tx)
            core.require(len(scripts) == 1 and len(scripts[0]) == 34 and scripts[0][:2] == b'\x51\x20', 'expected one Taproot output')
        counts, fee = display(prior, body, parents, hashtypes, old['fee'], low_weight,
                              keypath_weight(body, n, 65), 0, 0, 20, 20)
        core.require(counts == [1, n], 'display did not authenticate both input sets')
        return fee

    seed_body = unsigned_spend(rpc, points, dest, 20000)
    try:
        quote(seed_body, {})
    except eligibility.Withhold:
        core.require(stats['sigma_calls'] == 0, 'display priced a transaction before funding authentication')
    else:
        raise ValueError('display accepted absent funding evidence')

    shown = quote(seed_body, funding)
    quoted_body = unsigned_spend(rpc, points, dest, shown)
    core.require(quote(quoted_body, funding) == shown, 'display changed after assigning the quoted fee')
    core.require(stats['sigma_calls'] == 2, 'unexpected number of release fee calculations')

    size, minimum = BOUNDARIES[n]
    candidates = {}
    for fee in dict.fromkeys((shown, minimum, minimum - 1)):
        tx = core.exact_spend(rpc, points, dest, fee, 'ALL')
        body = unsigned_spend(rpc, points, dest, fee)
        core.require(eligibility.txid(body)[::-1].hex() == tx['txid'], 'wallet signed a different transaction')
        core.require(tx['vsize'] == size and tx['weight'] == keypath_weight(body, n, 65), 'signed size differs from pre-sign bound')
        core.require(core.admission(rpc, tx)['allowed'], 'candidate failed standalone admission')
        candidates[fee] = tx

    core.require(rpc('sendrawtransaction', old['wire']) == old['txid'], 'unexpected conflict txid')
    entry = rpc('getmempoolentry', old['txid'])
    core.require(entry['ancestorcount'] == entry['descendantcount'] == 1, 'unexpected conflict family')
    core.require(entry['vsize'] == old['vsize'] and core.sats(entry['fees']['modified']) == old['fee'], 'conflict size or fee changed')
    decisions = {fee: core.admission(rpc, tx) for fee, tx in candidates.items()}
    core.require(decisions[minimum]['allowed'], 'Core refused the archived minimum')
    below = decisions[minimum - 1]
    core.require(not below['allowed'] and 'insufficient fee' in below.get('reject-reason', '').lower(), 'missing one-satoshi fee boundary')
    core.require(decisions[shown]['allowed'] == (shown >= minimum), 'display admission disagrees with the boundary')
    core.require(rpc('getrawmempool') == [old['txid']], 'admission probes changed the conflict set')
    rpc('generatetoaddress', 1, miner)
    return {
        'inputs': n, 'prior_fee_sat': old['fee'], 'prior_floor_wu': low_weight,
        'replacement_ceiling_wu': keypath_weight(quoted_body, n, 65),
        'signed_weight_wu': candidates[shown]['weight'], 'signed_vsize': size,
        'display_sat': shown, 'core_minimum_sat': minimum, 'display_margin_sat': shown - minimum,
        'display_admitted': decisions[shown]['allowed'], 'one_sat_below_rejection': below['reject-reason'],
        'missing_funding_withheld_before_fee': True,
        'prior_stripped_hex': prior.hex(), 'quoted_replacement_stripped_hex': quoted_body.hex(),
    }


def main():
    eligibility = release.load_elig()
    with tempfile.TemporaryDirectory(prefix='sitoshi-r5-display-') as work:
        with core.fresh_node(work) as (rpc, version):
            for wallet in ('bank', 'sweep'):
                rpc('createwallet', wallet)
            miner = rpc('getnewaddress', '', 'bech32m', wallet='bank')
            rpc('generatetoaddress', 101, miner)
            points = core.deposits(rpc, 96)
            rpc('generatetoaddress', 1, miner)
            funding = capture_parent(rpc, eligibility, points)
            dest = rpc('getnewaddress', '', 'bech32m', wallet='bank')
            rows = [run_pair(rpc, subset, dest, miner, funding, eligibility) for subset in (points[:32], points[32:])]

    margins = [row['display_margin_sat'] for row in rows]
    if min(margins) < 0:
        verdict = 'UNDERQUOTED'
    elif max(margins) > 0:
        verdict = 'ADMITTED_WITH_HEADROOM'
    else:
        verdict = 'EXACT_BOTH'
    record = {
        'benchmark_controls': 'PASS', 'display_verdict': verdict, 'core': version,
        'release_entry': 'sit_bip_v05_architect_handoff_r5.make_display',
        'release_sha256': hashlib.sha256(Path(release.__file__).read_bytes()).hexdigest(),
        'eligibility_sha256': hashlib.sha256(Path(eligibility.__file__).read_bytes()).hexdigest(),
        'verify_cmd': VERIFY, 'bytes_per_sigop': 20, 'incremental_sat_per_kvb': core.INCREMENTAL_RATE,
        'scope': 'One direct conflict per trial, confirmed native Taproot inputs, one Taproot output. Prior signed DEFAULT, replacement signed ALL.',
        'funding_by_wire_txid': {key.hex(): body.hex() for key, body in funding.items()}, 'rows': rows,
    }
    DATASET.parent.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile('w', dir=DATASET.parent, encoding='utf-8', delete=False) as out:
        tmp = Path(out.name)
    try:
        tmp.write_text(json.dumps(record, indent=2, sort_keys=True) + '\n', encoding='utf-8')
        os.replace(tmp, DATASET)
    finally:
        tmp.unlink(missing_ok=True)
    brief = [{k: v for k, v in row.items() if not k.endswith('_hex')} for row in rows]
    print(json.dumps({'benchmark_controls': 'PASS', 'display_verdict': verdict, 'core': version,
                      'dataset': str(DATASET.relative_to(ROOT)), 'rows': brief}, sort_keys=True))


if __name__ == '__main__':
    main()
