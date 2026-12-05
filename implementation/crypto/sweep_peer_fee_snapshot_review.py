"""Review a SIT-BIP-0102 wallet fee against one Core peer's sampled rates.

The caller supplies the frozen signer's quote, the authenticated prior fee and
replacement policy vsize for the same declared bytes-per-sigop setting. Scope
is one descendant-free conflict. The caller supplies its own RPC peer identity
and that peer's configured bytes-per-sigop value separately from getmempoolinfo.
The result describes a snapshot. It grants no signing or broadcast authority.
"""

import json
from decimal import Decimal
from fractions import Fraction
from itertools import product


MAX_MONEY = 21_000_000 * 100_000_000
RATE_FIELDS = ('incrementalrelayfee', 'minrelaytxfee', 'mempoolminfee')


def integer(name, value, minimum=0, maximum=None):
    if type(value) is not int or value < minimum or (maximum is not None and value > maximum):
        raise ValueError(f'invalid {name}')
    return value


def rate_in_sat_per_kvb(value):
    # Core reports BTC/kvB. Preserve the JSON number through conversion.
    if type(value) not in (Decimal, int):
        raise ValueError('expected a Core JSON number')
    amount = Decimal(value)
    if not amount.is_finite() or amount < 0 or amount > 21_000_000:
        raise ValueError('invalid RPC fee rate')
    if amount.as_tuple().exponent < -8:
        raise ValueError('fee rate exceeds Core monetary precision')
    numerator, denominator = amount.as_integer_ratio()
    rate, remainder = divmod(numerator * 100_000_000, denominator)
    if remainder:
        raise ValueError('fractional sat/kvB')
    return rate


def read_rates(rpc_body):
    info = json.loads(rpc_body, parse_float=Decimal)
    if not isinstance(info, dict) or any(field not in info for field in RATE_FIELDS):
        raise ValueError('incomplete getmempoolinfo result')
    return {field: rate_in_sat_per_kvb(info[field]) for field in RATE_FIELDS}


def fee_at_rate(rate, vsize):
    return (rate * vsize + 999) // 1000


def review(*, peer, signer_beta, peer_beta, rpc_body, prior_fee, vsize, frozen_quote, approved_fee):
    if not isinstance(peer, str) or not peer.strip():
        raise ValueError('missing peer identity')
    for name, value in [('prior fee', prior_fee), ('frozen quote', frozen_quote), ('approved fee', approved_fee)]:
        integer(name, value, maximum=MAX_MONEY)
    integer('replacement policy vsize', vsize, minimum=1)
    integer('signer bytes per sigop', signer_beta)
    integer('peer bytes per sigop', peer_beta)
    if signer_beta != peer_beta:
        raise ValueError('replacement policy size belongs to a different setting')
    rates = read_rates(rpc_body)
    terms = {
        'frozen_signer_quote': frozen_quote,
        'prior_plus_increment': prior_fee + fee_at_rate(rates['incrementalrelayfee'], vsize),
        'minimum_relay_fee': fee_at_rate(rates['minrelaytxfee'], vsize),
        'sampled_mempool_floor': fee_at_rate(rates['mempoolminfee'], vsize),
    }
    required = max(terms.values())
    shortfall = max(0, required - approved_fee)
    lines = [
        f"Peer {peer}, {peer_beta} bytes/sigop, replacement {vsize} policy vB",
        f"Sampled rates in sat/kvB: incremental {rates['incrementalrelayfee']}, minimum relay {rates['minrelaytxfee']}, mempool minimum {rates['mempoolminfee']}",
        f'Approved {approved_fee} sat. Wallet fee estimate for this snapshot {required} sat.',
        f'Short by {shortfall} sat. Review a new fee before signing.' if shortfall else 'Approved fee covers these sampled fee checks.',
    ]
    return {'status': 'NEW_FEE_REVIEW_REQUIRED' if shortfall else 'COVERS_SAMPLED_FEES',
            'approved_fee_sat': approved_fee, 'estimated_fee_sat': required,
            'shortfall_sat': shortfall, 'terms_sat': terms,
            'limiting_terms': [name for name, fee in terms.items() if fee == required],
            'wallet_lines': lines}


def rpc_fixture(incremental, minimum, mempool):
    # Encode native JSON numbers with the same monetary precision as Core.
    def btc(rate):
        return f'{rate // 100_000_000}.{rate % 100_000_000:08d}'
    return '{' + ','.join(f'"{field}":{btc(rate)}' for field, rate in zip(RATE_FIELDS, (incremental, minimum, mempool))) + '}'


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def run():
    # Transcribed Core observations. No fresh node admission is claimed here.
    base = dict(peer='Core 28 fixture', signer_beta=20, peer_beta=20,
                prior_fee=2000, vsize=111, frozen_quote=2111, approved_fee=2111)
    rows = []
    for rate, observed_minimum in [(100, 2012), (1000, 2111), (1001, 2112), (1500, 2167), (3000, 2333)]:
        result = review(**base, rpc_body=rpc_fixture(rate, 3000, 3000))
        check(result['terms_sat']['prior_plus_increment'] == observed_minimum, 'Turn 715 increment')
        check(result['shortfall_sat'] == max(0, observed_minimum - 2111), 'Turn 715 shortfall')
        check(result['approved_fee_sat'] == 2111, 'review changed approved amount')
        check(f'incremental {rate},' in result['wallet_lines'][1], 'increment ceiling absent on screen')
        rows.append({'turn': 715, 'sampled_increment': rate, 'observed_core_minimum': observed_minimum, 'review': result})

    # Turn 716's 169 vB original at 4,603 sat/kvB uniquely gives 778 sat.
    # The growing case uses the 399 vB fixture implied by its 1,995 sat floor at 5 sat/vB.
    check(778 * 1000 // 169 == 4603, 'original fee reconstruction')
    congested = rpc_fixture(1000, 1000, 5000)
    for size, quoted, observed in [(169, 947, 947), (399, 1837, 1995)]:
        args = dict(base, vsize=size, prior_fee=778, frozen_quote=quoted, approved_fee=quoted, rpc_body=congested)
        result = review(**args)
        check(result['estimated_fee_sat'] == observed and result['shortfall_sat'] == observed - quoted, 'Turn 716 fee boundary')
        check('mempool minimum 5000' in result['wallet_lines'][1], 'mempool floor absent on screen')
        if size == 399:
            check(result['limiting_terms'] == ['sampled_mempool_floor'], 'wrong limiting term')
            for approved, expected in [(1994, 'NEW_FEE_REVIEW_REQUIRED'), (1995, 'COVERS_SAMPLED_FEES')]:
                boundary = review(**dict(args, approved_fee=approved))
                check(boundary['status'] == expected and boundary['approved_fee_sat'] == approved, 'user fee boundary')
        rows.append({'turn': 716, 'observed_core_minimum': observed, 'review': result})

    rejected = 0
    good = dict(base, rpc_body=congested)
    for change in [{'peer_beta': 40}, {'peer': ''}, {'rpc_body': '{}'}, {'vsize': 0}, {'vsize': True},
                   {'approved_fee': -1}, {'rpc_body': congested.replace('0.00005000', '0.000050001')},
                   {'rpc_body': congested.replace('0.00005000', 'NaN')}]:
        try:
            review(**dict(good, **change))
        except ValueError:
            rejected += 1
        else:
            raise AssertionError(f'invalid review accepted: {change}')

    # Independent rational check on crossings, including non-whole sat/vB rates.
    crosses = 0
    for rate, size in product((0, 1, 99, 100, 999, 1000, 1001, 1500, 3000, 5000, 5001), range(1, 4097)):
        exact = Fraction(rate * size, 1000)
        billed = fee_at_rate(rate, size)
        check(billed - 1 < exact <= billed, 'rate rounding')
        crosses += 1
    return {'result': 'PASS', 'source': 'Turn 715 and 716 Core 28 observations transcribed as regression fixtures',
            'scope': 'Single peer snapshot. A passing review carries no admission or propagation guarantee.',
            'observations': rows, 'invalid_reviews_refused': rejected, 'integer_rate_checks': crosses}


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True))
