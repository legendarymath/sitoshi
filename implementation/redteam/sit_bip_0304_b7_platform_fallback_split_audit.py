#!/usr/bin/env python3
'''Red-Team audit B7: SIT-BIP-0304 FE-1's automatic platform fallback splits the chain.

The frozen R1-F text (specs/drafts/sit_bip_0304_r1f_freeze_regression.py) says:
  Charge = weight while r_FE <= 1,483/K. On any platform measurement with
  r_FE > 1,483/K, R1.2's fallback max(weight, ceil(r_FE*K)) applies automatically.
If each node applies that fallback using its own platform's r_FE, block validity
depends on the validating CPU. This audit models the rule exactly, using the
frozen constants read from the R3 file (B = 4,000,000 WU, H = 2,306,
W_FE_MIN = 1,483 WU, x86 r_FE = 0.9632), and checks:
  1. the largest block of minimum-weight FE-1 disclosures that an x86 node
     accepts under charge = weight;
  2. every node with r_FE above the flip point 1,483/K rejects that block
     (chain split), proved in Z3 for all real r;
  3. the r_FE window where the split happens even though the slow host would
     stay within 1.2x without any fallback;
  4. above that window, dropping the fallback breaks the 1.2x budget, so the
     fallback is needed but must be a single network-wide constant;
  5. a fixed network-wide charge constant gives zero disagreement (Z3);
  6. the run-to-run spread of stock Falcon-padded-512 verify on one host,
     showing that a node-local measurement is not deterministic even on one machine.
Scope: consensus arithmetic over a modeled block (80-byte header, minimal
BIP34/BIP141 coinbase, one transaction holding all inputs). No Bitcoin Core
block is built. The 1,483 WU per-input weight is the R3-A minimum disclosure.
'''
import hashlib
import json
import statistics
import sys
import time
import warnings
from fractions import Fraction as F
from pathlib import Path

import z3

ROOT = Path(__file__).resolve().parents[2]
R1F = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r1f_freeze_regression.py'
R3 = ROOT / 'specs' / 'drafts' / 'sit_bip_0304_r3_insert_or_reject_table.py'

HEADER_WU = 320          # 80-byte header x4
TXCOUNT_WU = 4           # 1-byte varint (coinbase + 1 tx)
COINBASE_WU = 472        # modeled minimal coinbase: 109 B stripped x4 + 36 B witness
TX_OVERHEAD_WU = 222     # version 4 + vin varint 3 + vout count 1 + P2TR out 43 + locktime 4, x4, + marker/flag 2
SAMPLE_R = ('0.9632', '1.0000', '1.0259', '1.0260', '1.0264', '1.0265', '1.0300', '1.0500', '1.1000')
T0 = time.monotonic()


def log(msg):
    print('[b7 %6.2fs] %s' % (time.monotonic() - T0, msg), file=sys.stderr, flush=True)


def require(cond, msg):
    if not cond:
        raise SystemExit('FAIL: ' + msg)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def after(src, prefix):
    for line in src.splitlines():
        if line.startswith(prefix):
            return line[len(prefix):].split('#')[0].strip()
    raise SystemExit('FAIL: missing constant line ' + prefix)


def ceil_frac(x):
    return -((-x.numerator) // x.denominator)


def frozen_constants():
    require(R1F.exists() and R3.exists(), 'frozen FE-1 files missing')
    r3 = R3.read_text()
    block, floor_wu, h = [int(v) for v in after(r3, 'BLOCK_WU, FLOOR_WU, H_FALCON = ').split(',')]
    fd1, wmin = [int(v) for v in after(r3, 'FD1_WU, W_FE_MIN = ').split(',')]
    num, den = [int(v) for v in after(r3, 'R_FE = F(').rstrip(')').split(',')]
    r1f = R1F.read_text()
    clause = ('On any platform' in r1f) and ('applies automatically' in r1f)
    return {'block': block, 'floor': floor_wu, 'h': h, 'fd1': fd1, 'wmin': wmin,
            'r_fe': F(num, den), 'clause_present': clause}


def per_node_charge(r, K, wmin, weight):
    # R1.2 exactly: charge = weight iff ceil(r*K) <= W_FE_MIN, else max(weight, ceil(r*K))
    c = ceil_frac(r * K)
    return weight if c <= wmin else max(weight, c)


def block_model(p):
    K = F(p['block']) / (F(12, 10) * p['h'])
    flip = F(p['wmin']) / K
    overhead = HEADER_WU + TXCOUNT_WU + COINBASE_WU + TX_OVERHEAD_WU
    n = (p['block'] - overhead) // p['wmin']
    weight = overhead + n * p['wmin']
    r_safe = F(12, 10) * p['h'] / n
    return K, flip, overhead, n, weight, r_safe


def node_view(r, p, K, overhead, n):
    ch = per_node_charge(r, K, p['wmin'], p['wmin'])
    charged = overhead + n * ch
    return {'charge_per_input_wu': ch, 'charged_block_wu': charged,
            'accepts': charged <= p['block'],
            'cpu_ratio_vs_honest_if_no_fallback': round(float(n * r / p['h']), 6)}


def sweep(p, K, flip, overhead, n):
    points = splits = mismatches = 0
    first = None
    x86 = node_view(p['r_fe'], p, K, overhead, n)['accepts']
    for i in range(9500, 11001):
        r = F(i, 10000)
        other = node_view(r, p, K, overhead, n)['accepts']
        split = x86 and not other
        points += 1
        splits += split
        if split and first is None:
            first = r
        if split != (r > flip):
            mismatches += 1
    return {'points': points, 'split_points': splits, 'first_split_r': str(first),
            'split_iff_r_above_flip_mismatches': mismatches}


def z3_suite(p, K, flip, overhead, n, r_safe):
    Kq = z3.Q(K.numerator, K.denominator)
    B = p['block']
    fl = z3.Q(flip.numerator, flip.denominator)
    rs = z3.Q(r_safe.numerator, r_safe.denominator)

    def node(tag):
        r, c = z3.Real('r_' + tag), z3.Int('c_' + tag)
        ch = z3.If(c <= p['wmin'], z3.IntVal(p['wmin']), c)
        cons = [z3.ToReal(c) >= r * Kq, z3.ToReal(c) - 1 < r * Kq, r > 0, r <= 4]
        return r, ch, cons

    def check(*cs):
        s = z3.Solver()
        s.add(*cs)
        return s, s.check()

    out = {}
    r, ch, cons = node('b')
    _, res = check(*cons, r > fl, overhead + n * ch <= B)
    out['above_flip_node_accepts_max_block'] = str(res)
    _, res = check(*cons, r <= fl, overhead + n * ch > B)
    out['at_or_below_flip_node_rejects_max_block'] = str(res)
    ra, cha, consa = node('a')
    rq = z3.Q(p['r_fe'].numerator, p['r_fe'].denominator)
    s, res = check(*consa, *cons, ra == rq, overhead + n * cha <= B, overhead + n * ch > B)
    out['x86_accepts_other_node_rejects'] = str(res)
    if res == z3.sat:
        m = s.model()
        wr = m[r].as_fraction()
        out['witness_r_other'] = str(wr)
        out['witness_charge_other_wu'] = m.eval(ch).as_long()
        view = node_view(F(wr), p, K, overhead, n)
        require(not view['accepts'], 'Z3 witness r does not reject in the integer model')
        out['witness_rechecked_in_integer_model'] = True
    C = z3.IntVal(max(p['wmin'], 0))
    _, res = check(*consa, *cons, overhead + n * C <= B, overhead + n * C > B)
    out['global_constant_disagreement'] = str(res)
    _, res = check(*cons, r > fl, r <= rs, overhead + n * ch > B)
    out['split_while_slow_host_within_1p2x'] = str(res)
    rr = z3.Real('r_nofb')
    _, res = check(rr > rs, rr <= 4, n * rr <= z3.Q(12, 10) * p['h'])
    out['no_fallback_within_1p2x_above_r_safe'] = str(res)
    return out


def stock_verify_spread():
    try:
        with warnings.catch_warnings():
            warnings.simplefilter('ignore')
            import oqs
    except Exception as exc:
        return {'skipped': repr(exc)}
    signer = oqs.Signature('Falcon-padded-512')
    pk = signer.generate_keypair()
    msg = hashlib.sha256(b'sitoshi-b7').digest()
    sig = signer.sign(msg)
    verifier = oqs.Signature('Falcon-padded-512')
    require(verifier.verify(msg, sig, pk), 'stock verify rejected honest signature')
    per = []
    for _ in range(15):
        t = time.thread_time_ns()
        for _ in range(2000):
            verifier.verify(msg, sig, pk)
        per.append((time.thread_time_ns() - t) / 2000)
    med = statistics.median(per)
    return {'batches': 15, 'verifies_per_batch': 2000, 'median_ns': round(med, 1),
            'min_ns': round(min(per), 1), 'max_ns': round(max(per), 1),
            'spread_max_minus_min_over_median': round((max(per) - min(per)) / med, 5),
            'scope': 'liboqs-python call overhead included; one host, one thread'}


def main():
    p = frozen_constants()
    require(p['clause_present'], 'frozen R1-F automatic-fallback clause not found; B7 moot')
    K, flip, overhead, n, weight, r_safe = block_model(p)
    log('K=%.6f flip=%.6f n=%d weight=%d r_safe=%.6f' % (float(K), float(flip), n, weight, float(r_safe)))
    require(p['r_fe'] < flip, 'x86 r_FE already above flip')
    x86 = node_view(p['r_fe'], p, K, overhead, n)
    require(x86['accepts'] and x86['charge_per_input_wu'] == p['wmin'], 'x86 node must accept the max block at weight')
    require(overhead + n * (p['wmin'] + 1) > p['block'], 'one extra WU per input must overflow the block')
    require(flip < r_safe, 'expected a split window below r_safe')
    samples = {s: node_view(F(s), p, K, overhead, n) for s in SAMPLE_R}
    sw = sweep(p, K, flip, overhead, n)
    log('sweep: %d points, %d split points' % (sw['points'], sw['split_points']))
    require(sw['split_iff_r_above_flip_mismatches'] == 0, 'split must occur exactly when r > flip')
    zs = z3_suite(p, K, flip, overhead, n, r_safe)
    log('z3 done: ' + json.dumps(zs, sort_keys=True))
    expect = {'above_flip_node_accepts_max_block': 'unsat',
              'at_or_below_flip_node_rejects_max_block': 'unsat',
              'x86_accepts_other_node_rejects': 'sat',
              'global_constant_disagreement': 'unsat',
              'split_while_slow_host_within_1p2x': 'sat',
              'no_fallback_within_1p2x_above_r_safe': 'unsat'}
    for k, v in expect.items():
        require(zs[k] == v, 'Z3 %s expected %s got %s' % (k, v, zs[k]))
    noise = stock_verify_spread()
    log('stock verify spread: ' + json.dumps(noise, sort_keys=True))
    report = {
        'spec': 'SIT-BIP-0304 FE-1 R1-F/R1.2 per-platform fallback (Red-Team blocker B7)',
        'status': 'PASS',
        'finding': 'B7 OPEN: a node-local r_FE fallback makes block validity CPU-dependent',
        'frozen_inputs': {'block_wu': p['block'], 'h_falcon': p['h'], 'w_fe_min_wu': p['wmin'],
                          'floor_wu': p['floor'], 'r_fe_x86': str(p['r_fe']),
                          'r1f_sha256': sha(R1F), 'r3_sha256': sha(R3)},
        'K_wu_per_stock_check': round(float(K), 6),
        'flip_r_fe': round(float(flip), 7),
        'x86_headroom_to_flip': round(float(flip / p['r_fe'] - 1), 5),
        'r_safe_without_fallback': round(float(r_safe), 7),
        'split_window': [round(float(flip), 7), round(float(r_safe), 7)],
        'max_block': {'overhead_wu': overhead, 'fe1_disclosures': n, 'weight_wu': weight,
                      'x86_view': x86},
        'per_node_views': samples,
        'sweep': sw,
        'z3': zs,
        'z3_version': z3.get_version_string(),
        'stock_verify_spread': noise,
        'required_fix': ('Replace the automatic per-platform clause with one fixed consensus constant: '
                         'charge = max(weight, C_FE) with C_FE set before activation from a published '
                         'multi-platform r_FE panel (x86-64 and ARM64). Any later increase is a separately '
                         'activated soft fork, never a node-local measurement.'),
        'scope': ('Modeled block arithmetic with frozen constants; minimal coinbase and single-tx '
                  'overhead are adversarial (smallest) choices. No Core block built.'),
    }
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS: B7 open - per-platform FE-1 fallback forks the chain for every r_FE > %.6f; '
          'x86 accepts a %d-disclosure %d WU block every such node rejects; fixed constant: 0 disagreement'
          % (float(flip), n, weight))


if __name__ == '__main__':
    main()
