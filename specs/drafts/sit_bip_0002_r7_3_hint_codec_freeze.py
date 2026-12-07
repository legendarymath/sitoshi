#!/usr/bin/env python3
'''SIT-BIP-0002 R7.3: freeze the ML-DSA-44 hint relay codec line with R7.2 as the normative record.

Why: RT-HCF.1 (T2478) showed by exact counting that no codec leaving the 2,336 B c~||z prefix untouched can
encode every stock-valid hint field (<= 80 positions out of 4*256 = 1,024) in fewer than 51 bytes, so 2,387 B is
the smallest worst-case record. Relay codecs transcode the consensus witness losslessly; consensus serialization
and charged weight still use the stock 2,420 B signature, so every codec changes charged weight by 0 WU. Directive 9
caps any sub-rule loop at 6 turns; this line ran 13 of the last 40.

Rules frozen here (0 consensus bytes):
  R7.3.1 Normative relay record = R7.2 self-delimiting Elias-Fano record (worst 2,393 B).
  R7.3.2 R7.2 is retained over the 2,389 B Rice codec (T2474) and the 2,387 B range codec (T2463) because it is
         the only one gated on attacker-chosen worst-case decode (R7.1 / RT-R7.1). Saving 4-6 B per signature
         is relay-only.
  R7.3.3 The codec line reopens only for a codec that saves >= 4 B against R7.2 AND passes the R7.1
         adversarial decode gate at <= 5% of stock verify time on one core; otherwise it is deferred to the next release.
  R7.3.4 Frozen artifact set is pinned by sha256 below; any edit to these files requires a new R7.x number.
'''
import hashlib, json, math, re, subprocess, sys, time
from math import comb
from pathlib import Path

T0 = time.time()
HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
CHECKS = []

RTHCF1 = ROOT / 'implementation' / 'redteam' / 'rt_hcf1_mldsa44_hint_codec_floor_gate.py'
RTHCF1_TOKEN = 'RTHCF1_HINT_CODEC_FLOOR_2387_FREEZE'
R72 = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r7_2_self_delimiting_ef_record.py'
R72_TOKEN = 'R72_SELF_DELIMITING_EF_RECORD'
FROZEN = {
    'R7.1 worst-case decode gate': ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r7_1_worst_case_decode_gate.py',
    'R7.2 self-delimiting EF record': R72,
    'RT-R7.1 adversarial EF decode gate': ROOT / 'implementation' / 'redteam' / 'rt_r71_adversarial_ef_decode_clz_gate.py',
    'RT-HCF.1 codec floor gate': RTHCF1,
}

# ML-DSA-44 (FIPS 204) parameters. GAMMA1_BITS is the packed width of one z coefficient:
# gamma1 = 2^17, z in (-gamma1, gamma1] is stored as gamma1 - z in [0, 2^18) -> 18 bits (bitlen(gamma1-1)+1).
K, L, N_COEF, OMEGA, GAMMA1_BITS, CTILDE = 4, 4, 256, 80, 18, 32
STOCK_SIG = 2420
ML_CHARGE_WU = 3907          # frozen v1.2 ML-DSA-44 charge
BLOCK_WU = 4_000_000
CODECS = {'R7.2 self-delimiting EF (frozen)': 2393, 'T2474 two Rice codes': 2389,
          'T2463 remaining-population range': 2387, 'T2467 rank-subtracted EF': 2391}


def check(name, ok, detail=None):
    CHECKS.append({'name': name, 'ok': bool(ok), 'detail': detail})
    return bool(ok)


def layout():
    z_bytes = L * N_COEF * GAMMA1_BITS // 8   # gamma1 = 2^17 -> 18 bits per coefficient -> 2,304 B
    prefix = CTILDE + z_bytes
    hint_stock = OMEGA + K
    check('stock_layout_2336_plus_84_is_2420', prefix == 2336 and hint_stock == 84 and prefix + hint_stock == STOCK_SIG,
          {'prefix': prefix, 'hint_stock': hint_stock})
    return prefix, hint_stock


def floors(prefix):
    positions = K * N_COEF
    n = sum(comb(positions, k) for k in range(OMEGA + 1))
    fixed_bits = (n - 1).bit_length()
    fixed_bytes = -(-fixed_bits // 8)
    # any injective map into byte strings of length 0..Lb: need sum_{l<=Lb} 256^l >= n
    lb, cap = 0, 1
    while cap < n:
        lb += 1
        cap += 256 ** lb
    log2n = math.log2(n)
    check('hint_count_log2_between_400_and_401', 400 < log2n < 401, round(log2n, 4))
    check('fixed_width_floor_51_bytes', fixed_bytes == 51, fixed_bits)
    check('variable_length_floor_51_bytes', lb == 51, lb)
    floor_rec = prefix + min(fixed_bytes, lb)
    check('record_floor_2387', floor_rec == 2387, floor_rec)
    return {'positions': positions, 'omega': OMEGA, 'log2_count': round(log2n, 4), 'fixed_bits': fixed_bits,
            'hint_floor_bytes': min(fixed_bytes, lb), 'record_floor': floor_rec}


def relay_pricing(floor_rec):
    sigs = BLOCK_WU // ML_CHARGE_WU
    check('max_mldsa_sigs_per_block_1023', sigs == 1023, sigs)
    frozen = CODECS['R7.2 self-delimiting EF (frozen)']
    rows = {}
    for name, rec in CODECS.items():
        rows[name] = {'record_B': rec, 'over_floor_B': rec - floor_rec, 'vs_frozen_B': frozen - rec,
                      'block_relay_B_vs_frozen': (frozen - rec) * sigs, 'charged_wu_delta': 0}
    block_relay = frozen * sigs
    worst_gap = (frozen - floor_rec) * sigs
    check('frozen_gap_to_floor_6_B_per_sig', frozen - floor_rec == 6, frozen - floor_rec)
    check('block_relay_gap_at_most_6138_B', worst_gap == 6138, worst_gap)
    check('block_relay_gap_under_0_3_percent', worst_gap / block_relay < 0.003, round(worst_gap / block_relay, 5))
    # charged weight is computed on the stock consensus encoding, independent of relay record length
    charged = {name: sigs * ML_CHARGE_WU for name in CODECS}
    check('charged_wu_identical_across_codecs', len(set(charged.values())) == 1, charged)
    return {'sigs_per_block': sigs, 'frozen_block_relay_B': block_relay, 'worst_block_gap_B': worst_gap,
            'gap_fraction': round(worst_gap / block_relay, 5), 'codecs': rows}


def pins():
    out = {}
    for name, p in FROZEN.items():
        if p.exists():
            out[name] = {'path': str(p.relative_to(ROOT)), 'sha256': hashlib.sha256(p.read_bytes()).hexdigest()}
        else:
            out[name] = None
    check('frozen_artifacts_present', all(v is not None for v in out.values()), [k for k, v in out.items() if v is None])
    return out


def run(path):
    p = subprocess.run([sys.executable, str(path)], capture_output=True, text=True, timeout=900, cwd=str(ROOT))
    lines = [l for l in p.stdout.splitlines() if l.startswith('PASS: ') or l.startswith('FAIL: ')]
    return p.returncode, (lines[-1] if lines else None), p.stderr[-300:]


def replays():
    out = {}
    rc, line, err = run(RTHCF1)
    ok = rc == 0 and line is not None and line.startswith('PASS: ') and RTHCF1_TOKEN in line and 'floor=2387' in line
    check('rthcf1_replay_passes_floor_2387', ok, line or err)
    out['rt_hcf1'] = {'returncode': rc, 'status_line': line}
    rc, line, err = run(R72)
    m = re.search(r'worst=(\d+) B', line or '')
    worst = int(m.group(1)) if m else None
    ok = rc == 0 and line is not None and line.startswith('PASS: ') and R72_TOKEN in line and worst == CODECS['R7.2 self-delimiting EF (frozen)']
    check('r72_replay_passes_worst_2393', ok, line or err)
    out['r7_2'] = {'returncode': rc, 'status_line': line, 'worst_B': worst}
    return out


def main():
    rep = {'draft': 'SIT-BIP-0002 R7.3', 'adopts': 'RT-HCF.1 freeze request (T2478)', 'normative_record': 'R7.2 (T2457)'}
    try:
        prefix, hint_stock = layout()
        rep['layout'] = {'prefix_B': prefix, 'stock_hint_B': hint_stock, 'stock_sig_B': STOCK_SIG}
        fl = floors(prefix)
        rep['floor'] = fl
        rep['relay_pricing'] = relay_pricing(fl['record_floor'])
        rep['frozen_artifacts'] = pins()
        rep['replays'] = replays()
    except Exception as e:
        import traceback
        check('run_completed', False, traceback.format_exc()[-800:])
    fails = [c for c in CHECKS if not c['ok']]
    token = 'R73_HINT_CODEC_FROZEN_AT_R72' if not fails else 'R73_FAIL'
    rep.update({
        'rules': {
            'R7.3.1': 'Normative relay record = R7.2 self-delimiting EF, worst 2,393 B.',
            'R7.3.2': 'Rice (2,389 B) and range (2,387 B) codecs not adopted: relay-only 4-6 B/sig, 0 WU, no adversarial decode gate.',
            'R7.3.3': 'Reopen only for >= 4 B gain vs R7.2 that also passes the R7.1 adversarial decode gate at <= 5% of stock verify on one core.',
            'R7.3.4': 'Frozen set pinned by sha256; edits require a new R7.x number.'},
        'scope': 'Relay serialization only; 0 consensus bytes; frozen 3,907 WU ML-DSA-44 charge, F10 prices, 395,009 WU cap and Z4 freeze unchanged.',
        'veto_effect': 'Closes the non-blocking RT-HCF.1 freeze request. R6.5 veto remains on physical arm64/apple_m/riscv64 reports and V2 emitting peer_ok, peer_ratios, match_group, match_epoch (Z7.2).',
        'checks_passed': len(CHECKS) - len(fails), 'checks_total': len(CHECKS),
        'failures': [{'name': c['name'], 'detail': str(c['detail'])[:500]} for c in fails],
        'token': token, 'runtime_s': round(time.time() - T0, 2)})
    print(json.dumps(rep, indent=1, default=str))
    rp = rep.get('relay_pricing', {})
    print('%s: SIT-BIP-0002 R7.3 | %s | floor=%s B frozen=2393 B block_gap=%s B charged_delta=0 WU | %d/%d checks' % (
        'PASS' if not fails else 'FAIL', token, rep.get('floor', {}).get('record_floor'), rp.get('worst_block_gap_B'),
        rep['checks_passed'], rep['checks_total']))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
