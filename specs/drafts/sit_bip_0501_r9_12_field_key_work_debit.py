#!/usr/bin/env python3
'''SIT-BIP-0501 R9.12: re-price the SR-1H verifier using the measured opening-to-field-key
path (Turn 1768), and restore the 1.2x honest-work bound with the existing R9.1 work debit.

Why: R9.10 charged Turn 1759's opening-to-columns receiver (16.27 ms worst) but not the
128 x 195,590-bit conversion from columns to field keys that the HMAC checker consumes
(Red-Team SR1-F45). Turn 1768 timed opening plus conversion in one native call, with SSE2
medians of 20.409 / 20.445 / 20.435 ms over three payment fixtures. Adding R9.8's
homogenized check bound (7.721 ms at F43 rates) and the transcript hash, one proof costs
more than the 25.146 ms that a 399,580 WU charge buys.

Normative change (0 envelope bytes; the R9.11 wire layout is unchanged):
  R9.12-a  An input that carries an SR1H-P1 envelope is charged D_SR1H = 480,000 WU against
           the 4,000,000 WU block limit. This applies the R9.1 rule W = max(bytes, debit) and
           replaces the 399,580 WU wire cap. At most 8 such inputs fit in a block, leaving
           160,000 WU for the coinbase and other transactions.
  R9.12-b  The per-proof CPU allowance is 1.2 * P * D / 4,000,000, with P = 209.77 ms
           (Turn 1712), which gives 30.207 ms.
  R9.12-c  R9.11's claim that 'the frozen 24.21 ms CPU line holds' is withdrawn.

The budget is synthesized from recorded measurements; only the transcript hash is timed
here. No bitcoind.
'''
import hashlib, json, math, os, statistics, sys, time
from fractions import Fraction as Fr

t0 = time.time()
WU_BLOCK = 4000000
P_MS = Fr(20977, 100)                     # Turn 1712 honest full-block verify time
OLD_W = 399580                            # R9.10/R9.11 charge (wire cap)
D_SR1H = 480000                           # R9.12 charged weight per SR1H-P1 input
ENVELOPE = 393859                         # R9.11 fixed envelope bytes
RESERVE_MS = Fr(1)                        # untimed: XOR key propagation, chi, BIP-341 sighash

ms = lambda ns: Fr(ns) / Fr(10 ** 6)
allow = lambda w: Fr(12, 10) * P_MS * w / WU_BLOCK
CAP_OLD = allow(OLD_W)
ALLOW_NEW = allow(D_SR1H)

# Turn 1768 (Benchmarker): serialized opening -> 195,590 field keys, tau=16, medians in ns
T1768_SSE2_MED_NS = [Fr('20408593.0'), Fr('20444777.5'), Fr('20435242.5')]
T1768_SCALAR_MED_NS = [Fr('26650536.5'), Fr('31838803.0'), Fr('31818457.5')]
# Turn 1759 raw trials (subtree receiver): used only to scale a median to a worst trial
T1759_NS = [16208352, 16234742, 16233580, 16274391, 16196865, 16228112,
            16248773, 16229354, 16220411, 16223195, 16221783, 16232289]
# R9.8 counts at F43 (Turn 1754) homogenized rates; F45 actual-circuit debit as sensitivity
AND_N, CARRY_N = 40960, 58464
CHECKS_MS = ms(AND_N * Fr('11.51') + CARRY_N * Fr('124.0'))
F45_CIRCUIT_MS = Fr('5.488')

fails = []
def check(c, msg):
    if not c:
        fails.append(msg)

# 1. Worst-trial scaling from T1759
srt = sorted(T1759_NS)
med1759 = Fr(srt[5] + srt[6], 2)
ratio = Fr(max(T1759_NS)) / med1759
check(med1759 == 16228733, 'T1759 median mismatch')
prefix_ms = ms(max(T1768_SSE2_MED_NS)) * ratio

# 2. Optional: read the Turn 1768 dataset (structure-tolerant) for diagnostics
def collect(o, key, out):
    if isinstance(o, dict):
        for k, v in o.items():
            collect(v, key + '/' + str(k), out)
    elif isinstance(o, list):
        nums = [x for x in o if isinstance(x, (int, float)) and not isinstance(x, bool)]
        if o and len(nums) == len(o) and 'sse2' in key.lower():
            out.extend(x for x in nums if 1e7 < x < 1e8)
        else:
            for v in o:
                collect(v, key, out)
    return out
ds_path = 'benchmarks/sr1h_serialized_opening_to_field_keys.json'
ds_trials = []
ds_note = 'absent'
if os.path.exists(ds_path):
    try:
        ds_trials = collect(json.load(open(ds_path)), '', [])
        ds_note = 'sse2 trials found: %d' % len(ds_trials)
    except Exception as e:
        ds_note = 'unreadable: ' + type(e).__name__

# 3. Time the transcript hash over the full R9.11 envelope on this host
buf = os.urandom(ENVELOPE)
batch = []
for _ in range(7):
    xs = []
    for _ in range(60):
        a = time.thread_time_ns(); hashlib.sha256(buf).digest(); xs.append(time.thread_time_ns() - a)
    batch.append(statistics.median(xs))
reps = 200
a = time.perf_counter_ns()
for _ in range(reps):
    hashlib.sha256(buf).digest()
transcript_ms = max(ms(int(max(batch))), ms((time.perf_counter_ns() - a) // reps))

# 4. Budget
t_proof = prefix_ms + CHECKS_MS + transcript_ms + RESERVE_MS
t_f45 = prefix_ms + F45_CIRCUIT_MS + transcript_ms + RESERVE_MS
d_min = math.ceil(Fr(WU_BLOCK) * t_proof / (Fr(12, 10) * P_MS))
max_proofs = WU_BLOCK // D_SR1H
room = WU_BLOCK - max_proofs * D_SR1H

check(prefix_ms + CHECKS_MS > CAP_OLD, 'deterministic terms alone do not overrun R9.10 cap (F45 not reproduced)')
check(t_proof > CAP_OLD, 'R9.10 charge not exceeded')
check(d_min <= D_SR1H, 'D_SR1H below required debit %d' % d_min)
check(t_proof <= ALLOW_NEW, 'proof exceeds R9.12 allowance')
check(D_SR1H >= ENVELOPE, 'debit must not be below envelope bytes')
check(max_proofs == 8 and room == 160000, 'block packing mismatch')
CHECKS_OK = abs(CHECKS_MS - Fr('7.7209856')) < Fr(1, 10 ** 6)
check(CHECKS_OK, 'check debit mismatch')

ds_max_ms = ms(max(ds_trials)) if ds_trials else None
ds_fit = None if ds_max_ms is None else bool(ds_max_ms + CHECKS_MS + transcript_ms + RESERVE_MS <= ALLOW_NEW)

# 5. Z3: any mix of k proofs and ordinary weight o (honest rate P per 4M WU)
z3res = {}
try:
    import z3
    q = lambda x: z3.Q(x.numerator, x.denominator)
    def exceed(w, t):
        k, o = z3.Int('k'), z3.Int('o')
        s = z3.Solver()
        s.add(k >= 0, o >= 0, k * w + o <= WU_BLOCK)
        s.add(z3.ToReal(k) * q(t) + z3.ToReal(o) * q(P_MS / WU_BLOCK) > q(Fr(12, 10) * P_MS))
        return str(s.check())
    z3res['r912_mix_exceeds_1p2'] = exceed(D_SR1H, t_proof)
    z3res['r911_charge_mix_exceeds_1p2'] = exceed(OLD_W, t_proof)
    z3res['r912_f45_circuit_exceeds'] = exceed(D_SR1H, t_f45)
    check(z3res['r912_mix_exceeds_1p2'] == 'unsat', 'z3: R9.12 mix can exceed 1.2P')
    check(z3res['r911_charge_mix_exceeds_1p2'] == 'sat', 'z3: overrun at old charge not shown')
except ImportError:
    fails.append('z3 unavailable')

f = lambda x: None if x is None else round(float(x), 4)
out = {
    'rule': 'SIT-BIP-0501 R9.12: SR1H-P1 input charged D=480,000 WU (R9.1 W=max(bytes,debit)); allowance 1.2*P*D/4M; R9.11 wire unchanged',
    'responds_to': 'Red-Team SR1-F45 (column->key transpose uncharged); Turn 1768 measurement',
    'measured_ms': {'t1768_sse2_medians': [f(ms(x)) for x in T1768_SSE2_MED_NS],
                    't1768_scalar_medians': [f(ms(x)) for x in T1768_SCALAR_MED_NS],
                    't1759_worst_over_median': round(float(ratio), 6),
                    'prefix_worst_trial_est': f(prefix_ms),
                    'transcript_sha256_envelope_this_host': round(float(transcript_ms), 5)},
    'checks_ms_r98_f43': f(CHECKS_MS), 'checks_ms_f45_circuit': f(F45_CIRCUIT_MS), 'reserve_ms': f(RESERVE_MS),
    't_proof_ms': f(t_proof), 't_proof_f45_circuit_ms': f(t_f45),
    'cap_old_ms_399580wu': f(CAP_OLD), 'overrun_old_ms': f(t_proof - CAP_OLD),
    'f45_circuit_also_overruns_old': bool(t_f45 > CAP_OLD),
    'allow_new_ms_480000wu': f(ALLOW_NEW), 'headroom_new_ms': f(ALLOW_NEW - t_proof),
    'debit_min_wu': d_min, 'debit_wu': D_SR1H, 'envelope_bytes': ENVELOPE,
    'max_proofs_per_block': max_proofs, 'block_room_wu': room,
    'single_input_proofs_per_day': {'r911': (WU_BLOCK // OLD_W) * 144, 'r912': max_proofs * 144},
    'charged_vbytes': {'r911': OLD_W // 4, 'r912': D_SR1H // 4},
    'dataset_t1768': ds_note, 'dataset_max_trial_ms': f(ds_max_ms), 'dataset_max_trial_fits': ds_fit,
    'z3': z3res,
    'withdrawn': 'R9.11 statement that the frozen 24.21 ms CPU line holds',
    'open_items_F36': ['independent native verifier of the R9.11 envelope timed end to end, incl. QuickSilver relation and XOR key propagation',
                       'replace RESERVE_MS with measured XOR propagation / chi / sighash cost',
                       'non-AES-NI / ARM64 timing (T-SR1-AESCTR-ARM, T-SR1-RX-ARM64)'],
    'scope': 'Budget synthesis. The prefix is T1768 worst-fixture SSE2 median scaled by the T1759 worst/median ratio (raw T1768 trials used only as a diagnostic if present). Check debit uses the R9.8 58,464-column bound at F43 rates; F45 actual circuit given as sensitivity. Allowance is linear in charged weight, so mixed blocks are covered by the Z3 query. The debit is block space paid to miners, not a burn. No bitcoind; v0.9 unaffected.',
    'status': 'PASS' if not fails else 'FAIL', 'fails': fails, 'runtime_s': round(time.time() - t0, 3)}
print(json.dumps(out, indent=1))
if fails:
    sys.exit(1)
print('PASS: R9.12 t_proof %s ms > R9.10 cap %s ms; debit %d WU (min %d) -> allowance %s ms, headroom %s ms, %d proofs/block; z3 mix unsat' % (
    f(t_proof), f(CAP_OLD), D_SR1H, d_min, f(ALLOW_NEW), f(ALLOW_NEW - t_proof), max_proofs))
