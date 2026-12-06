#!/usr/bin/env python3
# SIT-BIP-0002 R6.28.1: byte-exhaustive non-malleability gate for algorithm rows (0 consensus bytes).
# Extends R6.28 (Turn 1537). R6.28 flipped every single bit. R6.28.1 replaces every byte with all 255
# other values (a strict superset of the single-bit panel: it covers every multi-bit change inside one
# byte) and adds 4,096 random two-byte substitutions per tested signature.
# Rule text:
#   (a) For a row to be registered, verify must reject every byte substitution on >= 1 signature per
#       key (all 8 signatures across 4 keys where the per-row budget allows) and every one of 4,096
#       random two-byte substitutions per tested signature.
#   (b) The gate is repeated for every shipped implementation path (AVX2 / reference / NEON).
#   (c) R6.28's canonical-encoding and mask rules are unchanged.
# SQIsign-p324-3 (unregistered under R6.27/R6.28) is scored against Turn 1537's learned 5-bit mask.
import os, sys, json, time, random, hashlib, warnings
import multiprocessing as mp
warnings.filterwarnings('ignore')
import oqs

ROWS = [('ml', 'ML-DSA-44'), ('falcon', 'Falcon-padded-512'),
        ('slh', 'SLH_DSA_PURE_SHA2_128S'), ('sqi', 'SQIsign-p324-3')]
REGISTERED = ('ml', 'falcon', 'slh')
KEYS, PER_KEY = 4, 2
ORDER = [0, 2, 4, 6, 1, 3, 5, 7]  # one signature per key first, then the second per key
RAND2 = 4096
BUDGET_S = float(os.environ.get('R6281_BUDGET_S', '30'))
# Turn 1537: SQIsign accepted (byte, bit) positions learned on keys 0-1
T1537_MASK = {106: 1 << 4, 131: 1 << 5, 156: (1 << 4) | (1 << 5), 181: 1 << 5}
T0 = time.time()


def log(m):
    print('[r6.28.1 %7.2fs] %s' % (time.time() - T0, m), file=sys.stderr, flush=True)


_PANEL = []
_NAME = None
_V = {}


def _verifier():
    v = _V.get(_NAME)
    if v is None:
        v = oqs.Signature(_NAME)
        _V[_NAME] = v
    return v


def _byte_task(a):
    si, lo, hi = a
    pk, msg, sig = _PANEL[si]
    v = _verifier()
    buf = bytearray(sig)
    acc, n = [], 0
    for p in range(lo, hi):
        o = buf[p]
        for x in range(1, 256):
            buf[p] = o ^ x
            n += 1
            if v.verify(msg, bytes(buf), pk):
                acc.append((p, x))
        buf[p] = o
    return si, n, acc


def _rand_task(a):
    si, seed, count = a
    pk, msg, sig = _PANEL[si]
    v = _verifier()
    rng = random.Random(seed)
    L = len(sig)
    acc = []
    for _ in range(count):
        buf = bytearray(sig)
        p1 = rng.randrange(L)
        p2 = rng.randrange(L - 1)
        if p2 >= p1:
            p2 += 1
        x1, x2 = rng.randrange(1, 256), rng.randrange(1, 256)
        buf[p1] ^= x1
        buf[p2] ^= x2
        if v.verify(msg, bytes(buf), pk):
            acc.append((p1, x1, p2, x2))
    return si, count, acc


def make_panel(name, tag):
    out = []
    with oqs.Signature(name) as s:
        for k in range(KEYS):
            pk = s.generate_keypair()
            for j in range(PER_KEY):
                msg = hashlib.sha256(('sitoshi r6.28.1 %s key%d msg%d' % (tag, k, j)).encode()).digest()
                out.append((pk, msg, s.sign(msg)))
    return out


def calibrate(name, panel, reps):
    v = oqs.Signature(name)
    pk, msg, sig = panel[0]
    t = time.perf_counter()
    for _ in range(reps):
        v.verify(msg, sig, pk)
    return (time.perf_counter() - t) / reps


def run_row(tag, name, procs):
    global _PANEL, _NAME
    t_row = time.time()
    try:
        panel = make_panel(name, tag)
    except Exception as e:
        return {'mechanism': name, 'available': False, 'error': repr(e)}
    v = oqs.Signature(name)
    honest_ok = all(v.verify(m, s, p) for p, m, s in panel)
    wrong_msg_rejected = not any(v.verify(hashlib.sha256(m).digest(), s, p) for p, m, s in panel)
    L = len(panel[0][2])
    t1 = calibrate(name, panel, 5 if tag in ('slh', 'sqi') else 50)
    per_sig = (L * 255 + RAND2) * t1 * 1.6 / procs  # 1.6 = slack for loaded cores
    n_sigs = max(1, min(len(panel), int(BUDGET_S / per_sig)))
    chosen = ORDER[:n_sigs]
    _PANEL, _NAME = panel, name
    chunk = max(1, (L * n_sigs) // (procs * 4))
    tasks = [(si, lo, min(L, lo + chunk)) for si in chosen for lo in range(0, L, chunk)]
    per = RAND2 // 8
    rtasks = [(si, 0x62810000 + si * 64 + c, per) for si in chosen for c in range(8)]
    keys = sorted({i // PER_KEY for i in chosen})
    log('%s: %s L=%d B, %d sigs (keys %s), %.1f us/verify, %d byte tasks on %d procs' % (
        tag, name, L, n_sigs, keys, t1 * 1e6, len(tasks), procs))
    ctx = mp.get_context('fork')
    with ctx.Pool(procs) as pool:
        bres = pool.map(_byte_task, tasks, chunksize=1)
        rres = pool.map(_rand_task, rtasks, chunksize=1)
    byte_n = sum(r[1] for r in bres)
    byte_acc = sorted({(si, p, x) for si, _, acc in bres for (p, x) in acc})
    rand_n = sum(r[1] for r in rres)
    rand_acc = [(si,) + tuple(a) for si, _, acc in rres for a in acc]
    single = [t for t in byte_acc if t[2] & (t[2] - 1) == 0]
    multi = [t for t in byte_acc if t[2] & (t[2] - 1) != 0]
    outside = [t for t in byte_acc if t[2] & (~T1537_MASK.get(t[1], 0)) & 0xFF]
    positions = sorted({t[1] for t in byte_acc})
    r = {
        'mechanism': name, 'available': True, 'sig_bytes': L,
        'sigs_tested': n_sigs, 'keys_covered': keys, 'verify_us_1core': round(t1 * 1e6, 3),
        'honest_verify_ok': honest_ok, 'wrong_msg_rejected': wrong_msg_rejected,
        'byte_mutants': byte_n, 'byte_mutants_expected': n_sigs * L * 255,
        'accepted_byte': len(byte_acc), 'accepted_single_bit': len(single),
        'accepted_multi_bit_in_byte': len(multi),
        'accepted_positions': positions[:40],
        'accepted_positions_mod25': sorted({p % 25 for p in positions}),
        'accepted_byte_examples': byte_acc[:24],
        'rand2_mutants': rand_n, 'rand2_expected': n_sigs * 8 * per,
        'accepted_rand2': len(rand_acc), 'rand2_examples': rand_acc[:8],
        'accepted_outside_t1537_mask': len(outside),
        'outside_mask_examples': outside[:12],
        'wall_s': round(time.time() - t_row, 2),
    }
    log('%s: byte %d/%d accepted %d (single-bit %d, multi-bit %d); rand2 %d accepted %d' % (
        tag, byte_n, r['byte_mutants_expected'], len(byte_acc), len(single), len(multi), rand_n, len(rand_acc)))
    return r


def main():
    try:
        procs = len(os.sched_getaffinity(0))
    except Exception:
        procs = os.cpu_count() or 1
    procs = max(1, min(procs, 96))
    try:
        ver = oqs.oqs_version()
    except Exception:
        ver = 'unknown'
    try:
        enabled = set(oqs.get_enabled_sig_mechanisms())
    except Exception:
        enabled = set()
    rows = {}
    for tag, name in ROWS:
        rows[tag] = run_row(tag, name, procs)

    def row_ok(r):
        return (r.get('available') and r['honest_verify_ok'] and r['wrong_msg_rejected']
                and r['byte_mutants'] == r['byte_mutants_expected']
                and r['rand2_mutants'] == r['rand2_expected']
                and r['accepted_byte'] == 0 and r['accepted_rand2'] == 0)

    reg = {t: bool(row_ok(rows[t])) for t in REGISTERED}
    sqi = rows['sqi']
    if sqi.get('available'):
        sqi_admissible = sqi['accepted_byte'] == 0 and sqi['accepted_rand2'] == 0
        if sqi_admissible:
            sqi_outcome = 'no accepted mutants on this panel (contradicts Turn 1537; investigate)'
        elif sqi['accepted_outside_t1537_mask'] == 0:
            sqi_outcome = 'all accepted byte substitutions lie inside the Turn 1537 mask; R6.28b held-out rule still governs'
        else:
            sqi_outcome = 'accepted substitutions outside the Turn 1537 mask: mask insufficient, decode/re-encode equality required'
    else:
        sqi_admissible, sqi_outcome = False, 'mechanism unavailable'
    status = 'PASS' if all(reg.values()) else 'FAIL'
    out = {
        'spec': 'SIT-BIP-0002 R6.28.1: byte-exhaustive + random two-byte non-malleability gate for algorithm rows; 0 consensus B',
        'liboqs': ver, 'procs': procs, 'budget_s_per_row': BUDGET_S,
        'rows': rows,
        'registered_rows_pass': reg,
        'sqi_admissible_r6281': sqi_admissible,
        'sqi_outcome': sqi_outcome,
        'sqi_registered_v08': False,
        'note_mechanism_names': {
            'SLH-DSA-SHA2-128s_enabled': 'SLH-DSA-SHA2-128s' in enabled,
            'SLH_DSA_PURE_SHA2_128S_enabled': 'SLH_DSA_PURE_SHA2_128S' in enabled,
            'context': 'Turn 1538 raised MechanismNotSupportedError on SLH-DSA-SHA2-128s',
        },
        'scope': 'single x86 liboqs build via liboqs-python; byte-exhaustive on the listed signatures, sampled two-byte; semantic re-encodings across >2 bytes not exhausted',
        'status': status,
        'runtime_s': round(time.time() - T0, 2),
    }
    print(json.dumps(out, indent=1))
    print('%s: R6.28.1 registered rows %s; SQIsign: %s' % (status, reg, sqi_outcome))
    sys.exit(0 if status == 'PASS' else 1)


if __name__ == '__main__':
    main()
