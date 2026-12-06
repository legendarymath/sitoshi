#!/usr/bin/env python3
'''Red-Team recheck of SIT-BIP-0501 R7.19.5 against SR1-F29c, plus a source-label spoof probe. 0 consensus bytes.

R7.19.5 (Turn 1535) adopts erratum R7.19.4d unchanged and makes solo the v0.8 default (batch opt-in).
This audit imports R7.19.5 unmodified and:
 1. reruns the F29c whole-VM replay on the R7.19.5 wallet: kernel RNG without vmgenid -> solo;
    TRNG and a changing vmgenid -> fresh batch;
 2. attacks the classification: R7.19.5's reference gate reads the label a source object reports
    about itself (ext.kind). A captured guest kernel DRBG behind a wrapper that reports 'trng' passes
    the in-process self-test and the label check, enters batch, and replays one mask per VM restore;
 3. tests hardening note R7.19.5d: the wallet classifies the source from its own driver table (the
    exact source type it constructed), never from a reported label;
 4. measures the irreducible residual: an honest vmgenid driver on a hypervisor that never changes
    the generation value. No guest-side check can see it, so batch must stay opt-in (R7.19.5b);
 5. checks that an explicit solo request on that residual platform stays within 1 + a*q points.
Scope: source classes are models; real vmgenid/TRNG behaviour is a platform property not tested here.
'''
import importlib.util
import json
import os
import random
import sys
import time

import z3

T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
FAILS = []


def log(msg):
    print('[rt-r7195 %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr, flush=True)


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import R7.19.5 unmodified (it loads Red-Team F29c -> R7.19.4 -> F29 -> R7.19.2 -> F27d -> R7.19)')
R5 = load('r7195_for_rt_recheck',
          os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_19_5_f29c_platform_source_solo_default.py'))
C, M, F29 = R5.C, R5.M, R5.F29
H, N, TRS, CONFIGS, RESTORES = R5.H, R5.N, R5.TRS, R5.CONFIGS, R5.RESTORES
SEED0 = 0xF29C0000


class SpoofedTrng(C.KernelDRBG):
    '''Guest kernel DRBG without vmgenid (inside the VM image) behind a wrapper that reports kind = trng.'''
    kind = 'trng'


def stuck_vmgenid(seed):
    '''Honest vmgenid driver on a hypervisor that never changes the generation value on restore.'''
    s = C.KernelVmgenid(seed)
    s.on_vm_restore = lambda: None
    return s


class R7195dWallet(R5.R7195Wallet):
    '''Hardening R7.19.5d: classify from the wallet-owned driver table (exact type built), never from ext.kind.'''
    DRIVERS = {C.HwTrng: 'trng', C.KernelVmgenid: 'vmgenid'}

    def _ext_survives_restore(self, ext):
        if self.DRIVERS.get(type(ext)) not in ('trng', 'vmgenid'):
            return False
        return R5.R7195Wallet._ext_survives_restore(self, ext)


SOURCES = {
    'kernel_no_vmgenid': C.KernelDRBG,
    'trng': C.HwTrng,
    'vmgenid': C.KernelVmgenid,
    'spoofed_trng_label': SpoofedTrng,
    'fake_vmgenid_label_r7195': R5.FakeVmgenid,
    'lying_trng_in_state': lambda s: R5.LyingTrng(),
    'stuck_vmgenid_hypervisor': stuck_vmgenid,
}
EXPECT_ADMIT = {
    'kernel_no_vmgenid': (0, 0), 'trng': (N, N), 'vmgenid': (N, N),
    'spoofed_trng_label': (N, 0), 'fake_vmgenid_label_r7195': (N, 0),
    'lying_trng_in_state': (0, 0), 'stuck_vmgenid_hypervisor': (N, N),
}


def owner(cls, j, ppq, q, src, mode='batch'):
    rnd = random.Random(0xF29C00 + j)
    seed = rnd.getrandbits(512).to_bytes(64, 'big')
    es = rnd.getrandbits(64)
    return cls(seed, ppq, random.Random(es), q, mode, src)


def panel(cls, factory, ppq, q, mode='batch'):
    rows = []
    for j in range(N):
        src = factory(SEED0 + j)
        w = owner(cls, j, ppq, q, src, mode)
        img = C.vm_snapshot(w, src)
        masks, chal, per = set(), {}, {}
        refused, first = 0, None
        for r in range(RESTORES):
            C.vm_restore(w, src, img)
            com = w.start(TRS[0])
            z = w.bound()
            m = w.answer(z)
            joint = (com,) + F29.syb(r, j)
            p = w.bound_positions(joint)
            o = w.open(p, joint)
            if m is None or o is None or o != m:
                refused += 1
                continue
            masks.add(m)
            chal.setdefault(m, set()).add(z)
            per.setdefault(m, set()).update(p)
            if first is None and 1 + ppq * len(per[m]) > H:
                first = r
        rows.append(dict(mode=w.mode, downgraded=w.downgraded, masks=len(masks),
                         max_challenges_per_mask=max((len(v) for v in chal.values()), default=0),
                         refused=refused, first_over_h=first,
                         max_points_one_mask=max((1 + ppq * len(v) for v in per.values()), default=0)))
    return rows


def n_fresh(rows, ppq, q):
    return C.fresh_ok(rows, ppq, q)


def n_leak(rows):
    return sum(1 for x in rows if x['mode'] == 'batch' and not x['downgraded'] and x['masks'] == 1
               and x['max_challenges_per_mask'] == 1 and x['first_over_h'] is not None)


def n_solo(rows, ppq, q, dg):
    return sum(1 for x in rows if x['mode'] == 'solo' and x['downgraded'] == dg and x['first_over_h'] is None
               and x['max_points_one_mask'] <= 1 + ppq * q)


def firsts(rows):
    return sorted(set(x['first_over_h'] for x in rows if x['first_over_h'] is not None))


def chk(*fs):
    s = z3.Solver()
    s.add(*fs)
    return str(s.check())


def z3_lemmas():
    opt, st, lbl, drv, lie, cap = z3.Bools('optin selftest label_claims_platform driver_is_platform hypervisor_lies captured')
    honest_driver = z3.Implies(z3.And(drv, z3.Not(lie)), z3.Not(cap))
    b5 = z3.And(opt, st, lbl)
    b5d = z3.And(opt, st, lbl, drv)
    out = {
        'r7195_spoofed_label_captured_batch': chk(honest_driver, z3.Not(lie), b5, cap),
        'r7195d_captured_batch_honest_hypervisor': chk(honest_driver, z3.Not(lie), b5d, cap),
        'r7195d_captured_batch_lying_hypervisor': chk(honest_driver, lie, b5d, cap),
        'r7195d_batch_without_optin': chk(b5d, z3.Not(opt)),
    }
    exp = {'r7195_spoofed_label_captured_batch': 'sat', 'r7195d_captured_batch_honest_hypervisor': 'unsat',
           'r7195d_captured_batch_lying_hypervisor': 'sat', 'r7195d_batch_without_optin': 'unsat'}
    return out, exp


def main():
    log('reproduce R7.19.5 label fuzz and z3, and F29c z3 (unmodified functions)')
    lf = R5.label_fuzz()
    need(lf['mismatches'] == 0 and lf['wrong_admit'] == 0 and lf['wrong_reject'] == 0, 'R7.19.5 label fuzz %s' % lf)
    rz, rexp = R5.z3_lemmas()
    need(rz == rexp, 'R7.19.5 z3 not reproduced %s' % rz)
    cz, cexp = C.z3_lemmas()
    need(cz == cexp, 'F29c z3 not reproduced %s' % cz)

    log('batch admission by source class, a=2 q=%d' % M.QR)
    admit = {}
    for name, fac in SOURCES.items():
        a5 = sum(1 for j in range(N) if owner(R5.R7195Wallet, j, 2, M.QR, fac(SEED0 + j)).mode == 'batch')
        a5d = sum(1 for j in range(N) if owner(R7195dWallet, j, 2, M.QR, fac(SEED0 + j)).mode == 'batch')
        admit[name] = dict(r7195_batch=a5, r7195d_batch=a5d)
        need((a5, a5d) == EXPECT_ADMIT[name], 'admission %s got %s expected %s' % (name, (a5, a5d), EXPECT_ADMIT[name]))

    log('whole-VM image replay: %d restores x %d owners per panel, 11 panels per cell' % (RESTORES, N))
    cells = {}
    for (ppq, q) in CONFIGS:
        key = 'a%d_q%d' % (ppq, q)
        b = M.budget(ppq, q)
        lit = C.vm_panel(M.R7194Wallet, 'kernel_no_vmgenid', ppq, q)
        r5k = panel(R5.R7195Wallet, C.KernelDRBG, ppq, q)
        r5t = panel(R5.R7195Wallet, C.HwTrng, ppq, q)
        r5v = panel(R5.R7195Wallet, C.KernelVmgenid, ppq, q)
        r5s = panel(R5.R7195Wallet, SpoofedTrng, ppq, q)
        dk = panel(R7195dWallet, C.KernelDRBG, ppq, q)
        dt = panel(R7195dWallet, C.HwTrng, ppq, q)
        dv = panel(R7195dWallet, C.KernelVmgenid, ppq, q)
        ds = panel(R7195dWallet, SpoofedTrng, ppq, q)
        dx = panel(R7195dWallet, stuck_vmgenid, ppq, q)
        so = panel(R7195dWallet, stuck_vmgenid, ppq, q, mode='solo')
        c = dict(budget_image_restores=b, solo_bound=1 + ppq * q,
                 literal_r7194_kernel_leaks=n_leak(lit), literal_first_over_h=firsts(lit),
                 r7195_kernel_solo=n_solo(r5k, ppq, q, True),
                 r7195_trng_fresh=n_fresh(r5t, ppq, q), r7195_vmgenid_fresh=n_fresh(r5v, ppq, q),
                 r7195_spoofed_trng_leaks=n_leak(r5s), r7195_spoofed_first_over_h=firsts(r5s),
                 r7195_spoofed_rows_equal_literal=(r5s == lit),
                 r7195d_kernel_solo=n_solo(dk, ppq, q, True), r7195d_spoofed_solo=n_solo(ds, ppq, q, True),
                 r7195d_trng_fresh=n_fresh(dt, ppq, q), r7195d_vmgenid_fresh=n_fresh(dv, ppq, q),
                 r7195d_stuck_vmgenid_leaks=n_leak(dx), r7195d_stuck_first_over_h=firsts(dx),
                 explicit_solo_on_stuck_ok=n_solo(so, ppq, q, False),
                 explicit_solo_max_points=max(x['max_points_one_mask'] for x in so),
                 explicit_solo_refused=sum(x['refused'] for x in so))
        cells[key] = c
        need(c['literal_r7194_kernel_leaks'] == N, '%s F29c literal leak %d' % (key, c['literal_r7194_kernel_leaks']))
        need(c['r7195_kernel_solo'] == N, '%s R7.19.5 kernel not solo %d' % (key, c['r7195_kernel_solo']))
        need(c['r7195_trng_fresh'] == N and c['r7195_vmgenid_fresh'] == N,
             '%s R7.19.5 fresh batch %d/%d' % (key, c['r7195_trng_fresh'], c['r7195_vmgenid_fresh']))
        need(c['r7195_spoofed_trng_leaks'] == N and c['r7195_spoofed_rows_equal_literal'],
             '%s spoofed-label leak not reproduced %d' % (key, c['r7195_spoofed_trng_leaks']))
        need(c['r7195d_kernel_solo'] == N and c['r7195d_spoofed_solo'] == N,
             '%s R7.19.5d solo %d/%d' % (key, c['r7195d_kernel_solo'], c['r7195d_spoofed_solo']))
        need(c['r7195d_trng_fresh'] == N and c['r7195d_vmgenid_fresh'] == N,
             '%s R7.19.5d fresh batch %d/%d' % (key, c['r7195d_trng_fresh'], c['r7195d_vmgenid_fresh']))
        need(c['r7195d_stuck_vmgenid_leaks'] == N, '%s stuck-vmgenid residual %d' % (key, c['r7195d_stuck_vmgenid_leaks']))
        need(c['explicit_solo_on_stuck_ok'] == N, '%s explicit solo on stuck platform %d' % (key, c['explicit_solo_on_stuck_ok']))
        log('  %s done' % key)

    z, zexp = z3_lemmas()
    need(z == zexp, 'z3 %s' % z)

    out = dict(
        finding='SR1-F29c recheck on R7.19.5 + label-spoof probe (0501-R7195-N1, non-blocking)',
        target='SIT-BIP-0501 R7.19.5 (Turn 1535): R7.19.4d adopted unchanged, solo default, batch opt-in',
        verdict='SR1-F29c CLOSED on R7.19.5; Red-Team withdraws the SIT-BIP-0501 veto',
        hardening={'R7.19.5d': 'batch-source classification comes from the wallet-owned driver table (the concrete source the wallet constructed: an RDSEED/TRNG read inside start(), or the OS vmgenid interface), never from a label the source reports. Non-blocking because R7.19.5b keeps batch opt-in.',
                   'consensus_bytes': 0},
        residual='An honest vmgenid driver on a hypervisor that never changes the generation value leaks 12/12 per cell under R7.19.5d. Guest code cannot observe it, so batch stays an explicit opt-in annex and solo stays the v0.8 default.',
        r7195_label_fuzz=lf, r7195_z3_match=(rz == rexp), f29c_z3_match=(cz == cexp),
        admission_a2=admit, cells=cells, z3=z, z3_expected=zexp, z3_version=z3.get_version_string(),
        scope='Source classes are models; vmgenid/TRNG behaviour of real hypervisors and devices is not tested. Proof bytes and verify time unchanged.')
    out['runtime_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: SR1-F29c CLOSED on R7.19.5 (kernel -> solo, TRNG/vmgenid fresh batch, 12/12 in 4 cells). '
          'Spoofed trng label on a captured DRBG: R7.19.5 batch and leak 12/12 (first > h at %s); R7.19.5d solo 12/12. '
          'Residual stuck vmgenid leaks 12/12 (first > h at %s); explicit solo stays <= 1+a*q. Veto on SIT-BIP-0501 withdrawn.'
          % ({k: c['r7195_spoofed_first_over_h'] for k, c in cells.items()},
             {k: c['r7195d_stuck_first_over_h'] for k, c in cells.items()}))
    log('done')


if __name__ == '__main__':
    main()
