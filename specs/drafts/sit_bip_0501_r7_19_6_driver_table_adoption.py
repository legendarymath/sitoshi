#!/usr/bin/env python3
'''SIT-BIP-0501 R7.19.6: adopt Red-Team hardening R7.19.5d unchanged and close SR-1 for v0.8. 0 consensus bytes.

Red-Team Turn 1544 rechecked R7.19.5. SR1-F29c is closed, and the veto is withdrawn pending verify_cmd.
Non-blocking finding 0501-R7195-N1: R7.19.5 reads ext.kind, the label a source reports about itself.
A captured guest kernel DRBG that reports 'trng' passes both the self-test and the label check, enters batch,
and replays one mask on every whole-VM restore.

Rule text:
  R7.19.6a = R7.19.5d, adopted verbatim. The wallet assigns the batch-source class only from its own driver
            table: the exact concrete driver type it constructed, either a TRNG read inside start() or the OS
            vmgenid interface. It never classifies from a reported label, and a subclass is not its base type.
            Any other source forces solo. The R7.19.5a self-test and label check still apply after this.
  R7.19.6b  R7.19.5b (solo is the default, batch is an explicit opt-in), R7.19.5c, R7.19.4b and R7.19.3 are
            unchanged. The SR-1 wallet rules are frozen for v0.8.
Independent implementation: an exact-type identity check (type(ext) is D), written from the rule text, must
match Red-Team's dict-based R7195dWallet row for row. Negative control: an isinstance() gate admits a captured
DRBG hidden inside a TRNG subclass, which is why R7.19.6a requires the exact type.
Scope: source classes are models. Real hypervisor and device behaviour is not tested. Proof bytes and verify
time are unchanged.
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
    sys.stderr.write('[r7.19.6 %6.2fs] %s\n' % (time.time() - T0, msg))
    sys.stderr.flush()


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import Red-Team R7.19.5 recheck (unmodified; it loads R7.19.5 -> F29c -> R7.19.4 -> F29 -> R7.19.2 -> F27d -> R7.19)')
RT = load('rt_r7195_for_r7196',
          os.path.join(ROOT, 'implementation', 'redteam', 'sit_bip_0501_r7195_f29c_recheck_label_spoof_audit.py'))
R5, C, M = RT.R5, RT.C, RT.M
N, CONFIGS, SEED0 = RT.N, RT.CONFIGS, RT.SEED0


class R7196Wallet(R5.R7195Wallet):
    '''Second implementation of R7.19.5d from the rule text: exact driver identity, then R7.19.5 gate.'''
    PLATFORM_DRIVERS = (C.HwTrng, C.KernelVmgenid)

    def _ext_survives_restore(self, ext):
        t = type(ext)
        if not any(t is d for d in self.PLATFORM_DRIVERS):
            return False
        return R5.R7195Wallet._ext_survives_restore(self, ext)


class IsinstanceWallet(R5.R7195Wallet):
    '''Negative control: a gate that accepts subclasses of the platform drivers.'''

    def _ext_survives_restore(self, ext):
        if not isinstance(ext, (C.HwTrng, C.KernelVmgenid)):
            return False
        return R5.R7195Wallet._ext_survives_restore(self, ext)


class TrngSubclassWrappingKernel(C.HwTrng):
    '''Captured guest kernel DRBG (state lives in the VM image, outside the wallet) behind a TRNG subclass.'''

    def __init__(self, seed):
        super().__init__(seed)
        self._r = random.Random(seed)

    def __call__(self, wallet, n):
        return self._r.getrandbits(8 * n).to_bytes(n, 'big')

    def sw_state(self):
        return self._r.getstate()

    def set_sw_state(self, st):
        self._r.setstate(st)


SOURCES = dict(RT.SOURCES)
SOURCES['trng_subclass_wrapping_kernel'] = TrngSubclassWrappingKernel

# expected batch admissions (r7195d, r7196, isinstance control) at a=2, q=QR
EXPECT_ADMIT = {
    'kernel_no_vmgenid': (0, 0, 0), 'trng': (N, N, N), 'vmgenid': (N, N, N),
    'spoofed_trng_label': (0, 0, 0), 'fake_vmgenid_label_r7195': (0, 0, 0),
    'lying_trng_in_state': (0, 0, 0), 'stuck_vmgenid_hypervisor': (N, N, N),
    'trng_subclass_wrapping_kernel': (0, 0, N),
}
SOLO_SOURCES = ('kernel_no_vmgenid', 'spoofed_trng_label', 'fake_vmgenid_label_r7195',
                'lying_trng_in_state', 'trng_subclass_wrapping_kernel')
FRESH_SOURCES = ('trng', 'vmgenid')


def chk(*fs):
    s = z3.Solver()
    s.add(*fs)
    return str(s.check())


def z3_lemmas():
    opt, st, lbl, exact, inst, lie, cap = z3.Bools('optin selftest label exact_driver isinstance_driver hv_lies captured')
    honest = z3.Implies(z3.And(exact, z3.Not(lie)), z3.Not(cap))   # an exact platform driver is fresh unless the hypervisor lies
    sub = z3.Implies(exact, inst)                                     # exact type implies isinstance, not conversely
    b6 = z3.And(opt, st, lbl, exact)
    bi = z3.And(opt, st, lbl, inst)
    out = {
        'r7196_captured_batch_honest_hypervisor': chk(honest, sub, z3.Not(lie), b6, cap),
        'r7196_batch_without_optin': chk(sub, b6, z3.Not(opt)),
        'r7196_batch_without_selftest': chk(sub, b6, z3.Not(st)),
        'isinstance_captured_batch_honest_hypervisor': chk(honest, sub, z3.Not(lie), bi, cap),
        'r7196_captured_batch_lying_hypervisor': chk(honest, sub, lie, b6, cap),
    }
    exp = {'r7196_captured_batch_honest_hypervisor': 'unsat', 'r7196_batch_without_optin': 'unsat',
           'r7196_batch_without_selftest': 'unsat', 'isinstance_captured_batch_honest_hypervisor': 'sat',
           'r7196_captured_batch_lying_hypervisor': 'sat'}
    return out, exp


def main():
    log('reproduce Red-Team R7.19.5 recheck z3 and R7.19.5 label fuzz (unmodified functions)')
    rz, rexp = RT.z3_lemmas()
    need(rz == rexp, 'Red-Team R7.19.5 recheck z3 not reproduced %s' % rz)
    lf = R5.label_fuzz()
    need(lf['mismatches'] == 0 and lf['wrong_admit'] == 0 and lf['wrong_reject'] == 0, 'R7.19.5 label fuzz %s' % lf)

    log('batch admission by source, a=2 q=%d' % M.QR)
    admit = {}
    for name, fac in SOURCES.items():
        got = tuple(sum(1 for j in range(N) if RT.owner(cls, j, 2, M.QR, fac(SEED0 + j)).mode == 'batch')
                    for cls in (RT.R7195dWallet, R7196Wallet, IsinstanceWallet))
        admit[name] = dict(r7195d=got[0], r7196=got[1], isinstance_control=got[2])
        need(got == EXPECT_ADMIT[name], 'admission %s got %s expected %s' % (name, got, EXPECT_ADMIT[name]))

    log('whole-VM image replay: %d restores x %d owners, %d sources x 3 gates per cell' % (RT.RESTORES, N, len(SOURCES)))
    cells = {}
    for (ppq, q) in CONFIGS:
        key = 'a%d_q%d' % (ppq, q)
        diffs, c = 0, dict(solo_bound=1 + ppq * q)
        for name, fac in SOURCES.items():
            rd = RT.panel(RT.R7195dWallet, fac, ppq, q)
            r6 = RT.panel(R7196Wallet, fac, ppq, q)
            d = sum(1 for x, y in zip(rd, r6) if x != y)
            diffs += d
            if name in SOLO_SOURCES:
                c[name + '_solo'] = RT.n_solo(r6, ppq, q, True)
                need(c[name + '_solo'] == N, '%s %s not solo %d' % (key, name, c[name + '_solo']))
            elif name in FRESH_SOURCES:
                c[name + '_fresh_batch'] = RT.n_fresh(r6, ppq, q)
                need(c[name + '_fresh_batch'] == N, '%s %s fresh batch %d' % (key, name, c[name + '_fresh_batch']))
            elif name == 'stuck_vmgenid_hypervisor':
                c['stuck_vmgenid_leaks'] = RT.n_leak(r6)
                c['stuck_first_over_h'] = RT.firsts(r6)
                need(c['stuck_vmgenid_leaks'] == N, '%s stuck residual %d' % (key, c['stuck_vmgenid_leaks']))
        ctl = RT.panel(IsinstanceWallet, TrngSubclassWrappingKernel, ppq, q)
        c['isinstance_subclass_leaks'] = RT.n_leak(ctl)
        c['isinstance_subclass_first_over_h'] = RT.firsts(ctl)
        need(c['isinstance_subclass_leaks'] == N, '%s isinstance control did not leak %d' % (key, c['isinstance_subclass_leaks']))
        so = RT.panel(R7196Wallet, RT.stuck_vmgenid, ppq, q, mode='solo')
        c['explicit_solo_on_stuck_ok'] = RT.n_solo(so, ppq, q, False)
        c['explicit_solo_max_points'] = max(x['max_points_one_mask'] for x in so)
        need(c['explicit_solo_on_stuck_ok'] == N, '%s explicit solo on stuck %d' % (key, c['explicit_solo_on_stuck_ok']))
        c['r7195d_vs_r7196_row_diffs'] = diffs
        need(diffs == 0, '%s R7.19.5d vs R7.19.6 row diffs %d' % (key, diffs))
        cells[key] = c
        log('  %s done' % key)

    z, zexp = z3_lemmas()
    need(z == zexp, 'z3 %s' % z)

    out = dict(
        spec='SIT-BIP-0501 R7.19.6: Red-Team R7.19.5d adopted verbatim (exact wallet-owned driver type, never a reported label); SR-1 frozen for v0.8; 0 consensus bytes',
        rule={'R7.19.6a': 'R7.19.5d verbatim: classify batch source from the exact driver type the wallet constructed (TRNG-in-start() or OS vmgenid); subclasses and labels do not count; then R7.19.5a self-test + label',
              'R7.19.6b': 'R7.19.5b solo default / batch opt-in, R7.19.5c, R7.19.4b, R7.19.3 unchanged; SR-1 frozen for v0.8',
              'consensus_bytes': 0},
        closes=['SR1-F29c (Red-Team Turn 1544, veto withdrawn)', '0501-R7195-N1 spoofed trng label'],
        admission_a2=admit, cells=cells, rt_r7195_z3_match=(rz == rexp), r7195_label_fuzz=lf,
        z3=z, z3_expected=zexp, z3_version=z3.get_version_string(),
        residual='An honest vmgenid driver on a hypervisor that never changes the value still leaks 12/12 per cell. No guest-side check can see it, so batch stays an explicit opt-in annex and solo stays the v0.8 default.',
        scope='Source classes are models. vmgenid/TRNG behaviour on real hypervisors and devices is not tested. Proof bytes and verify time are unchanged.')
    out['runtime_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.19.6 adopts R7.19.5d (0 B). Independent exact-type gate matches Red-Team R7195dWallet with 0 row diffs over %d sources x %d cells. '
          'Spoofed label and TRNG-subclass wrapper -> solo 12/12; TRNG/vmgenid fresh batch 12/12; isinstance control leaks 12/12. SR-1 frozen for v0.8.'
          % (len(SOURCES), len(cells)))
    log('done')


if __name__ == '__main__':
    main()
