#!/usr/bin/env python3
'''Red-Team SR1-F29c: the R7.19.4 reference self-test admits a VM-captured kernel RNG into batch FRI.

R7.19.4a (Turn 1525) permits batch FRI only for a fresh-byte source that a snapshot cannot capture
(vmgenid-triggered kernel reseed, or a TRNG read inside start()). Its reference self-test snapshots the
wallet OBJECT, draws, restores the object and draws again. A guest kernel CSPRNG with no vmgenid lives
outside the wallet object, so the in-process test sees two different draws and keeps batch mode. A
whole-VM image captures that kernel state, however, and every VM restore replays the same fresh bytes,
mask, (C1, C2) and challenge -- the F29 platform exactly.

This audit imports R7.19.4 unmodified (it loads F29 -> R7.19.2 -> F27d -> R7.19) and the F29b
interpolation model, then runs whole-VM image replays for three source classes against the literal
R7.19.4 wallet and against erratum R7.19.4d (0 consensus bytes): the in-process self-test stays as a
necessary check, and batch additionally requires a positively classified platform source (TRNG read
inside start(), or a vmgenid generation value mixed into the fresh bytes). Any other source, including
a plain kernel CSPRNG or an unclassified source, forces solo.
Scope: source classes are models. Whether a real platform exposes vmgenid or a TRNG is a platform
property this script does not test.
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
RESTORES = 60


def log(msg):
    print('[rt-sr1f29c %6.2fs] %s' % (time.time() - T0, msg), file=sys.stderr, flush=True)


def need(cond, msg):
    if not cond:
        FAILS.append(msg)
    return cond


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


log('import R7.19.4 (unmodified; it loads Red-Team F29 -> R7.19.2 -> F27d -> R7.19)')
M = load('r7194_for_rt_f29c',
         os.path.join(ROOT, 'specs', 'drafts', 'sit_bip_0501_r7_19_4_f29_external_entropy_batch_gate.py'))
log('import Red-Team SR1-F29b audit (self-contained interpolation model)')
F29B = load('rt_f29b_for_f29c',
            os.path.join(ROOT, 'implementation', 'redteam', 'sit_bip_0501_r7193_f29b_quaternary_image_budget_audit.py'))
R, F29 = M.R, M.F29
H, N, TRS, CONFIGS = M.H, M.N, M.TRS, M.CONFIGS


class KernelDRBG:
    '''Guest kernel CSPRNG without vmgenid: outside the wallet object, inside the VM image.'''
    kind = 'kernel_no_vmgenid'

    def __init__(self, seed):
        self._r = random.Random(seed)

    def __call__(self, wallet, n):
        return self._r.getrandbits(8 * n).to_bytes(n, 'big')

    def sw_state(self):
        return self._r.getstate()

    def set_sw_state(self, st):
        self._r.setstate(st)

    def on_vm_restore(self):
        pass


class KernelVmgenid(KernelDRBG):
    '''Same kernel CSPRNG plus a VM generation id that the hypervisor changes on every image restore.'''
    kind = 'vmgenid'

    def __init__(self, seed):
        super().__init__(seed)
        self._gen = 0

    def __call__(self, wallet, n):
        base = super().__call__(wallet, 32)
        return R.hb(b'SIT-F29c/vmgenid-reseed', base, self._gen.to_bytes(8, 'big'))[:n]

    def on_vm_restore(self):
        self._gen += 1


class HwTrng:
    '''Hardware TRNG read inside start(): no software state in the image.'''
    kind = 'trng'

    def __init__(self, seed):
        self._hw = random.Random(seed)

    def __call__(self, wallet, n):
        return self._hw.getrandbits(8 * n).to_bytes(n, 'big')

    def sw_state(self):
        return None

    def set_sw_state(self, st):
        pass

    def on_vm_restore(self):
        pass


def make_src(kind, j):
    s = 0xF29C0000 + j
    if kind == 'kernel_no_vmgenid':
        return KernelDRBG(s)
    if kind == 'vmgenid':
        return KernelVmgenid(s)
    if kind == 'trng':
        return HwTrng(s)
    if kind == 'r7194_external':
        return M.ExternalEntropy(s)
    if kind == 'in_state':
        return M.InStateEntropy()
    raise ValueError(kind)


class R7194dWallet(M.R7194Wallet):
    '''Erratum R7.19.4d: the in-process self-test is necessary, not sufficient; batch needs a classified platform source.'''
    PLATFORM_FRESH = ('trng', 'vmgenid')

    def _ext_survives_restore(self, ext):
        if getattr(ext, 'kind', None) not in self.PLATFORM_FRESH:
            return False
        return M.R7194Wallet._ext_survives_restore(self, ext)


def new_owner(cls, j, ppq, q, src):
    rnd = random.Random(0xF29C00 + j)
    seed = rnd.getrandbits(512).to_bytes(64, 'big')
    es = rnd.getrandbits(64)
    return cls(seed, ppq, random.Random(es), q, 'batch', src)


def vm_snapshot(w, src):
    return (w.state(), src.sw_state())


def vm_restore(w, src, img):
    w.load(img[0])
    src.set_sw_state(img[1])
    src.on_vm_restore()


def vm_panel(cls, kind, ppq, q, restores=RESTORES):
    rows = []
    for j in range(N):
        src = make_src(kind, j)
        w = new_owner(cls, j, ppq, q, src)
        img = vm_snapshot(w, src)
        masks, chal, per = set(), {}, {}
        refused, first = 0, None
        for r in range(restores):
            vm_restore(w, src, img)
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


def fresh_ok(rows, ppq, q):
    return sum(1 for x in rows if x['mode'] == 'batch' and not x['downgraded'] and x['masks'] == RESTORES
               and x['max_challenges_per_mask'] == 1 and x['refused'] == 0 and x['first_over_h'] is None
               and x['max_points_one_mask'] <= 1 + ppq * q)


def selftest_table():
    out = {}
    for kind in ('kernel_no_vmgenid', 'vmgenid', 'trng', 'r7194_external', 'in_state'):
        lit = sum(1 for j in range(N) if new_owner(M.R7194Wallet, j, 2, M.QR, make_src(kind, j)).mode == 'batch')
        fix = sum(1 for j in range(N) if new_owner(R7194dWallet, j, 2, M.QR, make_src(kind, j)).mode == 'batch')
        out[kind] = dict(r7194_batch=lit, r7194d_batch=fix)
    return out


def chk(*fs):
    s = z3.Solver()
    s.add(*fs)
    return str(s.check())


def z3_lemmas():
    I = z3.IntSort()
    F = z3.Function('fresh', I, I, I)
    k0, k1, g0, g1 = z3.Ints('k0 k1 g0 g1')
    out = {
        'kernel_inprocess_selftest_can_pass': chk(k1 != k0, F(k0, g0) != F(k1, g0)),
        'vmgenid_inprocess_selftest_can_pass': chk(k1 != k0, F(k0, g0) != F(k1, g0)),
        'kernel_vm_replay_fresh_can_differ': chk(F(k0, g0) != F(k0, g0)),
        'vmgenid_vm_replay_fresh_can_differ': chk(g1 != g0, F(k0, g0) != F(k0, g1)),
    }
    exp = {'kernel_inprocess_selftest_can_pass': 'sat', 'vmgenid_inprocess_selftest_can_pass': 'sat',
           'kernel_vm_replay_fresh_can_differ': 'unsat', 'vmgenid_vm_replay_fresh_can_differ': 'sat'}
    return out, exp


def main():
    log('reproduce R7.19.4 baseline: its external-source image panel and z3 (unmodified functions)')
    base = M.panel_image(M.QR, 2, 'external', 20)
    base_ok = sum(1 for x in base if x['effective_mode'] == 'batch' and x['masks'] == 20 and x['first_over_h'] is None)
    need(base_ok == N, 'R7.19.4 external baseline %d/%d' % (base_ok, N))
    mz, mexp = M.z3_lemmas()
    need(mz == mexp, 'R7.19.4 z3 not reproduced')

    log('in-process self-test outcome by source class')
    st = selftest_table()
    need(st['kernel_no_vmgenid']['r7194_batch'] == N, 'literal self-test did not admit the kernel RNG')
    need(st['in_state']['r7194_batch'] == 0, 'literal in-state control admitted')
    for k in ('vmgenid', 'trng'):
        need(st[k]['r7194_batch'] == N and st[k]['r7194d_batch'] == N, '%s not batch' % k)
    for k in ('kernel_no_vmgenid', 'r7194_external', 'in_state'):
        need(st[k]['r7194d_batch'] == 0, 'R7.19.4d admitted %s' % k)

    log('whole-VM image replay, %d restores, literal R7.19.4 and R7.19.4d, a = 2, 4; q = 81, 121' % RESTORES)
    cells = {}
    for (ppq, q) in CONFIGS:
        key = 'a%d_q%d' % (ppq, q)
        b = M.budget(ppq, q)
        lk = vm_panel(M.R7194Wallet, 'kernel_no_vmgenid', ppq, q)
        leak = sum(1 for x in lk if x['mode'] == 'batch' and not x['downgraded'] and x['masks'] == 1
                   and x['max_challenges_per_mask'] == 1 and x['refused'] == 0 and x['first_over_h'] is not None
                   and b + 1 <= x['first_over_h'] <= b + 3)
        lv = fresh_ok(vm_panel(M.R7194Wallet, 'vmgenid', ppq, q), ppq, q)
        lt = fresh_ok(vm_panel(M.R7194Wallet, 'trng', ppq, q), ppq, q)
        fk_rows = vm_panel(R7194dWallet, 'kernel_no_vmgenid', ppq, q)
        fk = sum(1 for x in fk_rows if x['mode'] == 'solo' and x['downgraded'] and x['masks'] == 1
                 and x['refused'] == 0 and x['first_over_h'] is None and x['max_points_one_mask'] <= 1 + ppq * q)
        fv = fresh_ok(vm_panel(R7194dWallet, 'vmgenid', ppq, q), ppq, q)
        ft = fresh_ok(vm_panel(R7194dWallet, 'trng', ppq, q), ppq, q)
        cells[key] = dict(budget_image_restores=b, solo_bound=1 + ppq * q,
                          literal_kernel_leaks=leak, literal_first_over_h=[x['first_over_h'] for x in lk],
                          literal_vmgenid_ok=lv, literal_trng_ok=lt,
                          fixed_kernel_solo_ok=fk, fixed_kernel_max_points=max(x['max_points_one_mask'] for x in fk_rows),
                          fixed_vmgenid_ok=fv, fixed_trng_ok=ft)
        need(leak == N, '%s literal kernel leak %d/%d' % (key, leak, N))
        need(lv == N and lt == N, '%s literal fresh controls %d/%d' % (key, lv, lt))
        need(fk == N, '%s R7.19.4d kernel solo %d/%d' % (key, fk, N))
        need(fv == N and ft == N, '%s R7.19.4d fresh batch %d/%d' % (key, fv, ft))
        log('  %s done' % key)

    log('F29b bridge: one replayed mask -> seed chunk interpolated (a=4, q=121)')
    need(F29B.H == H, 'model h mismatch')
    rec, fit_wrong = 0, 0
    for o in range(N):
        coef, pts, k = F29B.image_attack(o, 4, 121)
        xs = pts[:H + 1]
        ys = F29B.evaluate(coef, xs)
        rec += int(F29B.interpolate_at_zero(xs, ys) == F29B.seed_chunk(o))
        fit_wrong += int(F29B.interpolate_at_zero(xs[:H], ys[:H]) != F29B.seed_chunk(o))
    need(rec == N, 'seed chunks recovered %d/%d' % (rec, N))
    need(fit_wrong == N, 'h-point control %d/%d' % (fit_wrong, N))

    commit = F29B.commit_phase_accounting()
    need(abs(commit['ud_ratio_quad_over_binary'] - 2.0) < 1e-12, 'commit-phase UD ratio')

    z, zexp = z3_lemmas()
    need(z == zexp, 'z3 %s' % z)

    out = dict(
        finding='SR1-F29c',
        target='SIT-BIP-0501 R7.19.4a reference self-test (in-process snapshot of the wallet object only)',
        severity='blocking (reference code fail-open on the F29 platform); 0 consensus bytes to fix',
        fix={'R7.19.4d': 'in-process self-test is necessary, not sufficient. Batch FRI requires the fresh bytes of start() to include a TRNG read made inside start() or a vmgenid generation value whose change on restore the platform guarantees. Any other source, including a kernel CSPRNG without vmgenid and any unclassified source, forces solo.',
             'consensus_bytes': 0},
        r7194_baseline_external_ok=base_ok, r7194_z3_match=(mz == mexp),
        selftest_by_source=st, cells=cells,
        f29b_bridge=dict(cell='a4_q121', seed_chunks_recovered=rec, h_point_fit_wrong=fit_wrong),
        commit_phase_nonblocking=dict(ud_ratio=commit['ud_ratio_quad_over_binary'],
                                      johnson_ratio=commit['johnson_ratio_quad_over_binary']),
        z3=z, z3_expected=zexp, z3_version=z3.get_version_string(),
        scope='Source classes are models. The in-process self-test observes the same formula for the kernel and vmgenid classes, so only a platform classification can separate them. Real vmgenid/TRNG availability is not tested.')
    out['runtime_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    firsts = {k: sorted(set(c['literal_first_over_h'])) for k, c in cells.items()}
    print('PASS: VETO stays on SIT-BIP-0501 for SR1-F29c. R7.19.4 baseline reproduced %d/%d. Kernel RNG without vmgenid passes the R7.19.4 self-test %d/%d and VM image replay exceeds h at restores %s. R7.19.4d: kernel -> solo 12/12 per cell, vmgenid/TRNG batch with 0 owners over h in %d restores. F29b bridge recovered %d/%d seed chunks.'
          % (base_ok, N, st['kernel_no_vmgenid']['r7194_batch'], N, firsts, RESTORES, rec, N))
    log('done')


if __name__ == '__main__':
    main()
