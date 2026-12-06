#!/usr/bin/env python3
'''SIT-BIP-0501 R7.19.5: close Red-Team SR1-F29c and freeze SR-1 wallet rules for v0.8. 0 consensus bytes.

Red-Team Turn 1531 (SR1-F29c): R7.19.4's reference self-test snapshots only the wallet object. A guest kernel
CSPRNG without vmgenid lives outside that object, so the in-process test passes and the wallet stays in batch
mode, while a whole-VM image captures the kernel state and replays one mask on every restore.

Rule text:
  R7.19.5a = Red-Team erratum R7.19.4d, adopted unchanged. The in-process self-test is necessary, not sufficient.
           Batch FRI requires the fresh bytes of start() to include a TRNG read made inside start() or a vmgenid
           generation value whose change on restore the platform guarantees. Any other source, including a
           kernel CSPRNG without vmgenid and any unclassified source, forces solo.
  R7.19.5b The shipped default profile for v0.8 is solo. Batch FRI is an opt-in annex that a wallet enters only on
           explicit request AND only if R7.19.5a admits its source. Reason (measured below): R7.19.5a trusts the
           platform classification; a hypervisor that reports vmgenid but never changes it leaks exactly like F29c.
  R7.19.5c R7.19.2a-d (solo), R7.19.4b (per-image budget a2 7/11, a4 3/5 at q=121/81) and R7.19.3 (four-way
           solo wire) are unchanged. SR-1 wallet rules are frozen for v0.8.
Scope: source classes are models; real vmgenid/TRNG availability is a platform property this script does not test.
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
    sys.stderr.write('[r7.19.5 %6.2fs] %s\n' % (time.time() - T0, msg))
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


log('import Red-Team SR1-F29c audit (unmodified; it loads R7.19.4 -> F29 -> R7.19.2 -> F27d -> R7.19 and F29b)')
C = load('rt_f29c_for_r7195',
         os.path.join(ROOT, 'implementation', 'redteam', 'sit_bip_0501_r7194_f29c_vm_captured_kernel_rng_audit.py'))
M, F29 = C.M, C.F29
H, N, TRS, CONFIGS, RESTORES = C.H, C.N, C.TRS, C.CONFIGS, C.RESTORES


class R7195Wallet(M.R7194Wallet):
    '''Second implementation of R7.19.4d written from the rule text: self-test first, then classification.'''
    PLATFORM = frozenset(('trng', 'vmgenid'))

    def _ext_survives_restore(self, ext):
        test_ok = M.R7194Wallet._ext_survives_restore(self, ext)
        label = getattr(ext, 'kind', None)
        cls_ok = isinstance(label, str) and label in self.PLATFORM
        return bool(test_ok and cls_ok)


class LyingTrng:
    '''Captured source (draws from wallet state) that labels itself trng: the self-test must still catch it.'''
    kind = 'trng'

    def __call__(self, wallet, n):
        return wallet.ent.getrandbits(8 * n).to_bytes(n, 'big')

    def sw_state(self):
        return None

    def set_sw_state(self, st):
        pass

    def on_vm_restore(self):
        pass


class FakeVmgenid(C.KernelDRBG):
    '''Kernel CSPRNG whose platform reports vmgenid but never changes it on restore (residual R7.19.5b).'''
    kind = 'vmgenid'


class Labeled(C.HwTrng):
    def __init__(self, seed, label):
        super().__init__(seed)
        self.kind = label


def vm_panel_src(cls, factory, ppq, q, restores=RESTORES):
    rows = []
    for j in range(N):
        src = factory(j)
        w = C.new_owner(cls, j, ppq, q, src)
        img = C.vm_snapshot(w, src)
        masks, chal, per = set(), {}, {}
        refused, first = 0, None
        for r in range(restores):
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


def solo_ok(rows, ppq, q):
    return sum(1 for x in rows if x['mode'] == 'solo' and x['downgraded'] and x['masks'] == 1 and x['refused'] == 0
               and x['first_over_h'] is None and x['max_points_one_mask'] <= 1 + ppq * q)


def leak_ok(rows, b):
    return sum(1 for x in rows if x['mode'] == 'batch' and not x['downgraded'] and x['masks'] == 1
               and x['max_challenges_per_mask'] == 1 and x['refused'] == 0 and x['first_over_h'] is not None
               and b + 1 <= x['first_over_h'] <= b + 3)


LABELS = ['trng', 'vmgenid', 'TRNG', 'VMGENID', 'trng ', 'vmgenid\x00', 'kernel_no_vmgenid', '', None, 'tpm', 'rdrand']


def label_fuzz():
    res = dict(cases=0, r7194d_batch=0, r7195_batch=0, mismatches=0, wrong_admit=0, wrong_reject=0)
    for li, lab in enumerate(LABELS):
        for j in range(N):
            s = 0x7195A000 + 64 * li + j
            a = C.new_owner(C.R7194dWallet, j, 2, M.QR, Labeled(s, lab)).mode == 'batch'
            b = C.new_owner(R7195Wallet, j, 2, M.QR, Labeled(s, lab)).mode == 'batch'
            exp = lab in ('trng', 'vmgenid')
            res['cases'] += 1
            res['r7194d_batch'] += int(a)
            res['r7195_batch'] += int(b)
            res['mismatches'] += int(a != b)
            res['wrong_admit'] += int((a or b) and not exp)
            res['wrong_reject'] += int(exp and not (a and b))
    return res


def chk(*fs):
    s = z3.Solver()
    s.add(*fs)
    return str(s.check())


def z3_lemmas():
    k = z3.Int('k')
    st, opt = z3.Bools('selftest optin')
    dom = z3.And(k >= 0, k < len(LABELS))
    allowed = z3.Or(k == 0, k == 1)
    gate = z3.And(allowed, st)
    batch = z3.And(opt, gate)
    out = {
        'batch_with_unclassified_source': chk(dom, batch, z3.Not(allowed)),
        'batch_without_selftest': chk(dom, batch, z3.Not(st)),
        'batch_with_kernel_no_vmgenid': chk(dom, batch, k == 6),
        'batch_without_optin': chk(dom, batch, z3.Not(opt)),
        'optin_classified_selftest_not_batch': chk(dom, opt, allowed, st, z3.Not(batch)),
        'default_profile_batch': chk(dom, opt == False, batch),
    }
    exp = {kk: 'unsat' for kk in out}
    return out, exp


def main():
    log('reproduce Red-Team F29c self-test table and R7.19.4 z3 (unmodified functions)')
    st = C.selftest_table()
    need(st['kernel_no_vmgenid']['r7194_batch'] == N, 'F29c: literal self-test did not admit kernel RNG')
    for k in ('kernel_no_vmgenid', 'r7194_external', 'in_state'):
        need(st[k]['r7194d_batch'] == 0, 'R7.19.4d admitted %s' % k)
    for k in ('vmgenid', 'trng'):
        need(st[k]['r7194d_batch'] == N, 'R7.19.4d rejected %s' % k)
    st5 = {}
    for kind in ('kernel_no_vmgenid', 'vmgenid', 'trng', 'r7194_external', 'in_state'):
        st5[kind] = sum(1 for j in range(N) if C.new_owner(R7195Wallet, j, 2, M.QR, C.make_src(kind, j)).mode == 'batch')
        need(st5[kind] == st[kind]['r7194d_batch'], 'R7.19.5 self-test table differs for %s' % kind)
    mz, mexp = M.z3_lemmas()
    need(mz == mexp, 'R7.19.4 z3 not reproduced')
    cz, cexp = C.z3_lemmas()
    need(cz == cexp, 'F29c z3 not reproduced')

    log('whole-VM image panels, %d restores: literal, R7.19.4d (Red-Team), R7.19.5 (independent), fakes' % RESTORES)
    cells = {}
    for (ppq, q) in CONFIGS:
        key = 'a%d_q%d' % (ppq, q)
        b = M.budget(ppq, q)
        lit = C.vm_panel(M.R7194Wallet, 'kernel_no_vmgenid', ppq, q)
        lit_leak = leak_ok(lit, b)
        diffs, per = 0, {}
        for kind in ('kernel_no_vmgenid', 'vmgenid', 'trng'):
            rd = C.vm_panel(C.R7194dWallet, kind, ppq, q)
            r5 = C.vm_panel(R7195Wallet, kind, ppq, q)
            diffs += sum(1 for x, y in zip(rd, r5) if x != y)
            per[kind] = dict(solo=solo_ok(r5, ppq, q), fresh_batch=C.fresh_ok(r5, ppq, q))
        lying = vm_panel_src(R7195Wallet, lambda j: LyingTrng(), ppq, q)
        fake = vm_panel_src(R7195Wallet, lambda j: FakeVmgenid(0xF29C0000 + j), ppq, q)
        cells[key] = dict(budget_image_restores=b, solo_bound=1 + ppq * q,
                          literal_kernel_leaks=lit_leak,
                          literal_first_over_h=sorted(set(x['first_over_h'] for x in lit if x['first_over_h'] is not None)),
                          r7194d_vs_r7195_row_diffs=diffs,
                          kernel_solo=per['kernel_no_vmgenid']['solo'],
                          vmgenid_fresh_batch=per['vmgenid']['fresh_batch'], trng_fresh_batch=per['trng']['fresh_batch'],
                          lying_trng_solo=solo_ok(lying, ppq, q),
                          fake_vmgenid_leaks=leak_ok(fake, b),
                          fake_vmgenid_rows_equal_literal_kernel=(fake == lit))
        c = cells[key]
        need(lit_leak == N, '%s F29c literal leak %d/%d' % (key, lit_leak, N))
        need(diffs == 0, '%s R7.19.4d vs R7.19.5 row diffs %d' % (key, diffs))
        need(c['kernel_solo'] == N, '%s kernel not solo %d' % (key, c['kernel_solo']))
        need(c['vmgenid_fresh_batch'] == N and c['trng_fresh_batch'] == N, '%s fresh batch %d/%d'
             % (key, c['vmgenid_fresh_batch'], c['trng_fresh_batch']))
        need(c['lying_trng_solo'] == N, '%s lying trng not solo %d' % (key, c['lying_trng_solo']))
        need(c['fake_vmgenid_leaks'] == N and c['fake_vmgenid_rows_equal_literal_kernel'],
             '%s fake-vmgenid residual not reproduced %d' % (key, c['fake_vmgenid_leaks']))
        log('  %s done' % key)

    log('label fuzz: %d labels x %d owners on a fresh source' % (len(LABELS), N))
    lf = label_fuzz()
    need(lf['mismatches'] == 0 and lf['wrong_admit'] == 0 and lf['wrong_reject'] == 0, 'label fuzz %s' % lf)
    need(lf['r7195_batch'] == 2 * N, 'label fuzz batch count %d' % lf['r7195_batch'])

    z, zexp = z3_lemmas()
    need(z == zexp, 'z3 %s' % z)

    out = dict(
        spec='SIT-BIP-0501 R7.19.5: Red-Team R7.19.4d adopted unchanged; solo is the v0.8 default, batch opt-in; SR-1 frozen; 0 consensus bytes',
        rule={'R7.19.5a': 'R7.19.4d verbatim: self-test necessary not sufficient; batch needs TRNG-in-start() or vmgenid source; all else solo',
              'R7.19.5b': 'shipped default profile solo; batch only on explicit opt-in AND R7.19.5a',
              'R7.19.5c': 'R7.19.2a-d, R7.19.4b per-image budget, R7.19.3 four-way solo wire unchanged; SR-1 frozen for v0.8',
              'consensus_bytes': 0},
        f29c_selftest_by_source=st, r7195_selftest_batch=st5, cells=cells, label_fuzz=lf,
        r7194_z3_match=(mz == mexp), f29c_z3_match=(cz == cexp), z3=z, z3_expected=zexp,
        residual='R7.19.5a trusts platform classification: a vmgenid that never changes leaks exactly like F29c (measured). R7.19.5b makes this opt-in only.',
        scope='Source classes are models; vmgenid/TRNG availability on real hypervisors and devices is not tested. Proof bytes and verify time unchanged.',
        z3_version=z3.get_version_string())
    out['runtime_s'] = round(time.time() - T0, 2)
    out['status'] = 'FAIL' if FAILS else 'PASS'
    out['failures'] = FAILS
    print(json.dumps(out, indent=1, sort_keys=True, default=str))
    if FAILS:
        print('FAIL: ' + '; '.join(FAILS))
        sys.exit(1)
    print('PASS: R7.19.5 closes SR1-F29c (0 B). F29c literal leak %s; first >h %s. R7.19.4d vs independent R7.19.5: 0 row diffs. '
          'Kernel -> solo, vmgenid/TRNG fresh batch, lying trng -> solo: 12/12 per cell. Label fuzz %d cases, 0 mismatches. '
          'Residual fake vmgenid leaks 12/12 per cell -> default solo, batch opt-in.'
          % ({k: c['literal_kernel_leaks'] for k, c in cells.items()},
             {k: c['literal_first_over_h'] for k, c in cells.items()}, lf['cases']))
    log('done')


if __name__ == '__main__':
    main()
