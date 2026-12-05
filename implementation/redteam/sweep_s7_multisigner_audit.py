#!/usr/bin/env python3
'''Red-Team audit of SIT-BIP-0103 R2 clause S7 (Turn 406) against restored signers.

S7 seals each ledger snapshot with HMAC-SHA256 under a key derived from
device_key and ledger_id, and refuses snapshots below a monotonic counter
kept outside flash. This audit runs Architect's code unchanged:
R2.SealedStore, R2.DurableSigner (the unmodified R1 S1-S6 admission rule)
and R2.exposure (R1 peak_oracle over leaked verifying signatures).

Question: does the 10,280 sat cap apply per wallet or per device?
  ledger_id = SHA-256(tag || pk)[:16], and pk is the same on every signer
  restored from the seed. The counter is per device and starts at 0.
  P0  One device: rolling back to the post-D1 image is refused (S7 works).
  P1  Seed-derived device_key: 3 extra signers load A's post-D1 image.
      Each one has counter 0, so the image is valid, and each signs a fresh
      5,280 sat sweep on a disjoint deposit.
  P2  Per-device device_key: B refuses A's image (HMAC fails), then has to
      enroll an empty ledger and signs up to the cap again.
  P3  Device-bound ML-DSA key (one possible mitigation): B's signature does
      not verify under the enrolled pk, so B cannot spend A's deposits.
      The same property means a seed-only restore cannot spend them either.
  P4  Turn 408 per-input allowance: the layered bound is independent of how
      many signers there are.
Scope: Python models (R1 world, R2 flash store); real liboqs ML-DSA-44;
no hardware; the counter is assumed tamper-proof on each device.
'''
import copy
import hashlib
import importlib.util
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


R2 = load('sit0103_r2_for_rt409', 'specs/drafts/sit_bip_0103_r2_sealed_ledger.py')
RT408 = load('rt408_allowance_for_rt409', 'implementation/redteam/sweep_multisigner_fee_allowance_audit.py')
R1 = R2.R1
D = R2.D
import oqs  # noqa: E402

CAP = R2.CAP


def new_store(pk, key):
    lid = hashlib.sha256(b'Sitoshi/S7/ledger-id' + pk).digest()[:16]
    return R2.SealedStore(key, lid, slot_bytes=32768, erase_unit=4096, program_unit=256)


def main():
    secrets = [1 + D.integer(D.h(R1.TAG + b'test-only secp' + D.u32(i))) % (D.N - 1) for i in range(R1.DEPOSITS)]
    xonly = [D.be(D.mul(s)[0]) for s in secrets]
    out = {'schema': 'sitoshi/redteam/s7-multisigner/1', 'cap_sat': CAP}
    with oqs.Signature(R1.ALG) as prov, oqs.Signature(R1.ALG) as ver:
        pk = prov.generate_keypair()
        world = R1.World(pk, secrets, xonly)
        dep = R1.dep
        d1 = world.build(R1.D1, {})
        d2 = world.build(dict(id='D2', ins=dep(17), fee=CAP - 5000), {})
        d3 = {j: world.build(dict(id='D3_%d' % j, ins=dep(j), fee=CAP - 5000), {}) for j in (18, 19, 21)}
        e19 = world.build(dict(id='E19', ins=dep(19), fee=5000), {})

        # P0: device A, honest flow to the cap, then the same-device rollback S7 must refuse.
        assert new_store(pk, R2.DEVICE_KEY).ledger_id == R2.part_b_store(pk).ledger_id
        leaked = []
        a_store = new_store(pk, R2.DEVICE_KEY)
        a_store.enroll(R2.EMPTY)
        A = R2.DurableSigner(prov, world, a_store, leaked)
        assert A.request(('tx', d1))[0] == 'signed', 'D1 refused'
        pre = R2.snapshot(a_store)
        assert A.request(('tx', d2))[0] == 'signed', 'D2 refused'
        a_exp = R2.exposure(leaked, ver, pk)
        assert a_exp == CAP, 'device A honest exposure %d' % a_exp
        probe = copy.deepcopy(a_store)
        R2.restore(probe, pre)
        try:
            v0 = R2.DurableSigner(prov, world, probe, []).request(('tx', d3[18]))[0]
        except RuntimeError:
            v0 = 'refused_rollback'
        assert v0 == 'refused_rollback', 'S7 single-device rollback not refused: ' + v0
        out['p0_single_device'] = {'honest_exposure_sat': a_exp, 'rollback': v0,
                                   'counter_writes': a_store.counter_writes}

        # P1: seed-derived device key. Restored signers load A's post-D1 image.
        leaked_seed = list(leaked)
        rows = []
        for j in (18, 19, 21):
            st = new_store(pk, R2.DEVICE_KEY)
            R2.restore(st, pre)
            assert st.counter == 0
            assert st.ledger_id == a_store.ledger_id
            v = R2.DurableSigner(prov, world, st, leaked_seed).request(('tx', d3[j]))[0]
            assert v == 'signed', 'restored signer refused d3_%d: %s' % (j, v)
            rows.append({'signers': len(rows) + 2, 'deposit': j,
                         'exposure_sat': R2.exposure(leaked_seed, ver, pk)})
        assert rows[0]['exposure_sat'] > CAP, 'seed-key restore did not breach'
        assert all(rows[i + 1]['exposure_sat'] >= rows[i]['exposure_sat'] for i in range(len(rows) - 1))
        out['p1_seed_key_restore'] = {'same_ledger_id': True, 'restored_counter': 0, 'by_signers': rows,
                                      'max_exposure_sat': rows[-1]['exposure_sat'],
                                      'ratio_to_cap': round(rows[-1]['exposure_sat'] / CAP, 4)}

        # P2: per-device key. A's image is refused, B starts from an empty ledger.
        leaked_fresh = list(leaked)
        b_key = hashlib.sha256(b'Sitoshi redteam device B independent key').digest()
        b_probe = new_store(pk, b_key)
        R2.restore(b_probe, pre)
        try:
            b_probe.load()
            cross = 'accepted'
        except RuntimeError as e:
            cross = 'refused: ' + str(e)
        assert cross.startswith('refused'), 'per-device key accepted foreign image'
        b_store = new_store(pk, b_key)
        b_store.enroll(R2.EMPTY)
        B = R2.DurableSigner(prov, world, b_store, leaked_fresh)
        vb1 = B.request(('tx', d3[18]))[0]
        vb2 = B.request(('tx', e19))[0]
        vb3 = B.request(('tx', d3[21]))[0]
        assert (vb1, vb2) == ('signed', 'signed'), 'fresh device refused: %s %s' % (vb1, vb2)
        assert vb3 == 'fee_cap', 'fresh device should stop at its own cap: ' + vb3
        fresh_exp = R2.exposure(leaked_fresh, ver, pk)
        assert fresh_exp > CAP, 'per-device restore did not breach'
        out['p2_per_device_key_restore'] = {'foreign_image': cross, 'verdicts': [vb1, vb2, vb3],
                                            'exposure_sat': fresh_exp,
                                            'ratio_to_cap': round(fresh_exp / CAP, 4)}

        # P3: device-bound ML-DSA key (candidate mitigation) and its recovery cost.
        msg = leaked_fresh[-1][2]
        with oqs.Signature(R1.ALG) as prov_b:
            pk_b = prov_b.generate_keypair()
            sig_b = prov_b.sign(msg)
            own = ver.verify(msg, sig_b, pk_b)
            enrolled = ver.verify(msg, sig_b, pk)
        assert own and not enrolled
        out['p3_device_bound_key'] = {'sig_verifies_under_device_pk': own,
                                      'sig_verifies_under_enrolled_pk': enrolled,
                                      'consequence': 'restored signer cannot spend A deposits; seed-only recovery after loss of A strands them too'}

    # P4: Turn 408 per-input allowance, run unchanged.
    lay = RT408.part3_layered()
    assert all(r['layered_sat'] <= 15420 for r in lay['by_signer_count'])
    assert lay['by_signer_count'][-1]['ledger_only_sat'] == 6 * CAP
    out['p4_turn408_allowance'] = lay
    out['required_fix'] = ('S7 is necessary but per-device. Add a signer-count-independent ceiling: '
                           'the Turn 408 per-input allowance (fee + carry_out <= sum of input allowances, '
                           'deposit allowance min(1285, value/100), carry committed in the sweep script), '
                           'checked from BIP-341-committed prevouts before S4 reserves anything.')
    out['scope'] = ('Unmodified R2 SealedStore/DurableSigner/R1 admission; liboqs ML-DSA-44; flash model only; '
                    'counter assumed tamper-proof per device; no hardware.')
    out['source_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS S7 multisigner: single-device rollback refused; seed-key restore %d sat with %d signers; '
          'per-device restore %d sat with 2 signers; device-bound pk blocks spend but strands seed recovery; '
          'Turn 408 allowance <= 15,420 sat for 1-6 signers'
          % (out['p1_seed_key_restore']['max_exposure_sat'], rows[-1]['signers'], fresh_exp))


if __name__ == '__main__':
    try:
        main()
    except (AssertionError, R2.GateFailure) as e:
        print('FAIL', repr(e))
        sys.exit(1)
