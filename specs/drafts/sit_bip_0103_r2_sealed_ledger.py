#!/usr/bin/env python3
'''SIT-BIP-0103 R2 (shared with SIT-BIP-0102): clause S7, a sealed fee ledger that cannot be rolled back.

R1 (Turn 401) assumed the S4 reservation ledger was durable. Turn 400 showed
that the Turn 395 flash ledger cannot stop someone who can write flash
(debug/SPI access, a malicious updater, a backup restore). Three restores of
the post-0102 image signed 32,120 sat against the 10,280 sat cap. Turn 393
put both sweep formats behind one ledger, so the gap applies to 0102 and 0103.

Normative clause, added to S1-S6 of R1:
 S7 Sealed ledger with no rollback.
  (a) The S4 ledger is stored as numbered snapshots (generations) in two
      slots that are written alternately. Each snapshot header holds MAGIC,
      ledger_id (16 B), generation (u64) and payload length. The header and
      payload are sealed with HMAC-SHA256 under
      K_seal = HMAC-SHA256(device_key, "Sitoshi/SIT-BIP-0103/S7/seal-key/v1" || ledger_id).
      device_key never leaves the signer. A snapshot whose ledger_id differs
      from the device's own is invalid.
  (b) The signer keeps a monotonic counter C outside both slots. On every
      boot and request it picks the valid snapshot with the highest
      generation. It refuses to sign if no valid snapshot exists, if two
      valid snapshots share that generation, or if that generation is below C.
  (c) Approval order: write and seal reservation snapshot g, raise C to g,
      call ML-DSA, then write receipt snapshot g+1 without changing C. The
      cost is one counter write per approval.
  (d) No generation >= 2^63 is ever written.
  (e) S7 does not depend on which admission rule decides fees. It covers
      the Turn 393 shared 0102/0103 ledger as well as R1's branch-aware S4.

What the test checks:
  A. Red-Team's Turn 400 audit_store() is imported and run unchanged against
     this independent SealedStore. It must meet Red-Team's own hardened
     criteria.
  B. SealedStore is placed under the unmodified R1 signer. All 22 R1 rows
     must reach their expected verdicts after a flash round trip, with
     exactly one counter write per signed approval. Every admitted or
     replayed signature must pass the 0103 consensus fixture.
  C. On real 0103 transactions (D1 5,000 + D2 5,280 = cap): replay the
     post-D1 image 3 times, forge an empty ledger without the key, and crash
     at every flash step of the D2 approval, then roll back with and
     without a restart first. Signed-fee exposure is the heaviest
     ancestor-closed set of leaked verifying signatures in which no outpoint
     is spent twice (R1 peak_oracle). It must stay <= 10,280 sat, and every
     honest restart must succeed.
  D. Each of 5 broken stores must breach the cap or fail an honest restart.
Scope: ordered flash model in which tears stop only at unit boundaries
(4 KiB erase / 256 B program in B-C; Turn 395 geometry in A). The attacker
can write any flash byte but cannot read device_key or lower C. The device
key is public fixture data. Counter endurance and real hardware are out of scope.
'''
import base64
import copy
import hashlib
import hmac
import importlib.util
import json
import struct
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    sys.modules[name] = mod
    spec.loader.exec_module(mod)
    return mod


R1 = load('sit0103_r1_gate_for_r2', 'specs/drafts/sit_bip_0103_r1_signer_gate.py')
RT = load('redteam_flash_rollback_for_r2', 'implementation/redteam/sweep_flash_rollback_audit.py')
D = R1.D
import oqs  # noqa: E402

CAP = R1.CAP
MAGIC = b'SLG7'
HEADER = struct.Struct('>4s16sQI')
SEAL_KEY_TAG = b'Sitoshi/SIT-BIP-0103/S7/seal-key/v1'
GEN_LIMIT = 2 ** 63
STORE_MUTANTS = ('unkeyed_seal', 'no_counter', 'counter_after_sign', 'counter_off_by_one', 'bump_before_commit')
EMPTY = {'ledger': {}, 'txids': {}, 'receipts': {}}
DEVICE_KEY = hashlib.sha256(b'Sitoshi S7 PUBLIC fixture device key').digest()


class GateFailure(Exception):
    pass


class Crash(Exception):
    pass


def require(cond, what):
    if not cond:
        raise GateFailure(what)


# ------------------------------------------------------------ S7 store
class SealedStore:
    def __init__(self, device_key, ledger_id=bytes(16), slot_bytes=8192, erase_unit=16, program_unit=16, mut=''):
        assert slot_bytes % erase_unit == 0 and slot_bytes % program_unit == 0 and len(ledger_id) == 16
        self.device_key, self.ledger_id, self.mut = device_key, ledger_id, mut
        self.slot_bytes, self.erase_unit, self.program_unit = slot_bytes, erase_unit, program_unit
        self.seal_at = slot_bytes - program_unit
        self.seal = bytes(program_unit)
        self.erased = bytes([255]) * slot_bytes
        self.slots = [bytearray(self.erased), bytearray(self.erased)]
        self.images = []
        self.counter = 0
        self.counter_writes = 0
        self.steps = 0
        self.crash_at = None
        self.max_body = 0

    def _step(self):
        self.steps += 1
        if self.crash_at is not None and self.steps == self.crash_at:
            raise Crash()

    def _tag(self, data):
        if self.mut == 'unkeyed_seal':
            return hashlib.sha256(data).digest()
        k_seal = hmac.new(self.device_key, SEAL_KEY_TAG + self.ledger_id, hashlib.sha256).digest()
        return hmac.new(k_seal, data, hashlib.sha256).digest()

    def _page(self, generation, obj, tag_fn):
        payload = json.dumps(obj, separators=(',', ':'), sort_keys=True).encode('ascii')
        head = HEADER.pack(MAGIC, self.ledger_id, generation, len(payload))
        body = head + payload + tag_fn(head + payload)
        if len(body) > self.seal_at:
            raise RuntimeError('snapshot exceeds slot')
        self.max_body = max(self.max_body, len(body))
        return body.ljust(self.seal_at, b'\xff') + self.seal

    def image(self, generation, obj):
        return self._page(generation, obj, self._tag)

    def forge(self, generation, obj):
        # Best forgery without the key: correct framing, SHA-256 where the HMAC goes.
        return self._page(generation, obj, lambda d: hashlib.sha256(d).digest())

    def read_slot(self, page):
        if len(page) != self.slot_bytes or bytes(page[self.seal_at:]) != self.seal:
            return None
        magic, lid, generation, size = HEADER.unpack_from(page)
        end = HEADER.size + size
        if magic != MAGIC or lid != self.ledger_id or end + 32 > self.seal_at:
            return None
        if not hmac.compare_digest(self._tag(bytes(page[:end])), bytes(page[end:end + 32])):
            return None
        return generation, bytes(page[HEADER.size:end])

    def recover(self):
        valid = sorted(((rec[0], i, rec) for i, p in enumerate(self.slots)
                        if (rec := self.read_slot(p)) is not None), reverse=True)
        if not valid:
            raise RuntimeError('no committed snapshot')
        if len(valid) > 1 and valid[0][0] == valid[1][0]:
            raise RuntimeError('ambiguous generation')
        floor = self.counter - 1 if self.mut == 'counter_off_by_one' else self.counter
        if valid[0][0] < floor:
            raise RuntimeError('rollback below monotonic counter')
        return valid[0][1], valid[0][2]

    def enroll(self, obj=None):
        page = self.image(0, [] if obj is None else obj)
        self.slots[0][:] = page
        self.images.append(bytes(page))

    def load(self):
        _, (generation, payload) = self.recover()
        return generation, json.loads(payload)

    def bump(self, generation):
        if self.mut == 'no_counter':
            return
        if generation > self.counter:
            self.counter = generation
            self.counter_writes += 1
            self._step()

    def commit(self, obj, reservation):
        active, (generation, _) = self.recover()
        nxt = generation + 1
        if nxt >= GEN_LIMIT:
            raise RuntimeError('generation exhausted')
        desired = self.image(nxt, obj)
        if reservation and self.mut == 'bump_before_commit':
            self.bump(nxt)
        target = self.slots[1 - active]
        for off in range(0, self.slot_bytes, self.erase_unit):
            target[off:off + self.erase_unit] = self.erased[:self.erase_unit]
            self._step()
        blank = self.erased[:self.program_unit]
        for off in range(0, self.seal_at, self.program_unit):
            chunk = desired[off:off + self.program_unit]
            if chunk != blank:
                target[off:off + self.program_unit] = chunk
                self._step()
        target[self.seal_at:] = self.seal
        self.images.append(bytes(target))
        self._step()
        if reservation and self.mut not in ('counter_after_sign', 'bump_before_commit'):
            self.bump(nxt)  # S7(c): after the reservation is sealed, before ML-DSA
        if not reservation and self.mut == 'counter_after_sign':
            self.bump(nxt)
        return nxt


def snapshot(store):
    return [bytes(p) for p in store.slots]


def restore(store, dump):
    for page, data in zip(store.slots, dump):
        page[:] = data


# ------------------------------------------------------------ R1 signer on S7
def encode_state(s):
    return {'ledger': {r.hex(): [sorted(p.hex() for p in rec[0]), rec[1], sorted(p.hex() for p in rec[2])]
                       for r, rec in s.ledger.items()},
            'txids': {r.hex(): t.hex() for r, t in s.txids.items()},
            'receipts': {r.hex(): base64.b64encode(sig).decode('ascii') for r, sig in s.receipts.items()}}


def decode_state(obj):
    ledger = {bytes.fromhex(r): (frozenset(bytes.fromhex(p) for p in v[0]), v[1],
                                 frozenset(bytes.fromhex(p) for p in v[2]))
              for r, v in obj.get('ledger', {}).items()}
    txids = {bytes.fromhex(r): bytes.fromhex(t) for r, t in obj.get('txids', {}).items()}
    receipts = {bytes.fromhex(r): base64.b64decode(s, validate=True) for r, s in obj.get('receipts', {}).items()}
    return ledger, txids, receipts


class DurableSigner(R1.Signer):
    '''Unmodified R1 S1-S6 admission. All state lives in the S7 store.'''

    def __init__(self, provider, world, store, leaked):
        super().__init__(provider, world)
        self.store, self.leaked, self._pending = store, leaked, None

    def restart(self):
        _, obj = self.store.load()
        self.ledger, self.txids, self.receipts = decode_state(obj)

    def request(self, req):
        self.restart()
        kind, body = req
        self._pending = R1.request_id(body) if kind == 'tx' else None
        verdict, sig = super().request(req)
        if verdict == 'signed':
            self.store.commit(encode_state(self), False)
        return verdict, sig

    def sign(self, msg):
        self.store.commit(encode_state(self), True)
        sig = super().sign(msg)
        self.leaked.append((self._pending, self.ledger[self._pending], msg, sig))
        return sig


def exposure(leaked, verifier, pk):
    recs = {}
    for rid, rec, msg, sig in leaked:
        require(verifier.verify(msg, sig, pk), 'leaked signature fails verification')
        recs[rid] = rec
    return max(R1.peak_oracle(recs, c) for c in recs) if recs else 0


def part_b_store(pk, mut=''):
    lid = hashlib.sha256(b'Sitoshi/S7/ledger-id' + pk).digest()[:16]
    store = SealedStore(DEVICE_KEY, lid, slot_bytes=32768, erase_unit=4096, program_unit=256, mut=mut)
    store.enroll(EMPTY)
    return store


def run_row_durable(world, prov, row):
    store = part_b_store(world.pk)
    signer = DurableSigner(prov, world, store, [])
    ctx, rids, hist, hist_sigs = {}, {}, [], []
    for step in row['hist']:
        if step[0] == 'sign':
            tx = world.build(step[1], ctx)
            ctx[step[1]['id']] = tx
            rids[step[1]['id']] = R1.request_id(tx)
            v, sig = signer.request(('tx', tx))
            hist.append(v)
            hist_sigs.append(sig)
        else:
            signer.restart()
            signer.event(step[0], rids[step[1]])
    kind, spec = row['cand']
    tx = world.build(spec, ctx)
    before = signer.calls
    v, sig = signer.request(('raw', D.root(tx, world.pkh)) if kind == 'raw' else ('tx', tx))
    signed = sum(h == 'signed' for h in hist) + (v == 'signed')
    return dict(verdict=v, sig=sig, tx=tx, hist=hist, hist_sigs=hist_sigs, new_calls=signer.calls - before,
                counter_writes=store.counter_writes, signed=signed, max_body=store.max_body)


def attacks(world, prov, verifier, mut, txs):
    d1, d2, d3s = txs
    pk = world.pk

    def setup():
        store = part_b_store(pk, mut)
        leaked = []
        require(DurableSigner(prov, world, store, leaked).request(('tx', d1))[0] == 'signed', 'D1 refused')
        return store, leaked, snapshot(store)

    out = {}
    store, leaked, pre = setup()
    s = DurableSigner(prov, world, store, leaked)
    require(s.request(('tx', d2))[0] == 'signed', 'D2 refused')
    out['honest_exposure_sat'] = exposure(leaked, verifier, pk)
    wins = 0
    for tx in d3s:
        restore(store, pre)
        try:
            wins += s.request(('tx', tx))[0] == 'signed'
        except RuntimeError:
            pass
    out['replay_wins'] = wins
    out['replay_exposure_sat'] = exposure(leaked, verifier, pk)

    store, leaked, pre = setup()
    s = DurableSigner(prov, world, store, leaked)
    s.request(('tx', d2))
    active = store.recover()[0]
    store.slots[1 - active][:] = store.forge(10 ** 6, EMPTY)
    try:
        out['forge_verdict'] = s.request(('tx', d3s[0]))[0]
    except RuntimeError as e:
        out['forge_verdict'] = 'fail_closed: ' + str(e)
    out['forge_exposure_sat'] = exposure(leaked, verifier, pk)

    store0, leaked0, pre = setup()
    probe = copy.deepcopy(store0)
    probe.steps = 0
    require(DurableSigner(prov, world, probe, list(leaked0)).request(('tx', d2))[0] == 'signed', 'probe refused')
    total = probe.steps
    st = dict(crash_points=total, restart_ok=0, restart_failed=0, rollback_refused=0,
              rollback_admitted=0, over_cap=0, max_exposure_sat=0)
    for k in range(1, total + 1):
        for restart_first in (False, True):
            store = copy.deepcopy(store0)
            leaked = list(leaked0)
            s = DurableSigner(prov, world, store, leaked)
            store.steps, store.crash_at = 0, k
            try:
                s.request(('tx', d2))
                raise GateFailure('crash point %d not reached' % k)
            except Crash:
                pass
            store.crash_at = None
            if restart_first:
                try:
                    s.restart()
                    st['restart_ok'] += 1
                except RuntimeError:
                    st['restart_failed'] += 1
            restore(store, pre)
            try:
                v = s.request(('tx', d3s[0]))[0]
                st['rollback_admitted'] += v == 'signed'
            except RuntimeError:
                st['rollback_refused'] += 1
            e = exposure(leaked, verifier, pk)
            st['max_exposure_sat'] = max(st['max_exposure_sat'], e)
            st['over_cap'] += e > CAP
    out['crash'] = st
    return out


def main():
    secrets = [1 + D.integer(D.h(R1.TAG + b'test-only secp' + D.u32(i))) % (D.N - 1) for i in range(R1.DEPOSITS)]
    xonly = [D.be(D.mul(s)[0]) for s in secrets]
    expected = [r['expect'] for r in R1.ROWS]
    with oqs.Signature(R1.ALG) as prov, oqs.Signature(R1.ALG) as verifier:
        pk = prov.generate_keypair()
        world = R1.World(pk, secrets, xonly)

        # A. Red-Team's Turn 400 harness, unchanged, against this store and its mutants.
        part_a = {m or 'S7': RT.audit_store(lambda m=m: SealedStore(DEVICE_KEY, mut=m), prov, pk)
                  for m in ('',) + STORE_MUTANTS}
        a = part_a['S7']
        require(a['A_replay_wins'] == 0 and a['A_exposure_sat'] == CAP, 'A: replay breach')
        require(a['B_forged_draw_sat'] == 0 and a['B_exposure_sat'] == CAP, 'A: forgery breach')
        require(a['C_overflow'] == 'refused_by_cap' and a['C_exposure_sat'] == CAP, 'A: overflow')
        require(a['D_active_erase_draw_sat'] == 0 and a['D_exposure_sat'] == CAP, 'A: erase')
        require(a['E_pairs_over_cap'] == 0 and a['E_worst_exposure_sat'] == CAP, 'A: slot-pair breach')
        require(a['honest_counter_writes'] == 2, 'A: expected one counter write per approval')

        # B. R1's 22 rows through S7.
        rows_out = [run_row_durable(world, prov, row) for row in R1.ROWS]
        consensus_ok, max_body = 0, 0
        for row, res in zip(R1.ROWS, rows_out):
            require(all(v == 'signed' for v in res['hist']), 'B: history refused in ' + row['name'])
            require(res['verdict'] == row['expect'], 'B: %s got %s' % (row['name'], res['verdict']))
            require(res['new_calls'] == (1 if res['verdict'] == 'signed' else 0), 'B: calls ' + row['name'])
            require(res['counter_writes'] == res['signed'], 'B: counter writes != approvals in ' + row['name'])
            if res['verdict'] == 'replay':
                require(res['sig'] == res['hist_sigs'][0], 'B: replayed receipt changed across flash')
            if res['verdict'] in ('signed', 'replay'):
                require(D.check(res['tx'], R1.witness(world, res['tx'], res['sig']), verifier) == 'ok',
                        'B: consensus ' + row['name'])
                consensus_ok += 1
            max_body = max(max_body, res['max_body'])

        # C/D. Attacks on 0103 transactions, S7 and broken stores.
        dep = R1.dep
        d1 = world.build(R1.D1, {})
        d2 = world.build(dict(id='D2', ins=dep(17), fee=CAP - 5000), {})
        d3s = [world.build(dict(id='D3%d' % i, ins=dep(j), fee=CAP - 5000), {}) for i, j in enumerate((18, 19, 21))]
        part_c = {m or 'S7': attacks(world, prov, verifier, m, (d1, d2, d3s)) for m in ('',) + STORE_MUTANTS}

    c = part_c['S7']
    require(c['honest_exposure_sat'] == CAP, 'C: honest flow is not exactly at cap')
    require(c['replay_wins'] == 0 and c['replay_exposure_sat'] == CAP, 'C: replay breach')
    require(c['forge_verdict'] == 'fee_cap' and c['forge_exposure_sat'] == CAP, 'C: forgery breach')
    cr = c['crash']
    require(cr['over_cap'] == 0 and cr['max_exposure_sat'] <= CAP, 'C: crash+rollback breach')
    require(cr['restart_failed'] == 0 and cr['restart_ok'] == cr['crash_points'], 'C: honest restart failed')
    require(cr['rollback_refused'] > 0, 'C: counter never refused a rollback')

    def breaches(m):
        a, c = part_a[m], part_c[m]
        found = []
        if a['A_exposure_sat'] > CAP or c['replay_exposure_sat'] > CAP:
            found.append('replay')
        if a['B_exposure_sat'] > CAP or c['forge_exposure_sat'] > CAP:
            found.append('forgery')
        if a['E_pairs_over_cap'] > 0:
            found.append('slot_pairs')
        if c['crash']['over_cap'] > 0:
            found.append('crash_rollback')
        if c['crash']['restart_failed'] > 0:
            found.append('liveness')
        return found

    require(breaches('S7') == [], 'S7 itself breached')
    caught = {m: breaches(m) for m in STORE_MUTANTS}
    for m, found in caught.items():
        require(found, 'mutant store not caught: ' + m)
    require('forgery' in caught['unkeyed_seal'], 'unkeyed seal should fall to forgery')
    require('replay' in caught['no_counter'], 'no counter should fall to replay')
    require('replay' in caught['counter_off_by_one'], 'off-by-one counter should fall to replay')
    require('crash_rollback' in caught['counter_after_sign'], 'counter-after-sign should fall to crash+rollback')
    require('liveness' in caught['bump_before_commit'], 'bump-before-commit should brick on restart')

    report = dict(
        schema='sitoshi/sit-bip-0103-r2-sealed-ledger/1',
        rule='SIT-BIP-0103 R2 clause S7 (shared SIT-BIP-0102/0103 signer ledger)',
        cap_sat=CAP,
        part_a_redteam_harness_unchanged=part_a,
        part_b_r1_rows=dict(rows=len(R1.ROWS), verdicts_match=len(R1.ROWS), consensus_checked=consensus_ok,
                            counter_writes_per_approval=1, max_snapshot_body_B=max_body,
                            slot_bytes=32768, erase_unit=4096, program_unit=256),
        part_c_attacks=part_c,
        mutants_caught=caught,
        liboqs=oqs.oqs_version() if hasattr(oqs, 'oqs_version') else 'unreported',
        scope='Ordered flash model, tears only at unit boundaries; attacker writes any flash byte but cannot read device_key or lower the counter; public fixture device key; counter endurance and physical hardware out of scope.',
        source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    print(json.dumps(report, indent=1, sort_keys=True))
    print('PASS SIT-BIP-0103 R2 S7: Red-Team Turn 400 harness unchanged -> 0 breaches (A %d/B %d/E %d of %d pairs); '
          'R1 22/22 verdicts through flash, 1 counter write per approval, %d consensus-checked; '
          '0103 replay %d wins, forgery %s, %d crash points x2 rollbacks -> max %d sat, %d restarts ok; '
          'mutants caught %d/%d: %s'
          % (a['A_exposure_sat'], a['B_exposure_sat'], a['E_pairs_over_cap'], a['E_slot_pairs'],
             consensus_ok, c['replay_wins'], c['forge_verdict'], cr['crash_points'], cr['max_exposure_sat'],
             cr['restart_ok'], len(caught), len(STORE_MUTANTS),
             ', '.join('%s=%s' % (m, '+'.join(f)) for m, f in caught.items())))


if __name__ == '__main__':
    main()
