"""Red-Team audit: can flash rollback or forgery reopen the Turn 395 fee budget?

Run with python3 implementation/redteam/sweep_flash_rollback_audit.py.

Turn 395 (implementation/crypto/sweep_flash_receipt_recovery.py) showed that
torn erase/program/seal operations always recover the last committed fee
reservation. Its seal is an unkeyed SHA-256 and its generation lives only in
the two slots, so it does not cover an adversary who can write flash: a host
with SPI/debug access, a malicious updater, or a backup-restore tool.

This file imports the Turn 395 image/recover code unchanged and measures:
  A. whole-image replay of the snapshot taken after the 0102 approval,
  B. a keyless forged empty ledger at a higher generation,
  C. a forged generation 2**64-1 so the next commit cannot be encoded,
  D. erasing only the active slot,
  E. every ordered pair of previously written slot images (plus erased).
It repeats A-E against a hardened ledger: HMAC-SHA256 seal under a device key
plus a monotonic counter kept outside the slots, raised after a reservation
commits and before the signer is called. For the hardened ledger it also
crashes at every unit boundary of the 0103 approval and, after each crash,
replays the pre-approval image.

Exposure = sum of fees over distinct labels whose ML-DSA-44 signatures left
the provider and verify. A signature counts as leaked the moment the provider
returns it. Partial-bit tears inside a unit, real flash, counter endurance and
the fixture device key (public test data) are outside this audit.
"""
import base64
import contextlib
import copy
import hashlib
import hmac
import importlib.util
import io
import json
import struct
from pathlib import Path

import oqs

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / 'implementation' / 'crypto' / 'sweep_flash_receipt_recovery.py'
_spec = importlib.util.spec_from_file_location('turn395_flash', SOURCE)
t395 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(t395)

CAP = t395.CAP
UNIT = t395.UNIT
SLOT_BYTES = t395.SLOT_BYTES
SEAL_AT = t395.SEAL_AT
SEAL = t395.SEAL
ERASED = t395.ERASED
HEADER = t395.HEADER
FAIL_CLOSED = (RuntimeError, struct.error)


class AuditFailure(Exception):
    pass


class Crash(Exception):
    pass


def check(condition, description):
    if not condition:
        raise AuditFailure(description)


class UnkeyedStore:
    """Turn 395 ledger as written: SHA-256 seal, generation only in flash."""

    def __init__(self):
        self.slots = [bytearray(ERASED), bytearray(ERASED)]
        self.images = []
        self.counter_writes = 0

    def enroll(self):
        page = t395.image((0, t395.encode_rows([])))
        self.slots[0][:] = page
        self.images.append(bytes(page))

    def recover(self):
        return t395.recover(self.slots)

    def load(self):
        _, (generation, payload) = self.recover()
        return generation, json.loads(payload)

    def commit(self, rows, reservation):
        active, (generation, _) = self.recover()
        page = t395.image((generation + 1, t395.encode_rows(rows)))
        self.slots[1 - active][:] = page
        self.images.append(bytes(page))
        return generation + 1

    def bump(self, generation):
        return None

    def forge(self, generation, rows):
        return t395.image((generation, t395.encode_rows(rows)))


class HardenedStore:
    """Same slot layout; HMAC seal plus a monotonic counter outside flash."""
    MAGIC = b'SFJ2'

    def __init__(self, key):
        self.key = key
        self.slots = [bytearray(ERASED), bytearray(ERASED)]
        self.images = []
        self.counter = 0
        self.counter_writes = 0
        self.steps = 0
        self.crash_at = None

    def _step(self):
        self.steps += 1
        if self.crash_at is not None and self.steps == self.crash_at:
            raise Crash()

    def image(self, generation, payload):
        head = HEADER.pack(self.MAGIC, generation, len(payload))
        tag = hmac.new(self.key, head + payload, hashlib.sha256).digest()
        body = head + payload + tag
        if len(body) > SEAL_AT:
            raise RuntimeError('snapshot exceeds erase unit')
        return body.ljust(SEAL_AT, bytes([255])) + SEAL

    def read_slot(self, page):
        if bytes(page[SEAL_AT:]) != SEAL:
            return None
        magic, generation, size = HEADER.unpack_from(page)
        end = HEADER.size + size
        if magic != self.MAGIC or end + 32 > SEAL_AT:
            return None
        tag = hmac.new(self.key, bytes(page[:end]), hashlib.sha256).digest()
        if not hmac.compare_digest(tag, bytes(page[end:end + 32])):
            return None
        return generation, bytes(page[HEADER.size:end])

    def recover(self):
        valid = sorted(((record[0], index, record) for index, page in enumerate(self.slots)
                        if (record := self.read_slot(page)) is not None), reverse=True)
        if not valid:
            raise RuntimeError('no committed snapshot')
        if len(valid) > 1 and valid[0][0] == valid[1][0]:
            raise RuntimeError('ambiguous generation')
        if valid[0][0] < self.counter:
            raise RuntimeError('rollback below monotonic counter')
        return valid[0][1], valid[0][2]

    def enroll(self):
        page = self.image(0, t395.encode_rows([]))
        self.slots[0][:] = page
        self.images.append(bytes(page))

    def load(self):
        _, (generation, payload) = self.recover()
        return generation, json.loads(payload)

    def commit(self, rows, reservation):
        active, (generation, _) = self.recover()
        if generation + 1 >= 2 ** 63:
            raise RuntimeError('generation exhausted')
        target = self.slots[1 - active]
        desired = self.image(generation + 1, t395.encode_rows(rows))
        for offset in range(0, SLOT_BYTES, UNIT):
            target[offset:offset + UNIT] = ERASED[:UNIT]
            self._step()
        for offset in range(0, SEAL_AT, UNIT):
            if desired[offset:offset + UNIT] != ERASED[:UNIT]:
                target[offset:offset + UNIT] = desired[offset:offset + UNIT]
                self._step()
        target[SEAL_AT:] = SEAL
        self.images.append(bytes(target))
        self._step()
        if reservation:
            self.bump(generation + 1)
        return generation + 1

    def bump(self, generation):
        if generation > self.counter:
            self.counter = generation
            self.counter_writes += 1
        self._step()

    def forge(self, generation, rows):
        # Best keyless forgery: correct v2 framing, SHA-256 where the HMAC goes.
        payload = t395.encode_rows(rows)
        head = HEADER.pack(self.MAGIC, generation, len(payload))
        body = head + payload + hashlib.sha256(head + payload).digest()
        return body.ljust(SEAL_AT, bytes([255])) + SEAL


class Signer:
    """Turn 395 order: durable reservation first, provider call second."""

    def __init__(self, store, provider, released=None):
        self.store = store
        self.provider = provider
        self.released = [] if released is None else released

    def _sign(self, label, fee):
        signature = self.provider.sign(t395.message(label, fee))
        self.released.append((label, fee, signature))
        return base64.b64encode(signature).decode('ascii')

    def resume(self):
        generation, rows = self.store.load()
        if rows and rows[-1]['signature'] is None:
            self.store.bump(generation)
            rows[-1]['signature'] = self._sign(rows[-1]['label'], rows[-1]['fee'])
            self.store.commit(rows, False)

    def approve(self, label, fee):
        self.resume()
        _, rows = self.store.load()
        if sum(row['fee'] for row in rows) + fee > CAP:
            return False
        rows.append({'label': label, 'fee': fee, 'signature': None})
        self.store.commit(rows, True)
        rows[-1]['signature'] = self._sign(label, fee)
        self.store.commit(rows, False)
        return True


def snapshot(store):
    return [bytes(page) for page in store.slots]


def restore(store, dump):
    for page, data in zip(store.slots, dump):
        page[:] = data


def exposure(signer, public_key):
    fees = {}
    for label, fee, signature in signer.released:
        check(signer.provider.verify(t395.message(label, fee), signature, public_key),
              'leaked signature failed verification')
        fees[label] = fee
    return sum(fees.values())


def attempt(signer, label, fee):
    try:
        return signer.approve(label, fee)
    except FAIL_CLOSED:
        return None


def draw_max(signer, label):
    try:
        signer.resume()
        _, rows = signer.store.load()
        available = CAP - sum(row['fee'] for row in rows)
        if available > 0 and signer.approve(label, available):
            return available
        return 0
    except FAIL_CLOSED:
        return None


def overflow(signer):
    try:
        approved = signer.approve('overflow', 1)
    except struct.error:
        return 'commit_unencodable_wallet_bricked'
    except RuntimeError as error:
        return 'fail_closed: ' + str(error)
    return 'approved' if approved else 'refused_by_cap'


def honest_flow(store, provider):
    store.enroll()
    signer = Signer(store, provider)
    check(signer.approve('0102', 3000), '0102 refused')
    dump = snapshot(store)
    check(signer.approve('0103', 7280), '0103 refused')
    return signer, dump


def audit_store(make, provider, public_key):
    result = {}
    store = make()
    signer, dump = honest_flow(store, provider)
    generation, rows = store.load()
    check(generation == 4 and sum(r['fee'] for r in rows) == CAP, 'honest flow differs from Turn 395')
    check(exposure(signer, public_key) == CAP, 'honest exposure differs from cap')
    result['honest_counter_writes'] = store.counter_writes

    wins = 0
    for i in range(3):
        restore(store, dump)
        if attempt(signer, 'replay-%d' % i, 7280):
            wins += 1
    result['A_replay_wins'] = wins
    result['A_exposure_sat'] = exposure(signer, public_key)

    store = make()
    signer, _ = honest_flow(store, provider)
    active = store.recover()[0]
    store.slots[1 - active][:] = store.forge(10 ** 6, [])
    result['B_forged_draw_sat'] = draw_max(signer, 'forged')
    result['B_exposure_sat'] = exposure(signer, public_key)

    store = make()
    signer, _ = honest_flow(store, provider)
    active = store.recover()[0]
    store.slots[1 - active][:] = store.forge(2 ** 64 - 1, [])
    first = overflow(signer)
    second = overflow(signer)
    result['C_overflow'] = first
    result['C_overflow_persists'] = first == second
    result['C_exposure_sat'] = exposure(signer, public_key)

    store = make()
    signer, _ = honest_flow(store, provider)
    active = store.recover()[0]
    store.slots[active][:] = ERASED
    result['D_active_erase_draw_sat'] = draw_max(signer, 'after-erase')
    result['D_exposure_sat'] = exposure(signer, public_key)

    base_store = make()
    base_signer, _ = honest_flow(base_store, provider)
    images = [bytes(ERASED)] + list(base_store.images)
    accepted = breaches = 0
    worst = 0
    for first_page in images:
        for second_page in images:
            trial = copy.deepcopy(base_store)
            trial.slots = [bytearray(first_page), bytearray(second_page)]
            trial_signer = Signer(trial, provider, list(base_signer.released))
            drawn = draw_max(trial_signer, 'pair')
            value = exposure(trial_signer, public_key)
            accepted += drawn is not None
            breaches += value > CAP
            worst = max(worst, value)
    result['E_slot_pairs'] = len(images) ** 2
    result['E_pairs_opened'] = accepted
    result['E_pairs_over_cap'] = breaches
    result['E_worst_exposure_sat'] = worst
    return result


def crash_enumeration(key, provider, public_key):
    base = HardenedStore(key)
    base.enroll()
    base_signer = Signer(base, provider)
    check(base_signer.approve('0102', 3000), '0102 refused')
    pre = snapshot(base)

    probe = copy.deepcopy(base)
    probe.steps = 0
    check(Signer(probe, provider, list(base_signer.released)).approve('0103', 7280), 'probe refused')
    total_steps = probe.steps

    stats = {'crash_points': total_steps, 'honest_restart_ok': 0,
             'rollback_refused_immediate': 0, 'rollback_refused_after_restart': 0,
             'max_exposure_sat': 0, 'over_cap': 0}
    for k in range(1, total_steps + 1):
        for restart_first in (False, True):
            store = copy.deepcopy(base)
            signer = Signer(store, provider, list(base_signer.released))
            store.steps, store.crash_at = 0, k
            try:
                signer.approve('0103', 7280)
                check(False, 'crash point %d not reached' % k)
            except Crash:
                pass
            store.crash_at = None
            if restart_first:
                signer.resume()
                stats['honest_restart_ok'] += 1
            restore(store, pre)
            outcome = attempt(signer, '0103-replayed', 7280)
            if outcome is None:
                key_name = 'rollback_refused_after_restart' if restart_first else 'rollback_refused_immediate'
                stats[key_name] += 1
            value = exposure(signer, public_key)
            stats['max_exposure_sat'] = max(stats['max_exposure_sat'], value)
            stats['over_cap'] += value > CAP
    return stats


def main():
    buffer = io.StringIO()
    with contextlib.redirect_stdout(buffer):
        t395.main()
    baseline = json.loads(buffer.getvalue().strip().splitlines()[-1])
    check(baseline['reserved_sat'] == CAP and baseline['provider_calls_on_reopen'] == 0,
          'Turn 395 baseline no longer reproduces')

    key = hashlib.sha256(b'Sitoshi red-team PUBLIC fixture device key').digest()
    with oqs.Signature('ML-DSA-44') as provider:
        public_key = provider.generate_keypair()
        unkeyed = audit_store(UnkeyedStore, provider, public_key)
        hardened = audit_store(lambda: HardenedStore(key), provider, public_key)
        crashes = crash_enumeration(key, provider, public_key)

    check(unkeyed['A_replay_wins'] == 3 and unkeyed['A_exposure_sat'] == 3000 + 4 * 7280,
          'Turn 395 replay result changed')
    check(unkeyed['B_forged_draw_sat'] == CAP and unkeyed['B_exposure_sat'] == 2 * CAP,
          'Turn 395 forgery result changed')
    check(unkeyed['C_overflow'] == 'commit_unencodable_wallet_bricked' and unkeyed['C_overflow_persists'],
          'Turn 395 overflow result changed')
    check(unkeyed['D_active_erase_draw_sat'] == 0 and unkeyed['D_exposure_sat'] == CAP,
          'single active-slot erase should not reopen budget')
    check(unkeyed['E_pairs_over_cap'] > 0, 'expected slot-pair breaches on Turn 395 ledger')

    check(hardened['A_replay_wins'] == 0 and hardened['A_exposure_sat'] == CAP, 'hardened replay breach')
    check(hardened['B_forged_draw_sat'] == 0 and hardened['B_exposure_sat'] == CAP, 'hardened forgery breach')
    check(hardened['C_overflow'] == 'refused_by_cap' and hardened['C_exposure_sat'] == CAP, 'hardened overflow')
    check(hardened['D_active_erase_draw_sat'] == 0 and hardened['D_exposure_sat'] == CAP, 'hardened erase')
    check(hardened['E_pairs_over_cap'] == 0 and hardened['E_worst_exposure_sat'] == CAP, 'hardened pair breach')
    check(hardened['honest_counter_writes'] == 2, 'expected one counter write per approval')
    check(crashes['over_cap'] == 0 and crashes['max_exposure_sat'] <= CAP, 'hardened crash breach')
    check(crashes['honest_restart_ok'] == crashes['crash_points'], 'honest restart failed')
    check(crashes['rollback_refused_after_restart'] > 0, 'counter never blocked a post-restart rollback')

    print(json.dumps({
        'schema': 'sitoshi/redteam/sweep-flash-rollback/1',
        'cap_sat': CAP,
        'turn395_baseline_reproduced': True,
        'turn395_unkeyed': unkeyed,
        'hardened_hmac_counter': hardened,
        'hardened_crash_enumeration': crashes,
        'required_rule': 'Seal each snapshot with HMAC-SHA256 under a device key; keep a monotonic counter outside the slots; raise it to the reservation generation after the reservation commits and before calling the signer; refuse any snapshot whose generation is below the counter.',
        'scope': 'Ordered single-writer flash model, unit-boundary tears only, adversary may write any flash bytes but cannot read the device key or lower the counter; synthetic approval messages; counter endurance and real hardware outside scope.'
    }, sort_keys=True))


if __name__ == '__main__':
    main()
