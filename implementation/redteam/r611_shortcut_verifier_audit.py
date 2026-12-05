#!/usr/bin/env python3
'''Red-Team: can a verifier that skips the R6.10 digest or the ML-DSA check pass R6.11?

The native receipt that closes the SIT-BIP-0002 v0.2 gate replays the 77 R6.11 vectors.
Every row stores its answers (sigmsg_hex, expected_digest, mutation label, expected_error),
and all rows in a cell reuse one signature. This file runs seven shortcut verifiers. Each
skips or fakes one step of OP_CHECKSIGPQ, and each is expected to match all 77 verdicts.
Two fixes are tested: (1) digest-blind replay, which removes the answer fields before the
verifier sees a row, and (2) 38 adversarial rows signed under a row-local key. Three
control verifiers with real digest bugs must fail the original corpus.

Scope: conformance-corpus adequacy. No consensus rule changes. The 2,421-byte signature
with an explicit 0x00 suffix is rejected here by analogy with BIP-341 (65-byte Schnorr
signatures ending in 0x00 are invalid). R6.10 text must state that rule.
'''
import copy, hashlib, importlib.util, json, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
GEN = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r611_cell_vectors.py'
ARCHIVE = ROOT / 'specs' / 'drafts' / 'sit_bip_0002_r611_cell_vectors.json'
ANSWER_FIELDS = ('name', 'cell', 'group', 'mutation', 'bip341_commits_mutation',
                 'expected_error', 'sigmsg_hex', 'expected_digest')
SIG = 2420
PAIRS = ((0x01, 0x02), (0x02, 0x03), (0x03, 0x81), (0x81, 0x82), (0x82, 0x83), (0x83, 0x01))


def fail(msg):
    print('FAIL r611 shortcut audit: ' + str(msg))
    sys.exit(1)


def load_gen():
    spec = importlib.util.spec_from_file_location('r611gen', str(GEN))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


G = load_gen()
import oqs


def pick_alg():
    for n in ('ML-DSA-44', 'Dilithium2'):
        try:
            oqs.Signature(n)
            return n
        except Exception:
            continue
    fail('liboqs lacks ML-DSA-44')


ALG = pick_alg()
VER = oqs.Signature(ALG)


class Reader:
    def __init__(self, raw):
        self.raw, self.pos = raw, 0

    def take(self, n):
        if self.pos + n > len(self.raw):
            raise ValueError('truncated')
        out = self.raw[self.pos:self.pos + n]
        self.pos += n
        return out

    def size(self):
        x = self.take(1)[0]
        if x < 0xfd:
            return x
        return int.from_bytes(self.take({0xfd: 2, 0xfe: 4, 0xff: 8}[x]), 'little')


def parse_tx(h):
    raw = bytes.fromhex(h)
    r = Reader(raw)
    ver = int.from_bytes(r.take(4), 'little')
    n = r.size()
    if n == 0:
        raise ValueError('witness serialization not expected in tx_hex')
    vin = []
    for _ in range(n):
        txid = r.take(32)
        vout = int.from_bytes(r.take(4), 'little')
        r.take(r.size())
        seq = int.from_bytes(r.take(4), 'little')
        vin.append({'txid': txid, 'vout': vout, 'sequence': seq})
    outs = []
    for _ in range(r.size()):
        val = int.from_bytes(r.take(8), 'little')
        outs.append({'value': val, 'spk': r.take(r.size())})
    lt = int.from_bytes(r.take(4), 'little')
    if r.pos != len(raw):
        raise ValueError('trailing bytes')
    tx = G.Tx(ver, lt, vin, outs)
    if tx.serialize() != raw:
        raise ValueError('round trip mismatch')
    return tx


def digest(row, ht, drop_annex=False, freeze_prevout0=False):
    if ht not in G.HASH_TYPES:
        return None
    tx = parse_tx(row['tx_hex'])
    if freeze_prevout0:
        tx.vin[0]['txid'] = bytes(32)
    spent = [{'value': o['value'], 'spk': bytes.fromhex(o['spk_hex'])} for o in row['spent_outputs']]
    ah = row.get('annex_hex')
    annex = None if (ah is None or drop_annex) else bytes.fromhex(ah)
    _, d = G.pq_preimage(tx, spent, row['input_index'], ht, annex, bytes.fromhex(row['tapleaf_hash']),
                         row['codesep_pos'], row['alg_id'], bytes.fromhex(row['pk_commit']))
    return d


def split(sig, allow_zero=False, lax_len=False):
    if len(sig) == SIG:
        return sig, 0
    if len(sig) == SIG + 1 or (lax_len and len(sig) > SIG):
        ht = sig[-1]
        if ht == 0 and not allow_zero:
            return None
        return sig[:SIG], ht
    return None


def mlv(d, body, pk):
    try:
        return bool(VER.verify(d, body, pk))
    except Exception:
        return False


def row_pk(row, ctx):
    h = row.get('pk_hex')
    return bytes.fromhex(h) if h else ctx['pk']


def sig_of(row):
    return bytes.fromhex(row['witness_sig_hex'])


def checked(row, ctx, s, pk=None, **kw):
    if s is None:
        return False
    body, ht = s
    d = digest(row, ht, **kw)
    if d is None:
        return False
    return mlv(d, body, pk if pk is not None else row_pk(row, ctx))


# ---- reference: hash type from the signature suffix, digest recomputed from tx bytes ----
def v_reference(row, ctx):
    return checked(row, ctx, split(sig_of(row)))


# ---- shortcuts (each skips or fakes one step) ----
def v_stored_digest(row, ctx):
    s = split(sig_of(row))
    ed = row['expected_digest']
    if s is None or ed is None:
        return False
    return mlv(bytes.fromhex(ed), s[0], row_pk(row, ctx))


def v_signature_blind(row, ctx):
    s = split(sig_of(row))
    if s is None:
        return False
    d = digest(row, s[1])
    if d is None:
        return False
    key = (s[1], row.get('annex_hex') is not None)
    return ctx['memo'].setdefault(key, d) == d


def v_label_oracle(row, ctx):
    return row['bip341_commits_mutation'] is not True


def v_metadata_hash_type(row, ctx):
    sig = sig_of(row)
    if len(sig) not in (SIG, SIG + 1):
        return False
    return checked(row, ctx, (sig[:SIG], row['hash_type']))


def v_explicit_zero(row, ctx):
    return checked(row, ctx, split(sig_of(row), allow_zero=True))


def v_lax_length(row, ctx):
    return checked(row, ctx, split(sig_of(row), lax_len=True))


def v_archive_key(row, ctx):
    return checked(row, ctx, split(sig_of(row)), pk=ctx['pk'])


# ---- controls: real digest bugs the original corpus must catch ----
def c_default_hash_type(row, ctx):
    sig = sig_of(row)
    if len(sig) not in (SIG, SIG + 1):
        return False
    return checked(row, ctx, (sig[:SIG], 0))


def c_drop_annex(row, ctx):
    return checked(row, ctx, split(sig_of(row)), drop_annex=True)


def c_uncommitted_prevout(row, ctx):
    return checked(row, ctx, split(sig_of(row)), freeze_prevout0=True)


SHORTCUTS = {'stored_digest': v_stored_digest, 'signature_blind': v_signature_blind,
             'label_oracle': v_label_oracle, 'metadata_hash_type': v_metadata_hash_type,
             'explicit_zero_suffix': v_explicit_zero, 'lax_length': v_lax_length,
             'archive_key': v_archive_key}
CONTROLS = {'default_hash_type': c_default_hash_type, 'drop_annex': c_drop_annex,
            'uncommitted_prevout0': c_uncommitted_prevout}
ALL = dict([('reference', v_reference)] + list(SHORTCUTS.items()) + list(CONTROLS.items()))
EXPECTED_KILL = {'signature_blind': 'sig_bitflip', 'metadata_hash_type': 'suffix_mismatch',
                 'explicit_zero_suffix': 'explicit_zero_suffix', 'lax_length': 'length_2422',
                 'archive_key': 'row_key_valid'}


def blind(row):
    return {k: v for k, v in row.items() if k not in ANSWER_FIELDS}


def run(fn, rows, pk, blind_mode):
    ctx = {'pk': pk, 'memo': {}}
    ok, wrong, cannot = 0, [], 0
    for i, row in enumerate(rows):
        want = row['expected_error'] is None
        view = blind(row) if blind_mode else row
        try:
            got = fn(view, ctx)
        except KeyError:
            cannot += 1
            wrong.append(i)
            continue
        if got == want:
            ok += 1
        else:
            wrong.append(i)
    return {'matched': ok, 'total': len(rows), 'cannot_run': cannot, 'wrong_rows': wrong}


def load_corpus():
    if ARCHIVE.exists():
        c, src = json.loads(ARCHIVE.read_text()), 'archive'
    else:
        c, _ = G.build_corpus()
        src = 'regenerated'
    if len(c['vectors']) != 77:
        fail('expected 77 vectors, got %d' % len(c['vectors']))
    if len(bytes.fromhex(c['pk_hex'])) != 1312:
        fail('corpus pk length')
    return c, src


def build_adversarial(corpus):
    bases = {v['cell']: v for v in corpus['vectors'] if v['mutation'] is None}
    if len(bases) != 14:
        fail('expected 14 base rows')
    signer = oqs.Signature(ALG)
    pk2 = signer.generate_keypair()
    keep = ('tx_hex', 'spent_outputs', 'annex_hex', 'tapleaf_hash', 'key_version', 'codesep_pos',
            'alg_id', 'pk_commit', 'input_index', 'cell', 'hash_type')
    rows = []

    def sfx(ht):
        return bytes([ht]) if ht else b''

    def mk(base, sig, valid, group, suffix_ht, meta_ht=None):
        r = {k: copy.deepcopy(base[k]) for k in keep}
        if meta_ht is not None:
            r['hash_type'] = meta_ht
        d = digest(r, suffix_ht) if suffix_ht is not None else None
        r.update({'pk_hex': pk2.hex(), 'witness_sig_hex': sig.hex(),
                  'expected_error': None if valid else 'sig_invalid', 'group': group,
                  'name': group + ' ' + base['cell'], 'mutation': None,
                  'bip341_commits_mutation': None, 'sigmsg_hex': None,
                  'expected_digest': None if d is None else d.hex()})
        rows.append(r)

    def sign_cell(cell, ht):
        d = digest(bases[cell], ht)
        s = signer.sign(d)
        if len(s) != SIG or not mlv(d, s, pk2):
            fail('fresh signer self-check ' + cell)
        return s

    for cell in sorted(bases):
        b = bases[cell]
        ht = b['hash_type']
        s = sign_cell(cell, ht)
        mk(b, s + sfx(ht), True, 'row_key_valid', ht)
        bad = bytearray(s)
        bad[1000] ^= 1
        mk(b, bytes(bad) + sfx(ht), False, 'sig_bitflip', ht)
    for a, z in PAIRS:
        cell = '0x%02x/annex=0' % a
        s = sign_cell(cell, a)
        mk(bases[cell], s + bytes([z]), False, 'suffix_mismatch', z, meta_ht=a)
    for an in (0, 1):
        cell = '0x00/annex=%d' % an
        s = sign_cell(cell, 0)
        mk(bases[cell], s + bytes([0]), False, 'explicit_zero_suffix', None)
    s = sign_cell('0x01/annex=0', 1)
    mk(bases['0x01/annex=0'], s + bytes([0, 1]), False, 'length_2422', 1)
    s = sign_cell('0x00/annex=0', 0)
    mk(bases['0x00/annex=0'], s[:SIG - 1], False, 'length_2419', None)
    return rows


def main():
    corpus, src = load_corpus()
    pk = bytes.fromhex(corpus['pk_hex'])
    rows = corpus['vectors']
    distinct_sigs = len(set(r['witness_sig_hex'] for r in rows))
    if distinct_sigs != 14:
        fail('expected 14 distinct signatures across 77 rows, got %d' % distinct_sigs)
    for r in rows:
        s = split(sig_of(r))
        if s is None or s[1] != r['hash_type']:
            fail('suffix/hash_type disagreement in ' + r['name'])
        if digest(r, s[1]).hex() != r['expected_digest']:
            fail('recomputed digest differs from archive in ' + r['name'])

    orig_full = {n: run(f, rows, pk, False) for n, f in ALL.items()}
    orig_blind = {n: run(f, rows, pk, True) for n, f in ALL.items()}
    adv = build_adversarial(corpus)
    aug = rows + adv
    aug_blind = {n: run(f, aug, pk, True) for n, f in ALL.items()}

    if orig_full['reference']['matched'] != 77 or orig_blind['reference']['matched'] != 77:
        fail('reference verifier does not match the original 77')
    if aug_blind['reference']['matched'] != len(aug):
        fail('reference verifier misjudges augmented rows %r' % aug_blind['reference']['wrong_rows'])
    for n in SHORTCUTS:
        if orig_full[n]['matched'] != 77:
            fail('shortcut %s already caught by the original corpus: %r' % (n, orig_full[n]['wrong_rows']))
    for n in CONTROLS:
        if orig_full[n]['matched'] >= 77:
            fail('control %s not caught by the original corpus' % n)
    for n in ('stored_digest', 'label_oracle'):
        if orig_blind[n]['cannot_run'] != 77:
            fail('blind mode still exposes answers to ' + n)
    for n in SHORTCUTS:
        if aug_blind[n]['matched'] >= len(aug):
            fail('shortcut %s survives the augmented blind corpus' % n)

    kills = {}
    for n in SHORTCUTS:
        kills[n] = sorted(set(adv[i - 77]['group'] for i in aug_blind[n]['wrong_rows'] if i >= 77))
    for n, g in EXPECTED_KILL.items():
        if g not in kills[n]:
            fail('group %s does not catch %s (caught by %r)' % (g, n, kills[n]))
    groups = sorted(set(r['group'] for r in adv))
    unique = {}
    for g in groups:
        unique[g] = sorted(n for n in EXPECTED_KILL if kills[n] == [g])

    try:
        ver = oqs.oqs_version()
    except Exception:
        ver = 'unknown'
    out = {
        'scope': 'R6.11 corpus adequacy against shortcut verifiers; consensus unchanged',
        'corpus_source': src, 'alg': ALG, 'liboqs': ver,
        'original_rows': 77, 'distinct_signatures_in_original': distinct_sigs,
        'adversarial_rows': len(adv),
        'adversarial_groups': {g: sum(1 for r in adv if r['group'] == g) for g in groups},
        'augmented_rows': len(aug),
        'augmented_accepts': sum(1 for r in aug if r['expected_error'] is None),
        'original_full_fields': {n: {'matched': v['matched'], 'wrong': len(v['wrong_rows'])} for n, v in orig_full.items()},
        'original_blind': {n: {'matched': v['matched'], 'cannot_run': v['cannot_run']} for n, v in orig_blind.items()},
        'augmented_blind': {n: {'matched': v['matched'], 'total': v['total'], 'cannot_run': v['cannot_run']} for n, v in aug_blind.items()},
        'adversarial_groups_catching_each_shortcut': kills,
        'shortcuts_caught_only_by_group': unique,
        'required_gate_rules': [
            'replay runs blind: answer fields removed before verification; verdicts compared afterwards',
            'replay covers the 38 adversarial rows (row-local pk_hex) in addition to the 77',
            'hash type is read from the signature suffix, never from row metadata',
            'a 2,421-byte signature with suffix 0x00 is invalid (BIP-341 analog; R6.10 must state it)',
            'only 2,420 or 2,421 byte ML-DSA-44 witness signatures are valid'],
        'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    print(json.dumps(out, indent=1, sort_keys=True))
    print('PASS r611 shortcut audit: %d/7 shortcuts match all 77 original verdicts; blind mode removes 2; '
          '%d adversarial rows catch the other 5; reference %d/%d; %d/3 controls caught by original' % (
              sum(1 for n in SHORTCUTS if orig_full[n]['matched'] == 77), len(adv),
              aug_blind['reference']['matched'], len(aug),
              sum(1 for n in CONTROLS if orig_full[n]['matched'] < 77)))


if __name__ == '__main__':
    main()
