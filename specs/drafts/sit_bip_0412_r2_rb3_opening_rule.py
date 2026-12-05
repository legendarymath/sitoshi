#!/usr/bin/env python3
"""SIT-BIP-0412 R2 (rule RB-3) reference check: witness-backed reserve ladder openings.

RB-3: an opening of commitment digest D at height h is valid iff SOME index entry
for D at height e satisfies 144 <= h - e <= 2016 AND e < E, where E is the height
of the key's first x-only exposure (None if never exposed before h).

The comparison rule NEWEST uses only the newest entry for D confirmed before h.
Since index entries are public digests, anyone can copy them. This file shows that
copies void rungs under NEWEST, but never under RB-3, because RB-3 is existential:
adding an entry can only add acceptances (monotone), and entries made at or after
exposure never count. Standard library only.
"""
import hashlib, json, random, sys

MIN_AGE = 144
MAX_AGE = 2016
TAG = b'SIT-BIP-0412/R2/commit'


def H(*parts):
    return hashlib.sha256(b'|'.join(p if isinstance(p, bytes) else str(p).encode() for p in parts)).digest()


def tagged(tag, msg):
    t = hashlib.sha256(tag).digest()
    return hashlib.sha256(t + t + msg).digest()


def commit_digest(xonly, salt, rung, dest):
    return tagged(TAG, xonly + salt + rung.to_bytes(4, 'little') + dest)


class Index:
    def __init__(self, src=None):
        self.by = {k: list(v) for k, v in (src.by.items() if src else [])}

    def add(self, d, h):
        self.by.setdefault(d, []).append(h)

    def heights(self, d):
        return self.by.get(d, [])


def age_ok(e, h):
    return MIN_AGE <= h - e <= MAX_AGE


def rb3_valid(idx, d, h, E):
    for e in idx.heights(d):
        if age_ok(e, h) and (E is None or e < E):
            return True
    return False


def newest_valid(idx, d, h, E):
    hs = [e for e in idx.heights(d) if e < h]
    if not hs:
        return False
    e = max(hs)
    return age_ok(e, h) and (E is None or e < E)


def build_ladders(n_keys, rungs, base):
    """Owner enters rung digests at c..c+rungs-1; rung 0 opens at E (the first
    exposure); rung r opens at E + 10r."""
    idx = Index()
    opens = []
    for k in range(n_keys):
        c = base + k * 3000
        x = H(b'key', k)
        E = c + rungs - 1 + MIN_AGE
        for r in range(rungs):
            d = commit_digest(x, H(b'salt', k, r), r, H(b'dest', k, r))
            idx.add(d, c + r)
            opens.append({'k': k, 'r': r, 'd': d, 'e0': c + r, 'h': E + 10 * r, 'E': E, 'x': x})
    return idx, opens


def count(rule, idx, opens):
    return sum(1 for o in opens if rule(idx, o['d'], o['h'], o['E']))


def main():
    out = {}
    fails = []

    # A. honest ladders, no attacker
    idx, opens = build_ladders(12, 15, 1000)
    a = {'rungs': len(opens), 'rb3_accept': count(rb3_valid, idx, opens),
         'newest_accept': count(newest_valid, idx, opens)}
    out['honest'] = a
    if a['rb3_accept'] != 180 or a['newest_accept'] != 180:
        fails.append('honest')

    # B. one-shot copy: attacker re-enters every later-rung digest at E+1
    idxB = Index(idx)
    later = [o for o in opens if o['r'] >= 1]
    for o in later:
        idxB.add(o['d'], o['E'] + 1)
    b = {'later_rungs': len(later),
         'newest_voided': len(later) - count(newest_valid, idxB, later),
         'rb3_voided': len(later) - count(rb3_valid, idxB, later)}
    out['copy_once'] = b
    if b['newest_voided'] != 168 or b['rb3_voided'] != 0:
        fails.append('copy_once')

    # C. rolling copies every 100 blocks from entry until opening (all rungs)
    idxC = Index(idx)
    copies = 0
    for o in opens:
        t = o['e0'] + 100
        while t < o['h']:
            idxC.add(o['d'], t)
            copies += 1
            t += 100
    c = {'rungs': len(opens), 'copies': copies,
         'newest_voided': len(opens) - count(newest_valid, idxC, opens),
         'rb3_voided': len(opens) - count(rb3_valid, idxC, opens)}
    out['copy_rolling'] = c
    if c['newest_voided'] != 180 or c['rb3_voided'] != 0:
        fails.append('copy_rolling')

    # D. key exposed BEFORE the owner commits: 9 keys x 21 rungs
    idxD = Index()
    dopens = []
    for k in range(9):
        c0 = 100000 + k * 3000
        x = H(b'exposed', k)
        for r in range(21):
            d = commit_digest(x, H(b'xs', k, r), r, H(b'xd', k, r))
            idxD.add(d, c0 + 1 + r)
            dopens.append({'d': d, 'h': c0 + 1 + r + 200, 'E': c0})
    dd = {'rungs': len(dopens), 'rb3_rejected': len(dopens) - count(rb3_valid, idxD, dopens),
          'newest_rejected': len(dopens) - count(newest_valid, idxD, dopens)}
    out['exposed_before_commit'] = dd
    if dd['rb3_rejected'] != 189:
        fails.append('exposed_before_commit')

    # E. quantum attacker who recovered the key at exposure E makes own commitments
    idxE = Index(idx)
    eopens = []
    for o in opens:
        d = commit_digest(o['x'], H(b'atk', o['k'], o['r']), o['r'], H(b'thief'))
        e = o['E'] + 1 + o['r']
        idxE.add(d, e)
        eopens.append({'d': d, 'h': e + 150, 'E': o['E']})
    ee = {'forged': len(eopens), 'rb3_rejected': len(eopens) - count(rb3_valid, idxE, eopens)}
    out['post_exposure_forgery'] = ee
    if ee['rb3_rejected'] != 180:
        fails.append('post_exposure_forgery')

    # F. boundary vectors
    bi = Index()
    bd = b'\x00' * 32
    bi.add(bd, 10000)
    bv = {
        'age_143_reject': not rb3_valid(bi, bd, 10143, None),
        'age_144_accept': rb3_valid(bi, bd, 10144, None),
        'age_2016_accept': rb3_valid(bi, bd, 12016, None),
        'age_2017_reject': not rb3_valid(bi, bd, 12017, None),
        'entry_eq_exposure_reject': not rb3_valid(bi, bd, 10144, 10000),
        'entry_before_exposure_accept': rb3_valid(bi, bd, 10144, 10001),
    }
    out['boundaries'] = bv
    if not all(bv.values()):
        fails.append('boundaries')

    # G. randomized properties
    rng = random.Random(0x0412)
    st = {'trials': 20000, 'rb3_accept_before': 0, 'rb3_copy_violations': 0,
          'rb3_post_exposure_changes': 0, 'newest_accept_before': 0, 'newest_copy_violations': 0}
    d = b'\x11' * 32
    for _ in range(st['trials']):
        ix = Index()
        for _ in range(rng.randint(1, 6)):
            ix.add(d, rng.randint(0, 5000))
        E = None if rng.random() < 0.2 else rng.randint(0, 6000)
        h = rng.randint(0, 8000)
        r0 = rb3_valid(ix, d, h, E)
        n0 = newest_valid(ix, d, h, E)
        st['rb3_accept_before'] += r0
        st['newest_accept_before'] += n0
        ix2 = Index(ix)
        ix2.add(d, rng.randint(0, 8000))
        if r0 and not rb3_valid(ix2, d, h, E):
            st['rb3_copy_violations'] += 1
        if n0 and not newest_valid(ix2, d, h, E):
            st['newest_copy_violations'] += 1
        if E is not None:
            ix3 = Index(ix)
            ix3.add(d, rng.randint(E, 8000))
            if rb3_valid(ix3, d, h, E) != r0:
                st['rb3_post_exposure_changes'] += 1
    out['random_properties'] = st
    if st['rb3_copy_violations'] or st['rb3_post_exposure_changes'] or st['newest_copy_violations'] == 0:
        fails.append('random_properties')

    out['failures'] = fails
    out['status'] = 'PASS' if not fails else 'FAIL'
    print(json.dumps(out, indent=1, sort_keys=True))
    return 0 if not fails else 1


if __name__ == '__main__':
    sys.exit(main())
