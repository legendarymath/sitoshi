"""Verify the MAYO-2/Falcon field-byte crossover for heterogeneous key reuse."""
import argparse
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import tempfile

import oqs
import z3

ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PUBLIC = ROOT / 'specs/releases/Sitoshi-PQ-BTC-v0.9.pdf'
PUBLIC_HASH = '54a65b95af6fbf082975a3274d6ab36d9cc1a58a7879c61180bd5f44a52ad681'
MAYO = 'MAYO-2'
FALCON = 'Falcon-padded-512'
HEADING = '== Distinct keys in a MAYO-2 and Falcon payment batch'


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def field(data):
    n = len(data)
    if n < 253:
        return bytes([n]) + data
    for tag, width in ((253, 2), (254, 4), (255, 8)):
        if n < 1 << (8 * width):
            return bytes([tag]) + n.to_bytes(width, 'little') + data
    raise ValueError('field too long')


def measure(scheme, assignments, case):
    distinct = sorted(set(assignments))
    require(distinct == list(range(len(distinct))), 'unexpected key indices')
    shared = bytearray()
    repeated = bytearray()
    shared_prefix = [0] * len(assignments)
    key_sizes = set()
    sig_sizes = set()
    keys = set()
    # Sign by key so just one secret-key context is live at a time. Assemble
    # fields below in payment order, preserving the actual first-use position.
    records = [None] * len(assignments)
    for key_index in distinct:
        with oqs.Signature(scheme) as signer:
            pk = signer.generate_keypair()
            keys.add(pk)
            pk_field = field(pk)
            key_sizes.add(len(pk_field))
            for pos, owner in enumerate(assignments):
                if owner != key_index:
                    continue
                msg = hashlib.sha256(f'Sitoshi/key-crossover/{case}/{pos}/{owner}'.encode()).digest()
                sig = signer.sign(msg)
                require(signer.verify(msg, sig, pk), f'{scheme} signature failed')
                if pos == 0:
                    altered = bytes([msg[0] ^ 1]) + msg[1:]
                    require(not signer.verify(altered, sig, pk), 'changed payment verified')
                sig_field = field(sig)
                sig_sizes.add(len(sig_field))
                records[pos] = (pk_field, sig_field)
    require(len(keys) == len(distinct), 'duplicate public key in fixture')
    require(len(key_sizes) == len(sig_sizes) == 1, 'variable framed field length')
    seen = set()
    for pos, (owner, (pk_field, sig_field)) in enumerate(zip(assignments, records)):
        repeated.extend(pk_field)
        repeated.extend(sig_field)
        if owner not in seen:
            shared.extend(pk_field)
            seen.add(owner)
        shared.extend(sig_field)
        shared_prefix[pos] = len(shared)
    return {'key_field': key_sizes.pop(), 'sig_field': sig_sizes.pop(),
            'shared_bytes': len(shared), 'repeated_bytes': len(repeated),
            'shared_prefix': shared_prefix, 'shared_sha256': sha(shared)}


def prove(key_cost, sig_saving, mayo, falcon):
    n, k = z3.Ints('payments distinct_keys')
    domain = [n >= 1, k >= 1, k <= n]
    mayo_bytes = k * mayo['key_field'] + n * mayo['sig_field']
    falcon_bytes = k * falcon['key_field'] + n * falcon['sig_field']
    # Including the minus one preserves strict inequality at an exact tie.
    last_winning_k = (n * sig_saving - 1) / key_cost
    checked = []
    def exclude(label, proposition):
        solver = z3.Solver()
        solver.add(*domain, proposition)
        verdict = solver.check()
        require(verdict == z3.unsat, f'{label} returned {verdict}')
        checked.append(label)
    exclude('strict_crossover', (mayo_bytes < falcon_bytes) != (k <= last_winning_k))
    exclude('tie', (mayo_bytes == falcon_bytes) != (k * key_cost == n * sig_saving))
    exclude('repeat_every_key', z3.And(k == n, mayo_bytes <= falcon_bytes))
    divisor = math.gcd(sig_saving, key_cost)
    tie_keys, tie_payments = sig_saving // divisor, key_cost // divisor
    require(1 <= tie_keys <= tie_payments, 'tie lies outside payment domain')
    require(tie_keys * key_cost == tie_payments * sig_saving, 'tie arithmetic')
    return checked, tie_keys, tie_payments


def run_panel():
    first = {s: measure(s, [0] * 5, 'single-key') for s in (MAYO, FALCON)}
    mayo, falcon = first[MAYO], first[FALCON]
    comparisons = [a < b for a, b in zip(mayo['shared_prefix'], falcon['shared_prefix'])]
    require(comparisons == [False, False, False, False, True], 'Turn 1905 crossover mismatch')
    key_cost = mayo['key_field'] - falcon['key_field']
    sig_saving = falcon['sig_field'] - mayo['sig_field']
    require(0 < sig_saving < key_cost, 'unexpected measured tradeoff')
    checks, tie_k, tie_n = prove(key_cost, sig_saving, mayo, falcon)
    n = 32
    last = (n * sig_saving - 1) // key_cost
    require(1 <= last < n, 'missing interior boundary')
    rows = []
    for k in (last, last + 1):
        orders = {'even': [i % k for i in range(n)],
                  'concentrated': list(range(k)) + [0] * (n - k)}
        require(orders['even'] != orders['concentrated'], 'layouts coincide')
        for layout, assignments in orders.items():
            case = f'{n}/{k}/{layout}'
            actual = {s: measure(s, assignments, case) for s in (MAYO, FALCON)}
            for s, row in actual.items():
                p, t = first[s]['key_field'], first[s]['sig_field']
                require((row['key_field'], row['sig_field']) == (p, t), 'field lengths changed')
                require(row['shared_bytes'] == k * p + n * t, 'shared serialization mismatch')
                require(row['repeated_bytes'] == n * (p + t), 'repeated serialization mismatch')
            delta = actual[MAYO]['shared_bytes'] - actual[FALCON]['shared_bytes']
            require((delta < 0) == (k == last), 'wrong empirical boundary')
            rows.append({'keys': k, 'layout': layout, 'mayo_minus_falcon_bytes': delta,
                         'measured': {s: {key: value for key, value in row.items() if key != 'shared_prefix'}
                                      for s, row in actual.items()}})
    return {'single_key': first, 'extra_bytes_per_distinct_key': key_cost,
            'saved_bytes_per_signature': sig_saving, 'tie_keys': tie_k,
            'tie_payments': tie_n, 'payments': n, 'last_winning_keys': last,
            'first_nonwinning_keys': last + 1, 'rows': rows, 'z3_unsat': checks}


def archive_text(r):
    a, b = (r['single_key'][s] for s in (MAYO, FALCON))
    left, right = r['rows'][0], r['rows'][2]
    return '\n'.join([HEADING, '',
        'Turn 1905 compared payments sharing one disclosed key. A batch may also contain keys used only once. Count each distinct public key on its first use and each signature on every payment. Include the Bitcoin CompactSize length of each field. The comparison assumes both algorithms use the same payment order and the same reference encoding.', '',
        f"The stock MAYO-2 key and signature fields occupy {a['key_field']:,} and {a['sig_field']:,} bytes. Falcon-padded-512 uses {b['key_field']:,} and {b['sig_field']:,} bytes. Each distinct MAYO-2 key costs an extra {r['extra_bytes_per_distinct_key']:,} bytes, and each signature saves {r['saved_bytes_per_signature']:,} bytes. The first strict saving with one key occurs at five payments.", '',
        f"MAYO-2 uses fewer bytes exactly when the fraction of distinct keys per payment is below `{r['tie_keys']}/{r['tie_payments']}`. At equality the field totals match. For {r['payments']} payments, {left['keys']} distinct keys save {-left['mayo_minus_falcon_bytes']:,} bytes and {right['keys']} distinct keys cost an extra {right['mayo_minus_falcon_bytes']:,} bytes. Fresh signed fixtures gave the same totals with evenly distributed key use and with all repeat uses assigned to one key.", '',
        'Z3 checked the strict crossover, exact tie and repeated-disclosure control for all positive payment counts and feasible distinct-key counts at the measured field lengths. These totals cover public-key and signature fields. Whole-transaction weight, verification work, wallet privacy and MAYO consensus admission require separate evidence.'
    ])


def check_archive(section, install):
    require(sha(PUBLIC.read_bytes()) == PUBLIC_HASH, 'public v0.9 digest mismatch')
    before = DRAFT.read_bytes()
    text = before.decode('utf-8')
    if HEADING in text:
        require(text.count(HEADING) == 1 and section in text, 'existing archival section differs')
        candidate = before
    else:
        candidate = before + ('\n\n' + section + '\n').encode('utf-8')
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        pdf = Path(tmp) / 'draft.pdf'
        # A sibling source preserves relative includes and asset paths.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as f:
            source = Path(f.name)
            f.write(candidate)
        try:
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(source), str(pdf)],
                           cwd=ROOT, check=True, timeout=90)
            with pdf.open('rb') as f:
                require(f.read(5) == b'%PDF-', 'Typst output header mismatch')
            require(DRAFT.read_bytes() == before, 'draft changed during build')
            if install and candidate != before:
                os.chmod(source, DRAFT.stat().st_mode & 0o777)
                os.replace(source, DRAFT)
        finally:
            source.unlink(missing_ok=True)
    return {'candidate_sha256': sha(candidate), 'installed': DRAFT.read_bytes() == candidate,
            'public_v09_sha256': PUBLIC_HASH}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--archive', action='store_true', help='install the checked archival section')
    args = parser.parse_args()
    panel = run_panel()
    archive = check_archive(archive_text(panel), args.archive)
    require(not args.archive or archive['installed'], 'archival installation failed')
    print(json.dumps({'status': 'PASS', 'vote': 'WORKING', 'panel': panel,
                      'archive': archive, 'z3_version': z3.get_version_string()}, sort_keys=True))


if __name__ == '__main__':
    main()
