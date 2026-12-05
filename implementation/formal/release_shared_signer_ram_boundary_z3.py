"""Reconcile the stack mapping in Turn 581 with the shared-budget layout in Turn 584."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
PAGE = 4096
TESTED_FALCON_STACK = 65536
MESSAGE = hashlib.sha256(b'Sitoshi shared signer budget readback').digest()
MARKER = '// release-editor: shared signer budget, turns 581 and 584'
# The two SLH names identify the pure SHA2-128s interface across provider builds.
SCHEMES = {
    'Falcon-padded-512': (('Falcon-padded-512',), 897, 666),
    'ML-DSA-44': (('ML-DSA-44',), 1312, 2420),
    'SLH-DSA-SHA2-128s': (('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'), 32, 7856),
}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def encoded_layout(label, definition, enabled):
    aliases, expected_pk, expected_sig = definition
    name = next((alias for alias in aliases if alias in enabled), None)
    require(name is not None, f'{label} unavailable in the enabled liboqs mechanisms')
    with oqs.Signature(name) as signer:
        public = signer.generate_keypair()
        secret_bytes = len(signer.export_secret_key())
        signature = signer.sign(MESSAGE)
    with oqs.Signature(name) as verifier:
        require(verifier.verify(MESSAGE, signature, public), f'{label} signature failed')
        changed = bytes([MESSAGE[0] ^ 1]) + MESSAGE[1:]
        require(not verifier.verify(changed, signature, public), f'{label} accepted changed message')
    require((len(public), len(signature)) == (expected_pk, expected_sig), f'{label} wire lengths changed')
    caller_bytes = len(public) + secret_bytes + len(MESSAGE) + len(signature)
    mapped = ((caller_bytes + PAGE - 1) // PAGE) * PAGE
    return {'provider': name, 'pk_bytes': len(public), 'sk_bytes': secret_bytes,
            'message_bytes': len(MESSAGE), 'signature_bytes': len(signature),
            'caller_bytes': caller_bytes, 'caller_mapping_bytes': mapped,
            'stack_available_at_64_kib': 65536 - mapped}


def check(name, constraints, expected):
    solver = z3.Solver()
    solver.add(*constraints)
    actual = solver.check()
    require(actual == expected, f'{name} expected {expected}, got {actual}')
    return str(actual)


def prove_boundary(falcon):
    caller, pages, stack, budget = z3.Ints('caller pages stack budget')
    rounded = ((caller + PAGE - 1) / PAGE) * PAGE
    mapped = falcon['caller_mapping_bytes']
    total = TESTED_FALCON_STACK + mapped
    available = falcon['stack_available_at_64_kib']
    require(0 < available < TESTED_FALCON_STACK, 'unexpected Falcon caller mapping')
    feasible = [pages >= 0, pages * PAGE >= falcon['caller_bytes'],
                stack >= TESTED_FALCON_STACK, budget >= pages * PAGE + stack]
    proofs = {
        'rounding reserves enough bytes': check('underallocation', [caller > 0, rounded < caller], z3.unsat),
        'one fewer page cannot hold the caller bytes': check('nonminimal rounding', [caller > 0, rounded - PAGE >= caller], z3.unsat),
        'smaller shared budget cannot preserve the tested mapping': check('smaller budget', feasible + [budget < total], z3.unsat),
        'minimum shared budget is attainable in this layout': check('attainable budget', feasible + [budget == total], z3.sat),
    }
    # Two possible stack requirements consistent with a successful 65,536-byte mapping.
    # Neither witness is a measurement of the stack high-water mark.
    need = z3.Int('stack_requirement')
    observed = [need > 0, need <= TESTED_FALCON_STACK]
    proofs['stack-only observation permits a fit in the smaller mapping'] = check('fit', observed + [need == available], z3.sat)
    proofs['same observation permits a one-byte shortfall'] = check('shortfall', observed + [need == available + 1], z3.sat)
    return total, proofs


def archive_text(layouts, total):
    rows = []
    for label, row in layouts.items():
        rows.append(f"- {label} uses {row['caller_bytes']:,} encoded caller bytes. Its caller mapping takes {row['caller_mapping_bytes']:,} bytes and leaves {row['stack_available_at_64_kib']:,} bytes for the stack in a 64 KiB budget.")
    return '\n'.join([MARKER, '== Signer memory under a shared budget', '',
        'Turn 581 verified three Falcon trials with a provisioned key and three with key generation on the worker. Both workflows passed on a 65,536-byte Linux stack mapping. Turn 584 placed caller buffers and the worker stack in a shared budget.', '',
        'The release replay generated a keypair and verified a signature over a 32-byte message for each scheme. The accounting below packs the two encoded keys, the message and one signature into a caller mapping rounded up to 4,096-byte pages.', '',
        *rows, '',
        f'For Falcon, {total:,} bytes is the smallest combined allocation that preserves the full stack mapping tested in Turn 581. Z3 checked feasibility at that boundary and ruled out every smaller allocation under this layout. The smallest stack the implementation actually needs depends on its high-water mark. The budget calculation excludes provider heap, firmware and other device memory. Falcon remains under review for physical-wallet RAM and leakage.', '',
        '=== Sweep fee display under review', '',
        'SIT-BIP-0102 R5.4 remains the adopted v0.4 rule. In Turn 585, the earlier fee display counted 4, 4 and 3 usable fees for the partial-input, child-fee and changed-size fixtures respectively. The replacement model admitted 2 in each fixture. The R5.7 candidate still needs a Bitcoin Core 28 replay of these cases.', ''])


def private_archive(section):
    original = DRAFT.read_bytes()
    addition = section.encode('utf-8')
    if MARKER.encode() in original:
        require(original.count(MARKER.encode()) == 1 and addition in original, 'existing archival section differs')
        candidate = original
    else:
        candidate = original + b'\n\n' + addition
    with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as staged:
        path = Path(staged.name)
        staged.write(candidate)
    try:
        with tempfile.TemporaryDirectory() as temp:
            pdf = Path(temp) / 'private.pdf'
            result = subprocess.run(['typst', 'compile', '--root', str(ROOT), str(path), str(pdf)], cwd=ROOT, capture_output=True, text=True)
            require(result.returncode == 0, result.stderr[-4000:])
            with pdf.open('rb') as compiled:
                require(compiled.read(5) == b'%PDF-', 'private build produced no PDF')
        require(DRAFT.read_bytes() == original, 'archival draft changed during the private build')
        if candidate != original:
            shutil.copymode(DRAFT, path)
            os.replace(path, DRAFT)
        return hashlib.sha256(candidate).hexdigest()
    finally:
        path.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', action='store_true')
    args = parser.parse_args()
    require(os.sysconf('SC_PAGE_SIZE') == PAGE, 'host page size differs from the archived fixture')
    enabled = set(oqs.get_enabled_sig_mechanisms())
    layouts = {name: encoded_layout(name, definition, enabled) for name, definition in SCHEMES.items()}
    slh = layouts['SLH-DSA-SHA2-128s']
    require((slh['caller_bytes'], slh['caller_mapping_bytes'], 262144 - slh['caller_mapping_bytes']) == (7984, 8192, 253952), 'Turn 584 SLH layout failed to reproduce')
    total, proofs = prove_boundary(layouts['Falcon-padded-512'])
    receipt = {'result': 'PASS', 'layouts': layouts, 'falcon_budget_preserving_tested_stack': total,
               'z3': proofs, 'scope': 'encoded caller buffers and allocated Linux stack',
               'device_high_water_measured': False, 'leakage_measured': False}
    if args.archive:
        receipt['privately_compiled_source_sha256'] = private_archive(archive_text(layouts, total))
    print(json.dumps(receipt, sort_keys=True))


if __name__ == '__main__':
    main()
