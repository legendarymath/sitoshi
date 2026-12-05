"""Replay the CR-R4 release evidence and install the verified private draft."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
MIGRATION = 'implementation/formal/migration_destination_binding_z3.py'
FIRST_USE = 'implementation/formal/first_use_input_budget_z3.py'
DOMAIN = 'implementation/formal/redteam_r610_digest_domain_z3.py'
WALLET = 'implementation/crypto/migration_exact_fee_approval.py'
BROADCAST = 'specs/drafts/sit_commit_reveal_r4_broadcast_rule.py'
PINS = {
    MIGRATION: 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    FIRST_USE: '92b1a84dc4df9c2a4f3b75f4096142945464659f2f38c5cf0a2e7447e143019b',
    DOMAIN: 'fecde7591d6a1c312ff71836b18423fe1bda5c5f78c71ed5f53479c709418736',
    WALLET: '4a88c3938e42fb72ceb14c6c205ac62043b292250257123a24b3882665a0897f',
    BROADCAST: 'e3afb35757fc2844446f947a1158ec123a50c5751b5785278d5057878676a6c2',
}
REFUSALS = {
    'different_marker', 'different_owner_budget', 'different_parent_witness',
    'different_reviewed_destination', 'extra_input', 'extra_output',
    'missing_approved_coin', 'no_fee_override_approval', 'nonzero_output',
    'wrong_anchor_index',
}
MARKER = '// release-evidence: CR-R4 turns 286-289'
SECTION = '''// release-evidence: CR-R4 turns 286-289
= Migration wallet approval and tapleaf verification

The v0.2 research profile adopts CR-R4 for the tested C+2016 migration path. The wallet checks the funding coins, signed parent including its witness, destination, committed reserve and exact child against the owner's approval. The child spends the specified P2A outpoint and has one zero-value `OP_RETURN` output. Only the reviewed package with an explicitly approved fee equal to the reserve qualifies for `maxfeerate=0`.

In Turn 286 a second Bitcoin Core 28 node using default relay policy received the package and mined it. For the 100 BTC fixture the 65 vB child paid 14,335,151 sat and the parent paid zero. Turn 287 independently measured the same fees and stopped ten altered or unauthorized cases before submission. A changed parent witness preserved the txid and invalidated wallet approval. These classical regtest fixtures establish wallet and relay behavior. Migration still assumes the commitment matures in time and the owner can obtain relay and confirmation.

For SIT-BIP-0002 R6.10, Turn 289 compared 4,560 pairs of modeled signing-message layouts. Length distinguished 4,476 pairs. Z3 excluded equality for the other 84 pairs and for 14 algorithm-binding cases. Both deliberately weakened controls were satisfiable. This result distinguishes the modeled preimages. Digest separation also relies on the collision resistance of SHA-256.

The independent field-sensitivity check exercised 287 cases across seven hash types with and without an annex. Turn 282 supplied 30 transaction vectors, four with valid signatures. Native acceptance still requires an expected digest for each of the 14 reachable combinations and independent spend verdicts from serialized transaction, prevout and witness data. The council retains the public v0.1 release pending those checks.
'''


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, detail):
    if not condition:
        raise RuntimeError(detail)


def run(args, cwd, env):
    result = subprocess.run(args, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=300, check=False)
    require(result.returncode == 0, f'{args!r}\n{result.stdout[-5000:].decode(errors="replace")}')
    return result.stdout


def wallet_receipt(output):
    decoder = json.JSONDecoder()
    for offset, char in enumerate(output):
        if char != '{':
            continue
        try:
            obj, _ = decoder.raw_decode(output, offset)
        except ValueError:
            continue
        if isinstance(obj, dict) and 'refused_submit_calls' in obj and 'mempool_fees_sat' in obj:
            return obj
    raise RuntimeError('Missing structured CR-R4 wallet receipt')


def install(candidate, original):
    live = ROOT / DRAFT
    require(live.read_bytes() == original, 'Draft changed during replay. Retry on the new revision.')
    if candidate == original:
        return
    with tempfile.NamedTemporaryFile(dir=live.parent, delete=False) as staging:
        pending = Path(staging.name)
        try:
            staging.write(candidate)
            staging.flush()
            os.fsync(staging.fileno())
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    try:
        shutil.copymode(live, pending)
        require(live.read_bytes() == original, 'Concurrent draft edit detected')
        os.replace(pending, live)
    finally:
        pending.unlink(missing_ok=True)


def main():
    original = (ROOT / DRAFT).read_bytes()
    env = dict(os.environ, SOURCE_DATE_EPOCH='946684800', PYTHONDONTWRITEBYTECODE='1')
    with tempfile.TemporaryDirectory(prefix='sitoshi-cr-r4-release-') as directory:
        stage = Path(directory) / 'repo'
        for name in ('implementation', 'benchmarks', 'specs'):
            shutil.copytree(ROOT / name, stage / name, ignore=shutil.ignore_patterns('__pycache__'))
        require((stage / DRAFT).read_bytes() == original, 'Draft changed while taking the snapshot')
        for path, expected in PINS.items():
            require(sha((stage / path).read_bytes()) == expected, f'Source differs from cited council receipt: {path}')
        outputs = {}
        for path in (MIGRATION, FIRST_USE, DOMAIN, WALLET):
            outputs[path] = run([sys.executable, path], stage, env)
        domain_pass = 'PASS R6.10 domain: 96 layouts, 4560 pairs (4476 by length, 84 z3 unsat), alg pairs unsat=14, controls sat; sensitivity 287 checks over 14 cells'
        require(domain_pass in outputs[DOMAIN].decode(), 'Turn 289 formal receipt differs')
        wallet = wallet_receipt(outputs[WALLET].decode())
        amounts = {key: wallet[key] for key in ('funded_sat', 'reserve_sat', 'mined_fee_sat', 'mempool_fees_sat', 'coinbase_sat')}
        expected = dict(funded_sat=10000000000, reserve_sat=14335151, mined_fee_sat=14335151,
                        mempool_fees_sat=[0, 14335151], coinbase_sat=5014335151)
        require(amounts == expected, f'Fee receipt differs: {amounts!r}')
        require(wallet['core'] == '/Satoshi:28.0.0/', 'Unexpected Core version')
        require(set(wallet['refusals']) == REFUSALS and wallet['refused_submit_calls'] == 0,
                'Wallet refusal coverage differs from Turn 287')
        section = SECTION.encode()
        if MARKER.encode() in original:
            require(original.count(MARKER.encode()) == 1 and section in original, 'Conflicting archival section')
            candidate = original
        else:
            candidate = original + b'\n\n' + section
        (stage / DRAFT).write_bytes(candidate)
        pdfs = []
        for label in ('first', 'second'):
            target = Path(directory) / f'{label}.pdf'
            run(['typst', 'compile', '--root', str(stage), str(stage / DRAFT), str(target)], stage, env)
            pdfs.append(target.read_bytes())
        require(pdfs[0].startswith(b'%PDF-') and pdfs[0] == pdfs[1], 'Private builds differ or lack PDF header')
        install(candidate, original)
        print(json.dumps({'source_pins': PINS, 'replay_stdout_sha256': {k: sha(v) for k, v in outputs.items()},
                          'wallet': amounts, 'refusals': sorted(REFUSALS), 'refused_submit_calls': 0,
                          'domain_replay': domain_pass, 'draft_sha256': sha(candidate), 'private_builds': 2,
                          'private_pdf_bytes': len(pdfs[0]), 'private_pdf_sha256': sha(pdfs[0])}, sort_keys=True))


if __name__ == '__main__':
    main()
