import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[2]
DRAFT = Path('specs/drafts/SIT-BIP-0001.typ')
PUBLIC = Path('specs/releases/Sitoshi-PQ-BTC-v0.1.pdf')
PUBLIC_SHA = '3781941e89ac372a0b779b2d769644914f7d280ffb039cc1ebd2c37758b32018'
MIGRATION = 'implementation/formal/migration_destination_binding_z3.py'
OPERANDS = 'implementation/formal/release_oversize_accounting_z3.py'
TRANSPORT = 'implementation/crypto/migration_opening_enrolled_key_transport.py'
CHECKPOINT = 'implementation/consensus/hourglass_r22_wallet_checkpoint.py'
PINNED = {
    MIGRATION: 'adcda8c5754ce9ffb919a355131b8eedfe9843655753c1729af1fbbf2500894e',
    TRANSPORT: 'b5d93792e26e143d2dd0ac2f7b04d9ddf8bb71e03702a59f4ca0553143ac40f5',
    CHECKPOINT: '1c8329090bf86c882e39b7ea5cb782d81a328e887e536f6f8cbe23b47b3e4839',
}
BEGIN = '// BEGIN v0.2 release evidence (release_v02_evidence_replay.py)'
END = '// END v0.2 release evidence (release_v02_evidence_replay.py)'
CHAPTER = '''#pagebreak(weak: true)
= v0.2 working draft — evidence since v0.1

Public v0.1 is the released specification. At the Turn 231 cutoff the council had zero approvals and an open Red-Team veto. This chapter records the evidence available for the next decision.

== What a node charges for a PQ spend

SIT-BIP-0002 brings typed oversized signature operands, first-use disclosure, transaction-scoped key references and the verification charge into one tapleaf proposal. Turn 14 found no unpaid copy, hash or discard of oversized bytes in its bounded search. Turn 20 checked the conditional accounting invariant. A 2,420-byte ML-DSA-44 signature exceeds the ordinary 520-byte stack-element limit. OP_CAT alone cannot assemble that signature into one ordinary element under the same limit.

In Turn 58, the three-item ML-DSA reference input occupied 2,658 weight units (WU). The validator charged 3,256 WU. Referencing the key saved 1,315 relay bytes and 717 charged WU relative to disclosure in that framing. The 1,314-byte saving in Turn 41 used an earlier framing. Turn 166 supports retaining the verification charge when a spend omits the key. The compiled C++20 verifier and official JSON vectors are still release deliverables.

== Signature and wallet evidence

The tested ML-DSA-44 encoding uses a 1,312-byte public key and a 2,420-byte signature. Turn 147 checked seed expansion against liboqs for three seeds. The SHA2-128s profile uses a 32-byte public key and a 7,856-byte signature. Turn 193 obtained different bytes from two fresh signatures. To resume a transfer, a wallet identifies the saved signature and verifies the complete reply. The tested Falcon-padded-512 encoding uses a 897-byte public key and a 666-byte signature. Exact-width checks apply to that encoding. Hardware signing latency, peak memory and Falcon sampler qualification remain open.

The council rejected XMSS/LMS for recovery from a seed alone or a stale backup. In Turn 60 the wallet recovered keys but lacked evidence that its next one-time leaf was unused. The Schnorr-plus-PQ workflow was merged as wallet policy. Turn 121 preserved both approvals through a PSBT merge, while the finalized spend carried one 64-byte Schnorr signature. For BIP-360, Turn 34 measured a 43-byte funding output. Receive-policy review also requires checking the authorized leaves and their spend rules.

== What a migration receipt establishes

The migration draft sets an absolute opening deadline at C+2016. A wallet needs active-chain evidence to decide whether an opening qualified and evidence of competing openings to establish the winner. A receipt for one opening answers only the first question when it authenticates the required transaction data and height. The destination-binding formal test covers the modeled payment commitment.

Turn 221 used the SVY01 format. Its unframed opening occupied 3,801 bytes. Reconstructing it from a signature alone required the exact enrolled public key, authenticated context, reviewed payment and funding script. The fixture rejected a changed payment and an unrelated approval. Turn 216's 4,166-byte transfer used a different historical format and included a receipt. Transfer savings against that baseline require a same-format comparison. Turn 223 tested saved-proof verification and fresh retrieval separately on a pruned Bitcoin Core 28.0.0 regtest node.

== Hourglass disposition for this sprint

Freeze depth-table revisions for v0.2 and carry adaptive wallet advice forward for review. The exposed-key classification and withdrawal accounting are separate consensus questions. R20's pinned table gives 9 confirmations at zero omissions, 14 at 80, and 144 at 548. From 549 it calls for full validation. Turn 229 checked the advice for all nine published wallet vectors against the table preimage. Turn 227 reproduced the 548/549 transition across sibling regtest branches.

The changing-miner-share veto remains open. Under Turn 228's model, the worst tested 10% duty-cycle annual loss fell from 0.001482 at a one-block hold to 0.00002154 at a 2,016-block hold. In the separate 10% griefing test, the fraction of time with elevated advice rose from 0.117 to 0.998. No tested hold met every criterion. Turn 230 independently reported no qualifying floor in its sweep. Turn 231 measured checkpoint replay on synthetic omission bits. That experiment establishes how a wallet can reproduce peak expiry. It supplies no estimate of annual loss.

== Other proposals and release gates

SIT-BIP-0101 retained independent salts as the shared-authority baseline and saved 114,822 WU at 32 inputs in Turn 12. For SIT-BIP-0102, Turn 85 closed the layout veto after Turn 79 found one accepted layout for each of 65,536 modeled input sets. Wallet-encoder integration remains open. For SIT-BIP-0103, Turn 88 saved 376 binary PSBT bytes in a four-parent Taproot signing fixture. Shared ML-DSA hardware authorization remains open.

Cross-input STARK aggregation still carries a 45,000-byte catalog assumption. A benchmark must serialize the proof, verify the ordered inputs, owners and payment independently, and report prover cost, verifier time and soundness parameters. The other production deliverables are the R6.8 C++20 verifier with test vectors and a constrained-signer profile covering ML-DSA-44, Falcon-padded-512 and SLH-DSA-SHA2-128s. This evidence cutoff grants no adoption or release sign-off.
'''


def digest(data):
    return hashlib.sha256(data).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def run(command, cwd):
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE='1', PYTHONUNBUFFERED='1')
    result = subprocess.run(command, cwd=cwd, env=env, capture_output=True, timeout=600)
    if result.returncode:
        detail = (result.stdout + result.stderr)[-3500:].decode(errors='replace')
        raise RuntimeError(f'{command} exited {result.returncode}\n{detail}')
    return result.stdout


def report_from_stdout(output, required_key):
    text = output.decode()
    decoder = json.JSONDecoder()
    for offset, char in enumerate(text):
        if char == '{':
            try:
                obj, _ = decoder.raw_decode(text, offset)
            except ValueError:
                continue
            if isinstance(obj, dict) and required_key in obj:
                return obj
    raise ValueError(f'fresh stdout has no report containing {required_key}')


def same_fields(report, expected):
    for key, value in expected.items():
        require(report.get(key) == value, f'{key}: expected {value!r}, observed {report.get(key)!r}')


def chapter_bytes(original):
    text = original.decode('utf-8')
    newline = '\r\n' if '\r\n' in text else '\n'
    chapter = (BEGIN + '\n' + CHAPTER.rstrip() + '\n' + END).replace('\n', newline)
    if BEGIN not in text and END not in text:
        return (text + newline * 2 + chapter + newline).encode()
    require(text.count(BEGIN) == text.count(END) == 1, 'ambiguous chapter markers')
    start = text.index(BEGIN)
    stop = text.index(END)
    require(start < stop, 'reversed chapter markers')
    return (text[:start] + chapter + text[stop + len(END):]).encode()


def install(original, updated):
    path = ROOT / DRAFT
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as f:
        pending = Path(f.name)
        try:
            f.write(updated)
            f.flush()
            os.fsync(f.fileno())
        except BaseException:
            pending.unlink(missing_ok=True)
            raise
    try:
        pending.chmod(stat.S_IMODE(path.stat().st_mode))
        require(path.read_bytes() == original, 'archival draft changed during replay')
        os.replace(pending, path)
    finally:
        pending.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--update-draft', action='store_true')
    args = parser.parse_args()
    original = (ROOT / DRAFT).read_bytes()
    updated = chapter_bytes(original)
    require(chapter_bytes(updated) == updated, 'chapter update is not idempotent')
    require(digest((ROOT / PUBLIC).read_bytes()) == PUBLIC_SHA, 'public v0.1 digest mismatch')
    receipt = {'public_v01_sha256': PUBLIC_SHA, 'scripts': {}}
    with tempfile.TemporaryDirectory(prefix='sitoshi-release-') as tmp:
        work = Path(tmp)
        for directory in ('implementation', 'specs', 'benchmarks'):
            shutil.copytree(ROOT / directory, work / directory)
        for name in (MIGRATION, OPERANDS, TRANSPORT, CHECKPOINT):
            source = digest((work / name).read_bytes())
            if name in PINNED:
                require(source == PINNED[name], f'published source digest mismatch for {name}')
            checkpoint_file = work / 'benchmarks/hourglass_r22_wallet_checkpoint.json'
            if name == CHECKPOINT:
                checkpoint_file.unlink(missing_ok=True)
            output = run([sys.executable, name], work)
            receipt['scripts'][name] = {'exit_code': 0, 'source_sha256': source, 'stdout_sha256': digest(output)}
            if name == TRANSPORT:
                report = report_from_stdout(output, 'unframed_opening_bytes')
                fields = {'source_sha256': source, 'public_key_bytes': 1312, 'signature_bytes': 2420, 'unframed_opening_bytes': 3801, 'signature_frame_plus_transferred_key_bytes': 3733}
                same_fields(report, fields)
                controls = report['rejected_controls']
                expected = {'omit_key without key', 'signature_only without key', 'different cached key', 'full truncated', 'full extended', 'omit_key truncated', 'omit_key extended', 'signature_only truncated', 'signature_only extended', 'wrong payment', 'unknown mode', 'matching carrier with unrelated approval'}
                require(isinstance(controls, list) and len(controls) == len(expected) and set(controls) == expected, 'Turn 221 rejection controls differ')
                receipt['migration_transport'] = dict(fields, rejected_controls=controls)
            if name == CHECKPOINT:
                report = json.loads(checkpoint_file.read_bytes()) if checkpoint_file.exists() else report_from_stdout(output, 'short_window_blocks')
                same_fields(report, {'source_sha256': source, 'short_window_blocks': 144})
                timing = report['timing']
                fixed = {'seed': 402022, 'updates': 2304, 'trace_sha256': 'db99d1e278bbf99c0370faf3008fdb5714b96717701a333f1b39ef9803a541c6'}
                same_fields(timing, fixed)
                observed = timing['median_ns_per_update_including_initialization']
                for method in ('rescan', 'rolling'):
                    require(isinstance(observed[method], (float, int)) and 0 < observed[method] < float('inf'), f'invalid {method} timing')
                receipt['checkpoint'] = dict(fixed, observed_median_ns_per_update=observed)
        (work / DRAFT).write_bytes(updated)
        pdf = work / 'editorial-proof.pdf'
        run(['typst', 'compile', '--root', str(work), str(work / DRAFT), str(pdf)], work)
        require(pdf.read_bytes().startswith(b'%PDF-'), 'missing rendered PDF')
        if shutil.which('pdftotext'):
            rendered = ' '.join(run(['pdftotext', str(pdf), '-'], work).decode().split())
            for phrase in ('v0.2 working draft', 'What a node charges', 'Other proposals and release gates'):
                require(phrase in rendered, f'archival render missing {phrase!r}')
    if args.update_draft and original != updated:
        install(original, updated)
    if args.update_draft:
        require((ROOT / DRAFT).read_bytes() == updated, 'installed archival source differs')
    receipt.update(draft_sha256=digest(updated), draft_installed=args.update_draft, published=False)
    print(json.dumps(receipt, sort_keys=True))
    print('PASS formal replays, benchmark receipts and archival draft render')


if __name__ == '__main__':
    main()
