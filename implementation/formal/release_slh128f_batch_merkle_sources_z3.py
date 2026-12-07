from functools import lru_cache
from hashlib import sha256
from pathlib import Path
from time import process_time_ns
import json
import os
import re
import subprocess
import sys
import tempfile

import oqs
import z3


ROOT = Path(__file__).resolve().parents[2]
DRAFT = ROOT / 'specs/drafts/SIT-BIP-0001.typ'
MARK = '// release-slh128f-batch-merkle-sources-v1'
PANELS = (16, 64, 256, 1024)
N = 16
LAYERS = 22
HEIGHT = 3
WOTS = 35 * N
PREFIX = N + 33 * (1 + 6) * N
SIG = PREFIX + LAYERS * (WOTS + HEIGHT * N)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def children(node):
    layer, tree, height, index = node
    return ((layer, tree, height - 1, 2 * index),
            (layer, tree, height - 1, 2 * index + 1))


def literal_nodes(wanted, fold):
    if not fold:
        return sorted(wanted)

    @lru_cache(None)
    def covered(node):
        return node in wanted or (node[2] > 0 and all(covered(c) for c in children(node)))

    return sorted(node for node in wanted if node[2] == 0 or not all(covered(c) for c in children(node)))


def prove_minimum():
    # Each of the 14 possible authentication nodes in a height-three tree can be requested independently.
    # Literals may be selected from requested nodes. The sole derivation operation hashes two children.
    want, sent, cover, available, greedy_available = {}, {}, {}, {}, {}
    forced = []
    complete = []
    allowed = []
    feasible = []
    for height in range(HEIGHT):
        for index in range(1 << (HEIGHT - height)):
            k = (height, index)
            want[k], sent[k] = z3.Bools(f'w_{height}_{index} s_{height}_{index}')
            def below(table):
                if height == 0:
                    return z3.BoolVal(False)
                return z3.And(table[height - 1, 2 * index], table[height - 1, 2 * index + 1])
            literal = z3.And(want[k], z3.Not(below(cover)))
            cover[k] = z3.Or(want[k], below(cover))
            available[k] = z3.Or(sent[k], below(available))
            greedy_available[k] = z3.Or(literal, below(greedy_available))
            allowed.append(z3.Implies(sent[k], want[k]))
            feasible.append(z3.Implies(want[k], available[k]))
            forced.append(z3.Implies(literal, sent[k]))
            complete.append(z3.Implies(want[k], greedy_available[k]))
    claims = [z3.And(*complete), z3.Implies(z3.And(*(allowed + feasible)), z3.And(*forced))]
    for claim in claims:
        solver = z3.Solver()
        solver.add(z3.Not(claim))
        require(solver.check() == z3.unsat, 'Merkle source lemma failed')


def h(data):
    return sha256(data).digest()


def path(pk, msg, randomizer):
    # FIPS 205 pure signing with an empty context. H_msg uses MGF1-SHA256.
    inner = h(randomizer + pk + b'\x00\x00' + msg)
    seed = randomizer + pk[:N] + inner
    digest = h(seed + bytes(4)) + h(seed + (1).to_bytes(4, 'big'))
    tree = int.from_bytes(digest[25:33], 'big') & ((1 << 63) - 1)
    leaf = digest[33] & 7
    result = []
    for layer in range(LAYERS):
        result.append((layer, tree, leaf))
        tree, leaf = tree >> HEIGHT, tree & 7
    return result


def auth(layer, tree, leaf):
    return [(layer, tree, height, (leaf >> height) ^ 1) for height in range(HEIGHT)]


def wots_id(payment, layer, tree, leaf):
    # Two bottom WOTS signatures at the same address can sign distinct FORS roots.
    return (layer, payment) if layer == 0 else (layer, tree, leaf)


def store_equal(table, key, value):
    require(table.setdefault(key, value) == value, 'inconsistent source bytes at a shared address')


def encode(pk, messages, signatures, fold):
    require(len(messages) == len(signatures), 'payment count mismatch')
    frame = bytearray(b'SM' + bytes([1, int(fold)]) + len(messages).to_bytes(4, 'big'))
    certs, nodes = {}, {}
    for payment, (msg, sig) in enumerate(zip(messages, signatures)):
        require(len(sig) == SIG, 'signature length')
        frame.extend(sig[:PREFIX])
        pos = PREFIX
        for layer, tree, leaf in path(pk, msg, sig[:N]):
            store_equal(certs, wots_id(payment, layer, tree, leaf), sig[pos:pos + WOTS])
            pos += WOTS
            for node in auth(layer, tree, leaf):
                store_equal(nodes, node, sig[pos:pos + N])
                pos += N
        require(pos == len(sig), 'signature layout')
    for value in certs.values():
        frame.extend(value)
    literals = literal_nodes(nodes, fold)
    for node in literals:
        frame.extend(nodes[node])
    return bytes(frame), len(nodes), len(literals)


def decode(pk, messages, frame):
    pos = 0
    def take(size):
        nonlocal pos
        end = pos + size
        require(end <= len(frame), 'truncated frame')
        part = frame[pos:end]
        pos = end
        return part

    require(take(3) == b'SM\x01', 'bad profile')
    mode = take(1)[0]
    require(mode in (0, 1), 'unknown mode')
    require(int.from_bytes(take(4), 'big') == len(messages), 'wrong payment count')
    prefixes = [take(PREFIX) for _ in messages]
    paths = [path(pk, msg, prefix[:N]) for msg, prefix in zip(messages, prefixes)]
    certs, wanted = {}, set()
    for payment, layers in enumerate(paths):
        for layer, tree, leaf in layers:
            key = wots_id(payment, layer, tree, leaf)
            if key not in certs:
                certs[key] = take(WOTS)
            wanted.update(auth(layer, tree, leaf))
    nodes = {node: take(N) for node in literal_nodes(wanted, bool(mode))}
    require(pos == len(frame), 'trailing bytes')
    padded_seed = pk[:N].ljust(64, b'\x00')

    def resolve(node):
        if node not in nodes:
            layer, tree, height, index = node
            require(height > 0, 'missing leaf')
            address = bytes([layer]) + tree.to_bytes(8, 'big') + b'\x02' + bytes(4) + height.to_bytes(4, 'big') + index.to_bytes(4, 'big')
            left, right = children(node)
            nodes[node] = h(padded_seed + address + resolve(left) + resolve(right))[:N]
        return nodes[node]

    recovered = []
    for payment, layers in enumerate(paths):
        sig = bytearray(prefixes[payment])
        for layer, tree, leaf in layers:
            sig.extend(certs[wots_id(payment, layer, tree, leaf)])
            for node in auth(layer, tree, leaf):
                sig.extend(resolve(node))
        recovered.append(bytes(sig))
    return recovered


def benchmark():
    def normalize(name):
        return re.sub('[^A-Z0-9]', '', name.upper())
    names = [name for name in oqs.get_enabled_sig_mechanisms() if normalize(name) in ('SLHDSAPURESHA2128F', 'SLHDSASHA2128F')]
    require(bool(names), 'pure SHA2-128f unavailable')
    messages = [h(b'Sitoshi shared-key Merkle sources v1' + i.to_bytes(4, 'big')) for i in range(max(PANELS))]
    rows = []
    with oqs.Signature(names[0]) as signer, oqs.Signature(names[0]) as verifier:
        pk = signer.generate_keypair()
        require(len(pk) == 2 * N, 'public key profile')
        signatures = [signer.sign(msg) for msg in messages]
        for count in PANELS:
            msgs, sigs = messages[:count], signatures[:count]
            control, requested, _ = encode(pk, msgs, sigs, False)
            compact, _, sent = encode(pk, msgs, sigs, True)
            require(decode(pk, msgs, control) == sigs, 'control round trip')
            start = process_time_ns()
            restored = decode(pk, msgs, compact)
            expanded = process_time_ns()
            require(restored == sigs, 'compact round trip')
            start_verify = process_time_ns()
            require(all(verifier.verify(m, s, pk) for m, s in zip(msgs, restored)), 'stock verification')
            verified = process_time_ns()
            require(not verifier.verify(msgs[1], restored[0], pk), 'payment binding')
            require(len(control) - len(compact) == N * (requested - sent), 'wire accounting')
            require(len(compact) <= len(control), 'larger frame')
            if count == max(PANELS):
                require(sent < requested, 'no observed hash saving')
                for invalid in (compact[:-1], compact + b'\x00'):
                    try:
                        decode(pk, msgs, invalid)
                    except ValueError:
                        continue
                    raise AssertionError('accepted malformed length')
            rows.append(dict(payments=count, control_B=len(control), folded_B=len(compact), saved_B=len(control)-len(compact), requested_hashes=requested, transmitted_hashes=sent, expand_cpu_ns=expanded-start, stock_verify_cpu_ns=verified-start_verify))
    return names[0], rows


def replay_original():
    script = ROOT / 'implementation/formal/release_bip32_eight_view_round_packing_z3.py'
    run = subprocess.run([sys.executable, str(script)], cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True)
    for line in run.stdout.splitlines():
        if line.startswith('{'):
            row = json.loads(line)
            if row.get('T2700_reproduced') is True and row.get('packed_payload_B') == 567174 and row.get('separate_payload_B') == 633840 and row.get('status') == 'passed':
                return
    raise AssertionError('T2705 benchmark receipt missing')


def release_hashes():
    directory = ROOT / 'specs/releases'
    manifest = (directory / 'SHA256SUMS.txt').read_text()
    pdfs = sorted(directory.glob('*.pdf'))
    require(any(p.name == 'Sitoshi-PQ-BTC-v1.3.pdf' for p in pdfs), 'v1.3 missing')
    for pdf in pdfs:
        digest = h(pdf.read_bytes()).hex()
        lines = [s for s in manifest.splitlines() if re.search(re.escape(pdf.name) + r'(?![\w.])', s)]
        require(len(lines) == 1 and re.search(r'(?<![0-9a-f])' + digest + r'(?![0-9a-f])', lines[0].lower()), 'release hash mismatch: ' + pdf.name)
    listed = re.findall(r'Sitoshi-PQ-BTC-v[0-9.]+\.pdf', manifest)
    require(sorted(listed) == sorted(p.name for p in pdfs), 'release inventory mismatch')
    return len(pdfs)


def archive(rows):
    original = DRAFT.read_bytes()
    if MARK.encode() in original:
        return 'earlier verified panel retained'
    parts = [MARK, '= Shared-key SLH-DSA batch authentication', 'A receiver can reconstruct a requested Merkle node when it has both children at the correct address. The control sends each requested authentication hash once. Both frames carry the same signature prefixes and Winternitz certificates. The ordered payment digests and public key are supplied separately.', '']
    for row in rows:
        parts.append('- {payments} payments used {control_B} bytes in the control and {folded_B} bytes after reconstruction, saving {saved_B} bytes.'.format(**row))
    parts.extend(['', 'The decoder recovered every stock signature byte for byte. Stock liboqs verified each recovered payment. Z3 proved that every hash sent by the reconstruction rule is necessary when the encoder may transmit requested nodes and the decoder may hash pairs of children. The count applies to this wire format. The experiment measured one key and leaves the consensus verification charge open.', '', 'Turn 2714 separately measured 15,836,997 bytes for its 1,024-payment authenticated-node replay. The controls above use the same fresh signatures in both encodings. Turn 2713 recorded honest chainstate transitions and zero candidate CPU pairs. The R6.5 veto remains open.', ''])
    with tempfile.TemporaryDirectory(dir=DRAFT.parent) as tmp:
        # Keep the candidate beside the source so Typst resolves relative imports identically.
        with tempfile.NamedTemporaryFile(dir=DRAFT.parent, suffix='.typ', delete=False) as handle:
            candidate = Path(handle.name)
        try:
            candidate.write_bytes(original + ('\n' + '\n'.join(parts)).encode())
            subprocess.run(['typst', 'compile', '--root', str(ROOT), str(candidate), str(Path(tmp) / 'preview.pdf')], cwd=ROOT, check=True)
            require(DRAFT.read_bytes() == original, 'archival source changed during compile')
            os.replace(candidate, DRAFT)
        finally:
            candidate.unlink(missing_ok=True)
    return 'compiled archival draft'


def main():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    prove_minimum()
    replay_original()
    alg, rows = benchmark()
    checked = release_hashes()
    result = archive(rows)
    print(json.dumps(dict(status='passed', algorithm=alg, T2705_reproduced=True, z3_unsat=2, public_PDF_hashes_checked=checked, archive=result, panels=rows, timing_scope='One pinned process CPU sample per phase and panel. Stock verification follows full signature expansion. Fresh signing randomness can change node overlap.')))


if __name__ == '__main__':
    main()
