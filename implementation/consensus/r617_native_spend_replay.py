"""Independent native spend replay for the seeded SIT-BIP-0002 R6.17 release gate.

Run from any directory with the repository's liboqs Python environment. The fixture
producer runs in a separate process. The C++ worker receives three wire fields on
stdin. The driver seals its observations before loading any expected result.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
from collections import Counter
from unittest.mock import patch

SELF = Path(__file__).resolve()
ROOT = SELF.parents[2]
DRAFTS = ROOT / 'specs' / 'drafts'
PIN = 'e6443d5b8e766e74adeae29e7c8c001590b703c6ade6087f54de3430cef62d09'
FIELDS = ('signed_tx_hex', 'spent_outputs', 'input_index')
DEST = ROOT / 'benchmarks' / 'sit_bip_0002_native_replay_receipt.json'


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def row_id(row):
    fields = {name: row[name] for name in FIELDS}
    return sha(json.dumps(fields, sort_keys=True).encode())


def make_fixture(directory):
    # The producer redirects all five intermediate files into its own temporary
    # directory. Keep the seeded provider out of the native replay process.
    sys.path.insert(0, str(DRAFTS))
    import oqs
    import sit_bip_0002_r617_seeded_gate as seeded
    import sit_bip_0002_r616_gate_corpus as gate

    spec = importlib.util.spec_from_file_location('r617_fixture_rng', seeded.RT_SRC)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    provider = module.Det()
    provider.install()
    try:
        with patch.dict(sys.modules, {'oqs': module.det_module(provider)}):
            built = seeded.build(provider, seeded.MASTER, gate.r, gate.r15, gate)
    finally:
        provider.restore()
    require(built['keys'] == 7, 'unexpected fixture key count')
    require(sha(built['blobs']['in16']) == PIN, 'seeded input SHA-256 mismatch')
    for name in ('in16', 'ans16', 'b614'):
        (directory / name).write_bytes(built['blobs'][name])


# Reuse the Benchmarker lane's R6.10 C++ wire reader, digest implementation,
# liboqs discovery and compiler flags. This entry point derives the complete
# Context from a witness-bearing transaction instead of accepting digest hints.
SPEND = r'''
struct Denial { const char* reason; };
void rule(bool pass, const char* reason) {
    if (!pass) throw Denial{reason};
}

Bytes tagged_hash(const std::string& name, const Bytes& payload) {
    const Bytes tag = sha(Bytes(name.begin(), name.end()));
    Bytes input = tag;
    append(input, tag);
    append(input, payload);
    return sha(input);
}

void compact_size(Bytes& out, uint64_t size) {
    if (size < 253) { le(out, size, 1); return; }
    const unsigned width = size <= 65535 ? 2 : size <= UINT32_MAX ? 4 : 8;
    out.push_back(width == 2 ? 253 : width == 4 ? 254 : 255);
    le(out, size, width);
}

struct Parsed {
    Bytes stripped;
    std::vector<Bytes> witness;
    uint64_t inputs = 0, outputs = 0;
};

Parsed parse_signed(const Bytes& raw, int64_t index) {
    Reader r{raw};
    Parsed p;
    p.stripped = r.take(4);
    const bool segwit = r.left() >= 2 && raw[r.pos] == 0 && raw[r.pos + 1] == 1;
    if (segwit) r.take(2);
    const size_t body = r.pos;
    p.inputs = r.count();
    check(p.inputs && p.inputs <= r.left() / 41, "inputs");
    for (uint64_t i = 0; i < p.inputs; ++i) {
        r.take(36);
        check(r.count() == 0, "fixture scriptSig");
        r.take(4);
    }
    p.outputs = r.count();
    check(p.outputs <= r.left() / 9, "outputs");
    for (uint64_t i = 0; i < p.outputs; ++i) {
        r.take(8);
        r.script();
    }
    p.stripped.insert(p.stripped.end(), raw.begin() + body, raw.begin() + r.pos);
    if (segwit) {
        bool any = false;
        for (uint64_t i = 0; i < p.inputs; ++i) {
            const uint64_t count = r.count();
            check(count <= r.left(), "witness count");
            any |= count != 0;
            for (uint64_t j = 0; j < count; ++j) {
                Bytes item = r.take(r.count());
                if (index >= 0 && i == uint64_t(index)) p.witness.push_back(std::move(item));
            }
        }
        check(any, "empty witness serialization");
    }
    append(p.stripped, r.take(4));
    check(!r.left(), "trailing bytes");
    return p;
}

Bytes check_carrier(const Bytes& spk, const Bytes& script, const Bytes& control) {
    rule(!control.empty() && control.size() <= 1 + 128 * 32 &&
         (control.size() - 1) % 32 == 0, "control_size");
    rule((control[0] & 0xfe) == 0xc0, "leaf_version");
    rule(control[0] == 0xc1, "control_bit0");
    Bytes serialized{0xc0};
    compact_size(serialized, script.size());
    append(serialized, script);
    const Bytes leaf = tagged_hash("TapLeaf", serialized);
    Bytes root = leaf;
    for (size_t off = 1; off < control.size(); off += 32) {
        Bytes sibling(control.begin() + off, control.begin() + off + 32);
        Bytes pair = std::min(root, sibling);
        append(pair, std::max(root, sibling));
        root = tagged_hash("TapBranch", pair);
    }
    rule(std::equal(root.begin(), root.end(), spk.begin() + 2), "merkle_root");
    return leaf;
}

struct Observation {
    std::string reason = "ok", digest_hex = "-";
    int hash_type = -1, annex_present = -1;
};

void verify_spend(OQS_SIG* verifier, const Bytes& raw, const Bytes& coins,
                  int64_t index, Observation& result) {
    Parsed p;
    try { p = parse_signed(raw, index); }
    catch (const std::runtime_error&) { throw Denial{"tx_decode"}; }
    Reader prevouts{coins};
    rule(prevouts.count() == p.inputs, "spent_count");
    rule(index >= 0 && uint64_t(index) < p.inputs, "input_index");
    Bytes spk;
    for (uint64_t i = 0; i < p.inputs; ++i) {
        prevouts.take(8);
        Bytes script = prevouts.take(prevouts.count());
        if (i == uint64_t(index)) spk = std::move(script);
    }
    check(!prevouts.left(), "driver spent-output encoding");
    rule(spk.size() == 34 && spk[0] == 0x52 && spk[1] == 0x20, "not_p2mr");
    Context c{};
    auto& stack = p.witness;
    if (stack.size() >= 2 && !stack.back().empty() && stack.back().front() == 0x50) {
        c.annex = std::move(stack.back());
        stack.pop_back();
    }
    rule(stack.size() == 4, "witness_arity");
    auto& item = stack[0];
    const auto& pk = stack[1];
    const auto& script = stack[2];
    c.leaf = check_carrier(spk, script, stack[3]);
    rule(script.size() == 34 && script.front() == 0x20 && script.back() == 0xbb, "leaf_script");
    rule(pk.size() == verifier->length_public_key, "pk_length");
    c.commitment = Bytes(script.begin() + 1, script.end() - 1);
    Bytes committed_key{1};
    append(committed_key, pk);
    rule(tagged_hash("SitoshiPQ/KeyCommit", committed_key) == c.commitment, "key_commit");
    const size_t n = verifier->length_signature;
    rule(item.size() == n || item.size() == n + 1, "sig_length");
    if (item.size() == n + 1) {
        c.ht = item.back();
        item.pop_back();
        rule(c.ht != 0, "explicit_default_hash_type");
    }
    rule(c.ht <= 3 || (c.ht >= 0x81 && c.ht <= 0x83), "hash_type");
    rule((c.ht & 3) != 3 || uint64_t(index) < p.outputs, "single_no_output");
    c.tx = std::move(p.stripped);
    c.coins = coins;
    c.index = static_cast<uint32_t>(index);
    c.alg = 1;
    c.codesep = UINT32_MAX;
    const Bytes message = digest(c);
    result.digest_hex = hex(message);
    result.hash_type = c.ht;
    result.annex_present = !c.annex.empty();
    rule(OQS_SIG_verify(verifier, message.data(), message.size(), item.data(),
                        item.size(), pk.data()) == OQS_SUCCESS, "sig_invalid");
}

int spend_stream() {
    std::unique_ptr<OQS_SIG, decltype(&OQS_SIG_free)> verifier(OQS_SIG_new("ML-DSA-44"), OQS_SIG_free);
    if (!verifier || verifier->length_public_key != 1312 || verifier->length_signature != 2420) return 2;
    std::string line;
    while (std::getline(std::cin, line)) {
        std::istringstream record(line);
        std::string tx, coins, extra;
        int64_t index;
        if (!(record >> tx >> coins >> index) || (record >> extra)) return 3;
        const Bytes raw = unhex(tx), spent = unhex(coins);
        Observation observation;
        const auto start = Clock::now();
        try { verify_spend(verifier.get(), raw, spent, index, observation); }
        catch (const Denial& denial) { observation.reason = denial.reason; }
        const auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(Clock::now() - start).count();
        std::cout << observation.reason << ' ' << observation.digest_hex << ' '
                  << observation.hash_type << ' ' << observation.annex_present << ' ' << ns << '\n';
    }
    return std::cin.bad() ? 4 : 0;
}
'''


def compile_worker(native, directory):
    # Keep the existing typed digest CLI for the historical mutation test. The
    # blind spend entry point has its own protocol and never accepts those fields.
    before, marker, body = native.CPP.partition('\nint main() {')
    require(marker and '\nint main()' not in body, 'R6.10 native entry point changed')
    entry = '\nint main(int argc, char** argv) {\n    if (argc == 1) return spend_stream();\n    if (argc != 2 || std::string(argv[1]) != "--digest-controls") return 2;\n'
    source = before + '\n' + SPEND + entry + body
    with patch.object(native, 'CPP', source):
        exe, info = native.build(directory)
    info.update(cpp_sha256=sha(source.encode()), executable_sha256=sha(exe.read_bytes()))
    return exe, info


def coin_wire(native, outputs, script_key):
    parts = [native.cs(len(outputs))]
    for coin in outputs:
        parts.append(coin['value'].to_bytes(8, 'little'))
        parts.append(native.field(bytes.fromhex(coin[script_key])))
    return b''.join(parts).hex()


def batch(exe, args, records):
    completed = subprocess.run([str(exe), *args], input='\n'.join(records) + '\n',
                               text=True, stdout=subprocess.PIPE, check=True, timeout=45,
                               cwd=exe.parent)
    lines = completed.stdout.splitlines()
    require(len(lines) == len(records), 'worker output count mismatch')
    return lines


def blind_run(native, exe, inputs, directory):
    rows = inputs['inputs']
    ids, records = [], []
    for row in rows:
        require(set(row) == {*FIELDS, 'row_id'}, 'unrecognized blind input field')
        rid = row_id(row)
        require(rid == row['row_id'], 'row id mismatch')
        ids.append(rid)
        coins = coin_wire(native, row['spent_outputs'], 'spk_hex')
        records.append(f"{row['signed_tx_hex']} {coins} {row['input_index']}")
    require(len(ids) == len(set(ids)) == 138, 'incomplete or duplicate blind rows')
    observations = {}
    for rid, line in zip(ids, batch(exe, [], records), strict=True):
        reason, digest_hex, ht, annex, ns = line.split()
        called = digest_hex != '-'
        require(called == (reason in ('ok', 'sig_invalid')), 'invalid signature-call trace')
        if called:
            require(len(bytes.fromhex(digest_hex)) == 32, 'invalid digest length')
        observations[rid] = {'accept': reason == 'ok', 'error': None if reason == 'ok' else reason,
                             'digest': digest_hex if called else None, 'hash_type': int(ht) if called else None,
                             'annex': bool(int(annex)) if called else None, 'native_elapsed_ns': int(ns)}
    sealed = json.dumps(observations, sort_keys=True, separators=(',', ':')).encode()
    (directory / 'observations.json').write_bytes(sealed)
    return json.loads(sealed), sha(sealed)


def mutation_controls(native, exe, directory):
    sys.path.insert(0, str(DRAFTS))
    import sit_bip_0002_r610_tx_digest_vectors as old
    with patch.object(old, 'HERE', str(directory)):
        old.build_corpus()
    raw = (directory / 'sit_bip_0002_r610_tx_vectors.json').read_bytes()
    wanted = {'base', *('mut_' + name for name in old.MUTATIONS)}
    vectors = [v for v in json.loads(raw)['vectors'] if v['name'] in wanted]
    require(len(wanted) == len(vectors) == 24 and {v['name'] for v in vectors} == wanted, 'mutation inventory')
    records = []
    for v in vectors:
        item = bytes.fromhex(v['sig'])
        require(len(item) in (2420, 2421), 'unexpected mutation signature shape')
        ht = item[-1] if len(item) == 2421 else 0
        record = [v['tx_hex'], coin_wire(native, v['spent'], 'spk'), v['input_index'], ht,
                  v['annex'] or '-', v['leaf_hash'], v['codesep_pos'], v['alg_id'], v['pk_commit'],
                  v['pk'], item[:2420].hex(), 1]
        records.append(' '.join(map(str, record)))
    results = {}
    for v, line in zip(vectors, batch(exe, ['--digest-controls'], records), strict=True):
        digest_hex, good, ns = line.split()
        require(good in ('0', '1') and (good == '1') == (v['name'] == 'base'), v['name'] + ' signature verdict')
        require(digest_hex == v['expected']['digest'], v['name'] + ' digest mismatch')
        results[v['name']] = {'digest': digest_hex, 'signature_valid': good == '1', 'native_elapsed_ns': int(ns)}
    require(len({x['digest'] for x in results.values()}) == 24, 'mutation digest collision')
    return {'fixture_sha256': sha(raw), 'scope': 'Freshly signed R6.10 typed digest controls', 'rows': results}


def run():
    import r610_native_digest_bench as native
    with tempfile.TemporaryDirectory(prefix='sitoshi-r617-') as tmp:
        tmp = Path(tmp)
        subprocess.run([sys.executable, '-B', str(SELF), '--fixture', str(tmp)], check=True, timeout=100)
        raw = (tmp / 'in16').read_bytes()
        require(sha(raw) == PIN, 'input pin mismatch before replay')
        inputs = json.loads(raw)
        exe, build = compile_worker(native, tmp)
        observed, observation_pin = blind_run(native, exe, inputs, tmp)

        answer_bytes = (tmp / 'ans16').read_bytes()
        answer_pin = sha(answer_bytes)
        require(answer_pin == inputs['answers_sha256'], 'answer commitment mismatch')
        answers = json.loads(answer_bytes)['answers']
        amap = {a['row_id']: a for a in answers}
        require(len(answers) == len(amap) and amap.keys() == observed.keys(), 'answer join mismatch')
        misses = [rid for rid, a in amap.items() if observed[rid]['accept'] != a['expected']]
        require(not misses, f'native verdict mismatches: {misses}')
        reason_misses = [rid for rid, a in amap.items() if observed[rid]['error'] != a['expected_error']]
        accepted = sum(x['accept'] for x in observed.values())
        require(accepted == 49, 'accept count mismatch')

        bundle_bytes = (tmp / 'b614').read_bytes()
        originals = json.loads(bundle_bytes)['vectors']
        original_ids = {rid for rid, a in amap.items() if a['group'] == 'original'}
        require(len(originals) == len(original_ids) == 77 and {row_id(v) for v in originals} == original_ids,
                'original R6.11 cell rows do not join to the seeded R6.14 spends')
        cells = set()
        for v in originals:
            obs = observed[row_id(v)]
            require(obs['digest'] is not None and obs['digest'] == v['expected_digest'], 'original digest: ' + v['name'])
            cells.add((obs['hash_type'], obs['annex']))
        require(cells == {(ht, annex) for ht in (0, 1, 2, 3, 129, 130, 131) for annex in (False, True)}, 'hash-type coverage')
        orig_accept = sum(observed[rid]['accept'] for rid in original_ids)
        require(orig_accept == 32, 'original accepts mismatch')
        controls = mutation_controls(native, exe, tmp)
        kills = sum(not r['signature_valid'] for r in controls['rows'].values())
        require(kills == 23, 'mutation rejection count')
        summary = {'schema': 'sit-bip-0002-native-replay/1', 'rule': 'SIT-BIP-0002 R6.17',
                   'native_build': True, 'inputs_sha256': PIN, 'answers_sha256': answer_pin,
                   'observations_sha256': observation_pin, 'seeded_r614_bundle_sha256': sha(bundle_bytes),
                   'rows': len(observed), 'verdict_matches': len(observed) - len(misses),
                   'accepted': accepted, 'rejected': len(observed) - accepted,
                   'native_signature_calls': sum(x['digest'] is not None for x in observed.values()),
                   'r611_vectors': len(originals), 'r611_expected_accept': orig_accept,
                   'r611_expected_reject': len(originals) - orig_accept, 'r611_verdict_matches': len(originals),
                   'r610_cells_matched': len(cells), 'mutation_suite_kills': kills}
        receipt = dict(summary, native_build_info=build, machine=platform.machine(),
                       source_sha256=sha(SELF.read_bytes()), digest_worker_source_sha256=sha(Path(native.__file__).read_bytes()),
                       reason_mismatch_row_ids=reason_misses, observations=observed, mutation_controls=controls,
                       reason_counts=dict(Counter(x['error'] or 'accepted' for x in observed.values())),
                       timing_scope='One call per pinned spend. Includes native parsing, carrier checks, digest and any signature verification. Excludes JSON, hex transport and process startup.',
                       scope='Seeded P2MR ML-DSA-44 spend conformance. The native fixture reader copies buffers. Timing does not qualify the production no-copy accounting or a Bitcoin Core deployment.')
        encoded = (json.dumps(receipt, sort_keys=True, indent=1) + '\n').encode()
        DEST.parent.mkdir(parents=True, exist_ok=True)
        with tempfile.NamedTemporaryFile(dir=DEST.parent, prefix='.r617-', delete=False) as stream:
            pending = Path(stream.name)
            try:
                stream.write(encoded)
                stream.flush()
                os.fsync(stream.fileno())
            except BaseException:
                pending.unlink(missing_ok=True)
                raise
        try:
            os.replace(pending, DEST)
        finally:
            pending.unlink(missing_ok=True)
        print(json.dumps(dict(summary, reason_mismatches=len(reason_misses), receipt=str(DEST.relative_to(ROOT)),
                              receipt_sha256=sha(encoded)), sort_keys=True))


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--fixture':
        make_fixture(Path(sys.argv[2]))
    elif len(sys.argv) == 1:
        run()
    else:
        raise SystemExit('usage: python3 r617_native_spend_replay.py')
