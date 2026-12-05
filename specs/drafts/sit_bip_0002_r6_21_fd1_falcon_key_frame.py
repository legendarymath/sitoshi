'''SIT-BIP-0002 R6.21: canonical Falcon first-disclosure key frame (FD-1).

Normative rule text (added to the 0xc2 leaf validity rules):

  R6.21.1 In a leaf of version 0xc2, a PQ check with scheme_id 2
          (Falcon-padded-512) that discloses its key in the witness MUST
          carry the key as an FD-1 frame:
              0xf2 || state (4 B, little-endian) || payload
          where the frame is accepted by fd1_decode() below. Every other
          key encoding, including the 897-byte 0x09 standard key, the
          0xf1 radix-triples frame and any short-vector recovery form
          (Turn 1056), makes the input INVALID under leaf version 0xc2.
  R6.21.2 fd1_decode maps the frame to the 512 coefficients and repacks
          them as the standard 897-byte key pk. The key commitment R6.1 is
          h = TaggedHash('Sitoshi/PQKey', 0x02 || pk) over the standard
          key, so commitments made before FD-1 stay valid.
  R6.21.3 The signature is verified with standard Falcon-padded-512
          verification against pk. Signature width stays 666 B.
  R6.21.4 The charge (R6.5) is unchanged: max(input weight, 1,446 WU).
          The frame's bytes count as ordinary witness bytes.
  R6.21.5 A future key encoding requires a new leaf version and its own
          Red-Team uniqueness audit. Two encodings of one key never
          coexist under one leaf version.

Why: the Falcon signature covers the sighash, not the witness key item.
If several encodings are valid, any relayer who knows the public key can
re-encode a pending spend. That changes the wtxid and weight without
changing the txid (Turn 1042). FD-1 leaves exactly one valid frame per key.

Run from the repository root. Turn 1032 (native decoder and encoders) and
Turn 1042 (Z3 queries) are imported unmodified; their hashes are reported.
'''
import hashlib
import importlib.util
import json
import random
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
T1032 = ROOT / 'implementation' / 'consensus' / 'falcon_first_disclosure_radix.py'
T1042 = ROOT / 'implementation' / 'redteam' / 'fn_dsa_radix_disclosure_malleability_audit.py'
DATASET = ROOT / 'benchmarks' / 'falcon_first_disclosure_radix.json'

Q, N = 12289, 512
LOWER = Q * 1024
KEY_BYTES, SIG_BYTES = 897, 666
SCHEME_FALCON = 2
FD1_TAG = 0xf2
FLOOR_WU = 1446          # R6.5 Falcon charge C
H_FALCON = 2306          # honest Falcon checks per block (R6.5 table)
BLOCK_WU = 4000000
STRIPPED_INPUT_WU = 164  # 41 stripped bytes x 4
SCRIPT_B, CONTROL_B = 34, 33
SEED = 1058
KEYS = 32
MUTATIONS = 96
RANDOM_VECTORS = 2048


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def tagged(tag, msg):
    h = hashlib.sha256(tag.encode()).digest()
    return hashlib.sha256(h + h + msg).digest()


def key_commitment(pk):
    return tagged('Sitoshi/PQKey', bytes([SCHEME_FALCON]) + pk)


def cs_len(n):
    return 1 if n < 253 else 3


def pack_key(digits):
    v = 0
    for d in digits:
        v = (v << 14) | d
    return b'\x09' + v.to_bytes(896, 'big')


# ---------------- normative reference decoder (R6.21.1) ----------------
def fd1_decode(frame):
    '''Return (standard_key, 'ok') or (None, reason). Integer-only, < 2^32 state.'''
    if len(frame) == 0 or frame[0] != FD1_TAG:
        return None, 'fd1_tag'
    if len(frame) < 5:
        return None, 'fd1_shape'
    state = int.from_bytes(frame[1:5], 'little')
    if not (LOWER <= state < 256 * LOWER):
        return None, 'fd1_state'
    pos = 5
    digits = []
    for _ in range(N):
        digits.append(state % Q)
        state //= Q
        while state < LOWER:
            if pos == len(frame):
                return None, 'fd1_truncated'
            state = (state << 8) | frame[pos]
            pos += 1
        require(state < 2 ** 32, 'state exceeded 32 bits')
    if pos != len(frame):
        return None, 'fd1_trailing'
    if state != LOWER:
        return None, 'fd1_terminal'
    return pack_key(digits), 'ok'


def validate_falcon_first_disclosure(sig, key_item, commitment, msg, verifier):
    '''R6.21 check for one scheme_id 2 first-disclosure PQ check in a 0xc2 leaf.'''
    if len(sig) != SIG_BYTES:
        return False, 'sig_width'
    pk, reason = fd1_decode(key_item)
    if pk is None:
        return False, reason
    if key_commitment(pk) != commitment:
        return False, 'commitment'
    if not verifier.verify(msg, sig, pk):
        return False, 'signature'
    return True, 'ok'


# ---------------------------------------------------------------------
def load(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def terminal_mismatch_frame(digits):
    terminal = LOWER + 1
    spill = bytearray()
    for d in reversed(digits):
        while terminal >= 256 * (LOWER // Q):
            spill.append(terminal & 255)
            terminal >>= 8
        terminal = terminal * Q + d
    return bytes([FD1_TAG]) + terminal.to_bytes(4, 'little') + bytes(spill[::-1])


def main():
    t0 = time.time()
    h1032 = hashlib.sha256(T1032.read_bytes()).hexdigest()
    h1042 = hashlib.sha256(T1042.read_bytes()).hexdigest()
    m32 = load(T1032, 't1032')
    m42 = load(T1042, 't1042')
    require((m32.Q, m32.N, m32.LOWER) == (Q, N, LOWER), 'T1032 parameters')
    rng = random.Random(SEED)

    with tempfile.TemporaryDirectory() as folder:
        native = m32.build_native(folder)

        def native_key(frame):
            return m32.restored(native, 2, frame)

        disagreements = []

        def differential(frame, label):
            py, _ = fd1_decode(frame)
            nat = native_key(frame)
            if py != nat:
                disagreements.append(label)
            return py

        # Boundary controls
        zeros = [0] * N
        base = m32.encode_stream(zeros)
        controls = {
            'empty': b'',
            'tag_only': b'\xf2',
            'trailing_byte': base + b'\x00',
            'truncated': base[:-1],
            'state_below_lower': b'\xf2' + (LOWER - 1).to_bytes(4, 'little') + base[5:],
            'state_at_upper': b'\xf2' + (256 * LOWER).to_bytes(4, 'little') + base[5:],
            'terminal_mismatch': terminal_mismatch_frame(zeros),
            'wrong_tag_f1': b'\xf1' + base[1:],
            'wrong_tag_09': b'\x09' + base[1:],
        }
        control_reasons = {}
        for name, fr in controls.items():
            k = differential(fr, 'control:' + name)
            control_reasons[name] = fd1_decode(fr)[1]
            require(k is None, 'control accepted: ' + name)
        require(differential(base, 'control:valid_zero') == pack_key(zeros), 'zero vector round trip')

        # Real liboqs keys
        accepted_per_key = []
        reasons = {'standard': set(), 'radix_triples': set()}
        neg = {'wrong_commitment': 0, 'altered_message': 0, 'short_signature': 0}
        mutants = 0
        mutant_accepts_other_key = 0
        same_key_alias = 0
        frame_lengths = []
        stream_frames = []
        with m32.oqs.Signature(m32.MECHANISM) as signer, m32.oqs.Signature(m32.MECHANISM) as verifier:
            prev_pk = None
            for i in range(KEYS):
                pk = signer.generate_keypair()
                msg = hashlib.sha256(b'Sitoshi R6.21' + i.to_bytes(4, 'big')).digest()
                sig = signer.sign(msg)
                require(len(sig) == SIG_BYTES and verifier.verify(msg, sig, pk), 'liboqs control')
                commit = key_commitment(pk)
                digits = m32.unpack_key(pk)
                frames = {'standard': pk, 'radix_triples': m32.encode_triples(digits),
                          'radix_stream32': m32.encode_stream(digits)}
                require(differential(frames['radix_stream32'], 'key%d' % i) == pk, 'stream decode')
                n_ok = 0
                for fmt, fr in frames.items():
                    ok, why = validate_falcon_first_disclosure(sig, fr, commit, msg, verifier)
                    n_ok += ok
                    if fmt != 'radix_stream32':
                        require(not ok, fmt + ' accepted')
                        reasons[fmt].add(why)
                    else:
                        require(ok, 'FD-1 frame rejected: ' + why)
                accepted_per_key.append(n_ok)
                sf = frames['radix_stream32']
                stream_frames.append(sf)
                frame_lengths.append(len(sf))
                if prev_pk is not None:
                    ok, why = validate_falcon_first_disclosure(sig, sf, key_commitment(prev_pk), msg, verifier)
                    require(not ok and why == 'commitment', 'wrong commitment')
                    neg['wrong_commitment'] += 1
                ok, why = validate_falcon_first_disclosure(sig, sf, commit, bytes([msg[0] ^ 1]) + msg[1:], verifier)
                require(not ok and why == 'signature', 'altered message')
                neg['altered_message'] += 1
                ok, why = validate_falcon_first_disclosure(sig[:-1], sf, commit, msg, verifier)
                require(not ok and why == 'sig_width', 'short signature')
                neg['short_signature'] += 1
                prev_pk = pk
                # Mutation differential: byte flips anywhere (incl. tag), cuts, appends
                for j in range(MUTATIONS):
                    kind = j % 3
                    if kind == 0:
                        pos = rng.randrange(0, len(sf))
                        mut = bytearray(sf)
                        mut[pos] ^= rng.randrange(1, 256)
                        mut = bytes(mut)
                    elif kind == 1:
                        mut = sf[:rng.randrange(0, len(sf))]
                    else:
                        mut = sf + bytes([rng.randrange(256)]) * rng.randrange(1, 4)
                    mutants += 1
                    k = differential(mut, 'mut%d_%d' % (i, j))
                    if k is not None:
                        mutant_accepts_other_key += 1
                        if k == pk:
                            same_key_alias += 1

        # Native decode timing (ctypes call, incl. FFI)
        reps = 200
        st = time.thread_time_ns()
        for _ in range(reps):
            for fr in stream_frames:
                require(native_key(fr) is not None, 'timed decode')
        decode_ns = (time.thread_time_ns() - st) / (reps * len(stream_frames))

    require(not disagreements, 'python/native disagreement: %r' % disagreements[:5])
    require(set(accepted_per_key) == {1}, 'FD-1 not exactly one encoding')
    require(same_key_alias == 0, 'same-key alias')

    # Length distribution over keys + vectors
    vecs = [[0] * N, [Q - 1] * N, [0, Q - 1] * (N // 2), [i % Q for i in range(N)]]
    vecs += [[rng.randrange(Q) for _ in range(N)] for _ in range(RANDOM_VECTORS)]
    vec_lengths = [len(m32.encode_stream(v)) for v in vecs]
    for v in vecs[:64]:
        require(fd1_decode(m32.encode_stream(v))[0] == pack_key(v), 'vector round trip')
    all_len = frame_lengths + vec_lengths
    min_len, max_len = min(all_len), max(all_len)

    # Z3 replay of Red-Team T1042 uniqueness queries
    zs, replay = m42.z3_stream(Q, LOWER)
    require(zs['step_alias_same_digit_same_next'] == 'unsat', 'z3 alias')
    require(zs['control_alias_without_digit_binding'] == 'sat' and replay, 'z3 control')
    for q in ('step_reads_no_byte', 'step_reads_third_byte', 'next_state_out_of_range'):
        require(zs[q] == 'unsat', 'z3 ' + q)

    # CPU bound under unchanged R6.5 charge
    if DATASET.exists():
        data = json.loads(DATASET.read_text())
        base_ns = data['profiles']['standard']['median_cpu_ns_per_payment']
        extra_ns = data['profiles']['radix_stream32']['median_paired_extra_cpu_ns_per_payment']
        cpu_src = str(DATASET.relative_to(ROOT))
    else:
        base_ns, extra_ns = 37813.6328125, 1570.4453125
        cpu_src = 'Turn 1032 printed receipt (dataset absent)'
    witness_min = (1 + cs_len(SIG_BYTES) + SIG_BYTES + cs_len(min_len) + min_len
                   + 1 + SCRIPT_B + 1 + CONTROL_B)
    weight_min = STRIPPED_INPUT_WU + witness_min
    charged_min = max(weight_min, FLOOR_WU)
    checks = BLOCK_WU // charged_min
    equiv = checks * (base_ns + extra_ns) / base_ns
    budget = 1.2 * H_FALCON
    require(equiv <= budget, 'decode-inclusive load exceeds 1.2x')

    print(json.dumps({
        'status': 'PASS',
        'rule': 'R6.21 FD-1: scheme_id 2 key item valid iff 0xf2 stream32 frame decodes to the committed standard key',
        'imports': {'t1032': str(T1032.relative_to(ROOT)), 't1032_sha256': h1032,
                    't1042': str(T1042.relative_to(ROOT)), 't1042_sha256': h1042},
        'keys': KEYS,
        'accepted_encodings_per_key': sorted(set(accepted_per_key)),
        'rejected_reasons': {k: sorted(v) for k, v in reasons.items()},
        'negative_controls': neg,
        'boundary_control_reasons': control_reasons,
        'differential': {'mutants': mutants, 'python_native_disagreements': len(disagreements),
                         'mutants_decoding_to_other_key': mutant_accepts_other_key,
                         'same_key_alias': same_key_alias},
        'fd1_frame_bytes': {'min': min_len, 'max': max_len,
                            'keys_median': sorted(frame_lengths)[len(frame_lengths) // 2],
                            'vectors': len(vecs)},
        'z3_t1042_replay': zs, 'z3_control_model_replayed': replay,
        'cpu_bound': {'source': cpu_src, 'base_ns': base_ns, 'fd1_extra_ns': extra_ns,
                      'fresh_native_decode_ns_incl_ffi': round(decode_ns, 1),
                      'min_input_weight_wu': weight_min, 'min_charged_wu': charged_min,
                      'fd1_checks_per_block': checks,
                      'standard_check_equivalents': round(equiv, 1),
                      'budget_1p2x_h_falcon': budget},
        'scope': 'Real liboqs Falcon-padded-512 keys. Script/control are 34/33-byte placeholders, so absolute weights are modelled; the CPU bound uses Turn 1032 medians plus a fresh ctypes decode timing. No Bitcoin Core relay test.',
        'elapsed_s': round(time.time() - t0, 2),
    }, indent=1, sort_keys=True, default=list))


if __name__ == '__main__':
    main()
