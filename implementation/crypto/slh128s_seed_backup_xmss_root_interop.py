"""Compare two SLH-DSA-SHA2-128s backup representations on public test vectors.

The seed worker receives only key-generation bytes and a payment digest. The
expanded-key worker receives a secret key constructed by the Python oracle.
The deterministic randombytes callback is confined to disposable test processes.
"""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import time


SCHEME = 'SLH_DSA_PURE_SHA2_128S'
N = 16
HEIGHT = 9
TOP_LAYER = 6
CHAINS = 35
SIGNATURE_BYTES = 7856


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def top_root(sk_seed, pk_seed):
    """Compute the top tree using hashlib only, without importing liboqs."""
    prefix = hashlib.sha256(pk_seed + bytes(64 - N))

    def node_hash(kind, keypair, chain_or_height, step_or_index, payload):
        # Compressed SHA2 address. The top layer has tree index zero.
        address = struct.pack('>BQBIII', TOP_LAYER, 0, kind, keypair,
                              chain_or_height, step_or_index)
        state = prefix.copy()
        state.update(address)
        state.update(payload)
        return state.digest()[:N]

    leaves = []
    for leaf in range(1 << HEIGHT):
        endpoints = bytearray()
        for chain in range(CHAINS):
            value = node_hash(5, leaf, chain, 0, sk_seed)  # WOTS_PRF
            for step in range(15):
                value = node_hash(0, leaf, chain, step, value)  # WOTS_HASH
            endpoints.extend(value)
        leaves.append(node_hash(1, leaf, 0, 0, endpoints))  # WOTS_PK
    for height in range(1, HEIGHT + 1):
        leaves = [node_hash(2, 0, height, i // 2, leaves[i] + leaves[i + 1])
                  for i in range(0, len(leaves), 2)]
    return leaves[0]


def loaded_library():
    paths = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and Path(fields[5]).name.split('.so')[0] == 'liboqs':
            paths.add(fields[5])
    require(len(paths) == 1, f'Expected one loaded liboqs shared object, found {paths}')
    path = Path(paths.pop())
    return ctypes.CDLL(str(path)), path


def worker():
    protocol = os.fdopen(os.dup(sys.stdout.fileno()), 'w', encoding='utf-8')
    sys.stdout.flush()
    os.dup2(sys.stderr.fileno(), sys.stdout.fileno())
    import oqs

    request = json.load(sys.stdin)
    mode = request['mode']
    material = bytes.fromhex(request['material'])
    message = bytes.fromhex(request['message'])
    require(len(message) == 32, 'Expected a 32-byte payment digest')
    require(mode in ('seed', 'expanded'), 'Unknown restore mode')
    require(len(material) == (48 if mode == 'seed' else 64), 'Wrong backup length')
    lib, path = loaded_library()
    callback_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)
    lib.OQS_randombytes_custom_algorithm.argtypes = [callback_type]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ctypes.c_char_p
    source = material if mode == 'seed' else b''
    offset = 0
    calls = []

    @callback_type
    def supply(destination, size):
        nonlocal offset
        if size > len(source) - offset:
            os.write(2, b'Unexpected liboqs entropy demand\n')
            os._exit(74)
        if size:
            ctypes.memmove(destination, source[offset:offset + size], size)
        offset += size
        calls.append(size)

    lib.OQS_randombytes_custom_algorithm(supply)
    start = time.perf_counter_ns()
    kwargs = {'secret_key': material} if mode == 'expanded' else {}
    with oqs.Signature(SCHEME, **kwargs) as signer:
        if mode == 'seed':
            public_key = signer.generate_keypair()
        else:
            public_key = material[2 * N:]
        setup_ns = time.perf_counter_ns() - start
        require(offset == len(source), 'Key setup did not consume the supplied input')
        expanded = signer.export_secret_key()
        require(len(expanded) == 64 and len(public_key) == 32, 'Unexpected key sizes')
        require(expanded[:48] == material[:48] and expanded[32:] == public_key,
                'Expanded secret-key layout disagrees with the backup representation')
        setup_calls = calls.copy()
        source, offset, calls = public_key[:N], 0, []
        start = time.perf_counter_ns()
        signature = signer.sign(message)
        sign_ns = time.perf_counter_ns() - start
        require(offset == N and len(signature) == SIGNATURE_BYTES, 'Unexpected signing profile')
        require(signer.verify(message, signature, public_key), 'Stock verification failed')
        changed = bytes([message[0] ^ 1]) + message[1:]
        require(not signer.verify(changed, signature, public_key), 'Changed digest verified')
    result = {'public_key': public_key.hex(), 'signature': signature.hex(),
              'setup_wall_ns': setup_ns, 'sign_wall_ns': sign_ns,
              'keygen_requests': setup_calls, 'sign_requests': calls,
              'liboqs_version': lib.OQS_version().decode(),
              'liboqs_sha256': hashlib.sha256(path.read_bytes()).hexdigest()}
    json.dump(result, protocol)
    protocol.close()


def isolated(mode, material, message):
    request = {'mode': mode, 'material': material.hex(), 'message': message.hex()}
    result = subprocess.run([sys.executable, str(Path(__file__).resolve()), '--worker'],
                            input=json.dumps(request), capture_output=True, text=True,
                            timeout=30)
    require(result.returncode == 0, f'{mode} worker exited {result.returncode}: {result.stderr[-1600:]}')
    return json.loads(result.stdout)


def main():
    rows = []
    builds = set()
    versions = set()
    for index in range(4):
        counter = index.to_bytes(4, 'big')
        # Public reproducible fixtures. No wallet seed or user payment enters the test.
        seed = hashlib.shake_256(b'Sitoshi/SLH/backup-test/key/v1' + counter).digest(48)
        message = hashlib.sha256(b'Sitoshi/SLH/backup-test/payment/v1' + counter).digest()
        root = top_root(seed[:N], seed[2 * N:])
        expected_pk = (seed[2 * N:] + root).hex()
        inputs = {'seed': seed, 'expanded': seed + root}
        order = ('expanded', 'seed') if index % 2 else ('seed', 'expanded')
        pair = {mode: isolated(mode, inputs[mode], message) for mode in order}
        for result in pair.values():
            require(result['public_key'] == expected_pk, 'Public key differs from Python oracle')
            builds.add(result['liboqs_sha256'])
            versions.add(result['liboqs_version'])
        require(pair['seed']['signature'] == pair['expanded']['signature'],
                'Restore paths signed the same payment differently')
        signature = bytes.fromhex(pair['seed']['signature'])
        rows.append({'fixture': index, 'public_key': expected_pk, 'digest': message.hex(),
                     'signature_sha256': hashlib.sha256(signature).hexdigest(),
                     'keygen_requests': pair['seed']['keygen_requests'],
                     'setup_wall_ns': {m: pair[m]['setup_wall_ns'] for m in order},
                     'sign_wall_ns': {m: pair[m]['sign_wall_ns'] for m in order}})
    require(len({r['public_key'] for r in rows}) == len(rows), 'Duplicate fixture keys')
    require(len(builds) == len(versions) == 1, 'Workers used different liboqs builds')
    print(json.dumps({'status': 'PASS', 'scheme': SCHEME, 'restore_pairs': len(rows),
                      'seed_backup_bytes': 48, 'expanded_backup_bytes': 64,
                      'signature_bytes': SIGNATURE_BYTES, 'liboqs_sha256': builds.pop(),
                      'liboqs_version': versions.pop(), 'rows': rows,
                      'scope': 'Public fixtures and precomputed digests with empty context. Sizes cover raw key material. Setup timings cover native key generation or secret-key import through the Python binding. Wallet backup metadata, firmware latency and physical leakage require separate evidence.'}, sort_keys=True))


if __name__ == '__main__':
    if sys.argv[1:] == ['--worker']:
        worker()
    else:
        main()
