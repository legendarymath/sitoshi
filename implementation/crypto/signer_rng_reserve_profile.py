"""Profile the liboqs randombytes boundary for software wallet signers on Linux.

The unit is bytes requested from this callback. A provider may expand those
bytes internally. These measurements give neither an entropy lower bound nor
an upper bound on future calls. All keys and signatures are ephemeral.
"""
import ctypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys


PROVIDERS = {
    'ML-DSA-44': ('ML-DSA-44',),
    'Falcon-padded-512': ('Falcon-padded-512',),
    'SLH-DSA-SHA2-128s': ('SLH_DSA_PURE_SHA2_128S', 'SLH-DSA-SHA2-128s'),
}
SAMPLES = 4
EXHAUSTED = 75
CALLBACK_FAILURE = 76
RANDOM_CALLBACK = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_size_t)


def loaded_library():
    # Bind the callback to the image already loaded by liboqs-python.
    images = set()
    for line in Path('/proc/self/maps').read_text().splitlines():
        fields = line.split(maxsplit=5)
        if len(fields) == 6 and fields[5].startswith('/'):
            path = Path(fields[5])
            if path.name.startswith('liboqs.so'):
                images.add(path.resolve())
    if len(images) != 1:
        raise RuntimeError(f'Cannot identify a unique loaded liboqs image: {images}')
    lib = ctypes.CDLL(str(images.pop()))
    lib.OQS_randombytes_custom_algorithm.argtypes = [RANDOM_CALLBACK]
    lib.OQS_randombytes_custom_algorithm.restype = None
    lib.OQS_randombytes_switch_algorithm.argtypes = [ctypes.c_char_p]
    lib.OQS_randombytes_switch_algorithm.restype = ctypes.c_int
    lib.OQS_version.argtypes = []
    lib.OQS_version.restype = ctypes.c_char_p
    return lib


def emit(record):
    print(json.dumps(record, sort_keys=True), flush=True)


class RandomSource:
    def __init__(self):
        self.reserve = None
        self.used = 0
        self.requests = []
        self.callback = RANDOM_CALLBACK(self.fill)

    def fill(self, dest, size):
        # A ctypes callback cannot signal failure to this void C API. Exit the
        # isolated signing process before control can return to the signer.
        try:
            self.requests.append(size)
            if self.reserve is None:
                chunk = os.urandom(size)
            else:
                end = self.used + size
                if end > len(self.reserve):
                    event = {'outcome': 'reserve_exhausted', 'budget': len(self.reserve),
                             'served_bytes': self.used, 'refused_request_bytes': size,
                             'requests_through_refusal': self.requests}
                    os.write(1, (json.dumps(event) + '\n').encode('ascii'))
                    os._exit(EXHAUSTED)
                chunk = self.reserve[self.used:end]
            if size:
                ctypes.memmove(dest, chunk, size)
            self.used += size
        except BaseException:
            os._exit(CALLBACK_FAILURE)

    def start(self, reserve=None):
        self.reserve = reserve
        self.used = 0
        self.requests = []

    def receipt(self):
        return {'requests': self.requests.copy(), 'bytes': self.used}


def digest(family, index):
    return hashlib.sha256(f'Sitoshi wallet RNG fixture/{family}/{index}'.encode()).digest()


def worker(family, mode, budget):
    import oqs
    enabled = set(oqs.get_enabled_sig_mechanisms())
    provider = next((name for name in PROVIDERS[family] if name in enabled), None)
    if provider is None:
        raise RuntimeError(f'Required pure or padded provider unavailable: {family}')
    lib = loaded_library()
    source = RandomSource()
    version = lib.OQS_version().decode('ascii')
    with oqs.Signature(provider) as signer:
        lib.OQS_randombytes_custom_algorithm(source.callback)
        try:
            # Confirm that native randombytes dispatch reaches this exact hook.
            lib.OQS_randombytes.argtypes = [ctypes.c_void_p, ctypes.c_size_t]
            lib.OQS_randombytes.restype = None
            probe = ctypes.create_string_buffer(1)
            lib.OQS_randombytes(probe, 1)
            if source.requests != [1] or source.used != 1:
                raise RuntimeError('Native RNG hook did not receive the probe')
            source.start()
            public_key = signer.generate_keypair()
            keygen = source.receipt()
            if mode == 'guard':
                source.start(os.urandom(1))
                lib.OQS_randombytes(probe, 1)
                lib.OQS_randombytes(probe, 1)
                raise RuntimeError('Exhausted reserve returned to the caller')
            rows = []
            indices = range(SAMPLES) if mode == 'trace' else [SAMPLES]
            for index in indices:
                message = digest(family, index)
                # Provision the entire allowance before entering native signing.
                source.start(None if mode == 'trace' else os.urandom(budget))
                signature = signer.sign(message)
                signing = source.receipt()
                source.start()
                if not signer.verify(message, signature, public_key):
                    raise RuntimeError('Generated signature failed verification')
                rows.append({'message_sha256': hashlib.sha256(message).hexdigest(),
                             'signature_bytes': len(signature), 'sign_rng': signing,
                             'verify_rng': source.receipt()})
            record = {'outcome': 'verified', 'provider': provider, 'liboqs': version,
                      'public_key_bytes': len(public_key), 'keygen_rng': keygen,
                      'mode': mode, 'signing_budget': None if mode == 'trace' else budget,
                      'rows': rows}
        finally:
            if lib.OQS_randombytes_switch_algorithm(b'system') != 0:
                raise RuntimeError('Could not restore system randombytes')
    emit(record)


def run_worker(family, mode, budget=0):
    cmd = [sys.executable, __file__, family, mode, str(budget)]
    proc = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
    if proc.returncode not in (0, EXHAUSTED):
        raise RuntimeError(f'{family} {mode} exited {proc.returncode}: {proc.stderr[-2000:]}')
    records = [json.loads(line) for line in proc.stdout.splitlines() if line.startswith('{')]
    if len(records) != 1:
        raise RuntimeError(f'{family} {mode}: expected one worker receipt')
    result = records[0]
    if proc.returncode == EXHAUSTED:
        served = result['served_bytes']
        refused = result['refused_request_bytes']
        calls = result['requests_through_refusal']
        if (result['outcome'] != 'reserve_exhausted' or result['budget'] != budget
                or sum(calls[:-1]) != served or calls[-1] != refused
                or not served <= budget < served + refused):
            raise RuntimeError('Inconsistent reserve refusal')
    elif result['outcome'] != 'verified':
        raise RuntimeError('Successful child did not verify its signature')
    return result


def main():
    guard = run_worker('ML-DSA-44', 'guard', 1)
    if guard['outcome'] != 'reserve_exhausted' or guard['requests_through_refusal'] != [1, 1]:
        raise RuntimeError('One-byte reserve guard control failed')
    measurements = {}
    for family in PROVIDERS:
        trace = run_worker(family, 'trace')
        if len(trace['rows']) != SAMPLES:
            raise RuntimeError('Incomplete signing trace')
        peak = max(row['sign_rng']['bytes'] for row in trace['rows'])
        trials = {str(size): run_worker(family, 'bounded', size) for size in sorted({0, peak})}
        measurements[family] = {'sample_max_sign_rng_bytes': peak, 'trace': trace,
                                'fresh_key_reserve_trials': trials}
    emit({'source_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
          'scope': 'Core pod software providers, native randombytes callback only',
          'guard_control': guard, 'providers': measurements})


if __name__ == '__main__':
    if len(sys.argv) == 1:
        main()
    else:
        worker(sys.argv[1], sys.argv[2], int(sys.argv[3]))
