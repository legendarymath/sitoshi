"""Read a downward-growing test stack around one Falcon-padded-512 signing call.

Run prepare on the capture host. On an instrumented development board, initialize
an inactive dedicated test stack with prefill.bin. Capture the range immediately
before entry and after return, with the capture and reporting code on a separate
stack. Sign challenge.bin with a disposable test key. Keep dump files local.
The operator establishes the board identity, loaded image and capture ordering.
A changed byte proves a write reached that address. An untouched byte cannot
exclude a deeper stack-pointer excursion, an identical write or a restored byte.
"""
import argparse
import hashlib
import json
import secrets
import tempfile
from pathlib import Path


ALG = 'Falcon-padded-512'
DOMAIN = b'Sitoshi/FalconBoardStack/v1\x00'


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def firmware_hash(path):
    with path.open('rb') as stream:
        require(stream.read(4) == b'\x7fELF', 'expected firmware ELF')
        stream.seek(0)
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def challenge(record):
    encoded = json.dumps(record, sort_keys=True, separators=(',', ':'), ensure_ascii=True).encode('ascii')
    return DOMAIN + hashlib.sha256(encoded).digest()


def stack_size(record):
    low, top = record['stack_low'], record['stack_top']
    require(type(low) is int and type(top) is int and 0 <= low < top <= 2**32, 'invalid half-open address range')
    require(top - low <= 16 * 1024 * 1024, 'capture exceeds tool limit of 16 MiB')
    return top - low


def prefill(message, size):
    return hashlib.shake_256(b'Sitoshi/TestStackPrefill/v1\x00' + message).digest(size)


def prepare(directory, board, elf, low, top):
    require(bool(board.strip()), 'missing board identifier')
    record = {'algorithm': ALG, 'board': board, 'firmware_elf_sha256': firmware_hash(elf), 'nonce': secrets.token_hex(32), 'stack_low': low, 'stack_top': top}
    size = stack_size(record)
    message = challenge(record)
    directory.mkdir(parents=True, exist_ok=False)
    (directory / 'run.json').write_text(json.dumps(record, sort_keys=True), encoding='utf-8')
    (directory / 'challenge.bin').write_bytes(message)
    (directory / 'prefill.bin').write_bytes(prefill(message, size))
    return record


def check(directory, elf):
    import oqs
    record = json.loads((directory / 'run.json').read_text(encoding='utf-8'))
    size = stack_size(record)
    require(record['algorithm'] == ALG, 'unexpected algorithm')
    require(record['firmware_elf_sha256'] == firmware_hash(elf), 'firmware artifact changed')
    message = challenge(record)
    require((directory / 'challenge.bin').read_bytes() == message, 'challenge differs from manifest')
    before = (directory / 'stack-before.bin').read_bytes()
    after = (directory / 'stack-after.bin').read_bytes()
    require(len(before) == len(after) == size, 'incomplete capture')
    require(before == prefill(message, size), 'stack baseline differs from challenge prefill')
    public_key = (directory / 'pk.bin').read_bytes()
    signature = (directory / 'sig.bin').read_bytes()
    require(len(public_key) == 897 and len(signature) == 666, 'unexpected padded Falcon field length')
    with oqs.Signature(ALG) as verifier:
        require(verifier.verify(message, signature, public_key), 'signature failed')
    first = next((i for i, (a, b) in enumerate(zip(before, after)) if a != b), None)
    require(first is not None, 'no observable stack write')
    return {**record, 'stack_reserved_bytes': size, 'deepest_changed_address': record['stack_low'] + first, 'observed_write_depth_bytes': size - first, 'capture_floor_touched': first == 0, 'signature_verified': True, 'scope': 'Observed write depth in the supplied range. Board provenance and capture ordering come from the operator. Heap and interrupt-stack use outside this range are unmeasured.'}


def expect_error(reason, action):
    try:
        action()
    except ValueError as exc:
        require(str(exc) == reason, f'unexpected refusal: {exc}')
    else:
        raise AssertionError(f'missing refusal: {reason}')


def self_test():
    import oqs
    import sys
    elf = Path(sys.executable).resolve()
    with tempfile.TemporaryDirectory() as temp:
        run = Path(temp) / 'capture'
        prepare(run, 'synthetic-capture-self-test', elf, 0x20001000, 0x20001100)
        message = (run / 'challenge.bin').read_bytes()
        before = (run / 'prefill.bin').read_bytes()
        (run / 'stack-before.bin').write_bytes(before)
        with oqs.Signature(ALG) as signer:
            pk = signer.generate_keypair()
            signature = signer.sign(message)
            other_signature = signer.sign(message + b'other run')
        (run / 'pk.bin').write_bytes(pk)
        (run / 'sig.bin').write_bytes(signature)
        after_path = run / 'stack-after.bin'
        after = bytearray(before)
        after[91] ^= 1
        after[-1] ^= 1
        after_path.write_bytes(after)
        result = check(run, elf)
        require(result['observed_write_depth_bytes'] == 165 and not result['capture_floor_touched'], 'incorrect depth')
        after[0] ^= 1
        after_path.write_bytes(after)
        edge = check(run, elf)
        require(edge['observed_write_depth_bytes'] == 256 and edge['capture_floor_touched'], 'missed capture floor')
        after_path.write_bytes(before)
        expect_error('no observable stack write', lambda: check(run, elf))
        after_path.write_bytes(after[:-1])
        expect_error('incomplete capture', lambda: check(run, elf))
        after_path.write_bytes(after)
        (run / 'stack-before.bin').write_bytes(bytes(x ^ 1 for x in before))
        expect_error('stack baseline differs from challenge prefill', lambda: check(run, elf))
        (run / 'stack-before.bin').write_bytes(before)
        (run / 'sig.bin').write_bytes(other_signature)
        expect_error('signature failed', lambda: check(run, elf))
        print(json.dumps({'result': 'PASS', 'provider': ALG, 'capture_source': 'synthetic', 'physical_stack_bytes': None}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest='mode', required=True)
    modes.add_parser('self-test')
    create = modes.add_parser('prepare')
    create.add_argument('directory', type=Path)
    create.add_argument('board')
    create.add_argument('elf', type=Path)
    create.add_argument('low', type=lambda value: int(value, 0))
    create.add_argument('top', type=lambda value: int(value, 0))
    read = modes.add_parser('check')
    read.add_argument('directory', type=Path)
    read.add_argument('elf', type=Path)
    args = parser.parse_args()
    if args.mode == 'self-test':
        self_test()
    elif args.mode == 'prepare':
        print(json.dumps(prepare(args.directory, args.board, args.elf, args.low, args.top), sort_keys=True))
    else:
        print(json.dumps(check(args.directory, args.elf), sort_keys=True))


if __name__ == '__main__':
    main()
