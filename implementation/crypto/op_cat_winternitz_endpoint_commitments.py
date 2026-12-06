"""Measure endpoint-check fragments for the Turn 2124 Winternitz payment shapes.

The caller delivers one computed endpoint on top of the main stack at each
hook. Between hooks it must preserve the pending altstack entries. The caller
also owns sighash binding, digit decoding, checksum validation and leaf choice.
Reported bytes are the sum of emitted fragment bytes, excluding that caller.
This uses ordinary SHA-256 chains and a restricted Script interpreter.
"""
import hashlib
import json


CAT = 0x7e
SIZE = 0x82
EQUALVERIFY = 0x88
SHA256 = 0xa8
TOALT = 0x6b
FROMALT = 0x6c
WIDTH32 = bytes([SIZE, 1, 32, EQUALVERIFY])
GROUP = 16
ARCHIVED = {4: (136, 15076), 16: (68, 10588), 256: (34, 15688)}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).digest()


def chain(value, count):
    for _ in range(count):
        value = sha(value)
    return value


def digits(data, radix):
    bits = radix.bit_length() - 1
    return [(byte >> shift) & (radix - 1) for byte in data
            for shift in range(8 - bits, -1, -bits)]


def fixture(radix, case):
    message = sha(b'Sitoshi endpoint fixture/' + bytes([case]))
    values = digits(message, radix)
    checksum = sum(radix - 1 - d for d in values)
    # Retain the two whole checksum bytes used by the archived payment shapes.
    values += digits(checksum.to_bytes(2, 'big'), radix)
    require(len(values) == ARCHIVED[radix][0], 'Archived opening count mismatch')
    secrets = [sha(b'public test key/' + bytes([case]) + radix.to_bytes(2, 'big')
                   + i.to_bytes(2, 'big')) for i in range(len(values))]
    tips = [chain(secret, radix - 1) for secret in secrets]
    openings = [chain(secret, d) for secret, d in zip(secrets, values)]
    observed = [chain(opening, radix - 1 - d) for opening, d in zip(openings, values)]
    require(observed == tips, 'Signature openings did not reach public endpoints')
    return tips, observed


def push32(data):
    require(len(data) == 32, 'Bad script commitment width')
    return bytes([32]) + data


def compile_checks(tips, mode):
    if mode == 'direct':
        return [push32(tip) + bytes([EQUALVERIFY]) for tip in tips], b''
    require(mode in ('linear', 'balanced'), 'Unknown evaluation order')
    groups = [tips[pos:pos + GROUP] for pos in range(0, len(tips), GROUP)]
    require(1 <= len(groups) <= 16, 'Group commitments exceed one root operand')
    # OP_CAT places the newest subtree first. Both schedules commit to exactly
    # these bytes. Group boundaries and the endpoint count are fixed by the leaf.
    group_hashes = [sha(b''.join(reversed(group))) for group in groups]
    root = sha(b''.join(reversed(group_hashes)))
    hooks = []
    for group in groups:
        pending = []
        for index in range(len(group)):
            hook = bytearray(WIDTH32)
            last = index + 1 == len(group)
            width = 1
            while pending and (mode == 'linear' or last or pending[-1] == width):
                hook.extend([FROMALT, CAT])
                width += pending.pop()
            if last:
                require(width == len(group), 'Unfinished endpoint group')
                hook.append(SHA256)
            else:
                pending.append(width)
            hook.append(TOALT)
            hooks.append(bytes(hook))
    finish = bytes([FROMALT]) + bytes([FROMALT, CAT]) * (len(groups) - 1)
    finish += bytes([SHA256]) + push32(root) + bytes([EQUALVERIFY])
    return hooks, finish


class CheckFailed(Exception):
    pass


class Machine:
    def __init__(self):
        self.main = [b'caller main stack']
        self.alt = [b'caller altstack']
        self.sha_calls = 0
        self.compressions = 0
        self.cat_bytes = 0
        self.peak_operand = 0
        self.peak_alt = 0

    def execute(self, script):
        pos = 0
        while pos < len(script):
            op = script[pos]
            pos += 1
            if op in (1, 32):
                require(pos + op <= len(script), 'Truncated literal')
                self.main.append(script[pos:pos + op])
                pos += op
            elif op == SIZE:
                n = len(self.main[-1])
                # SIZE is emitted only at the endpoint hook. These test widths
                # are positive, minimally encoded, single-byte Script numbers.
                require(0 < n < 128, 'Outside endpoint-width fixture domain')
                self.main.append(bytes([n]))
            elif op == EQUALVERIFY:
                if self.main.pop() != self.main.pop():
                    raise CheckFailed
            elif op == SHA256:
                data = self.main.pop()
                self.sha_calls += 1
                self.compressions += (len(data) + 9 + 63) // 64
                self.main.append(sha(data))
            elif op == TOALT:
                self.alt.append(self.main.pop())
                self.peak_alt = max(self.peak_alt, len(self.alt) - 1)
            elif op == FROMALT:
                require(len(self.alt) > 1, 'Read below caller altstack boundary')
                self.main.append(self.alt.pop())
            elif op == CAT:
                right = self.main.pop()
                left = self.main.pop()
                length = len(left) + len(right)
                require(length <= 520, 'OP_CAT operand exceeds 520 bytes')
                self.cat_bytes += length
                self.peak_operand = max(self.peak_operand, length)
                self.main.append(left + right)
            else:
                raise ValueError(f'Unexpected opcode {op}')


def evaluate(program, observed):
    hooks, finish = program
    require(len(hooks) == len(observed), 'Wrong endpoint count')
    machine = Machine()
    for hook, endpoint in zip(hooks, observed):
        machine.main.append(endpoint)
        machine.execute(hook)
        require(machine.main == [b'caller main stack'], 'Hook main stack imbalance')
    machine.execute(finish)
    require(machine.main == [b'caller main stack'], 'Final main stack imbalance')
    require(machine.alt == [b'caller altstack'], 'Final altstack imbalance')
    return {'fragment_B': sum(map(len, hooks)) + len(finish),
            'endpoint_SHA256_calls': machine.sha_calls,
            'endpoint_SHA256_compression_blocks': machine.compressions,
            'CAT_output_bytes_summed': machine.cat_bytes,
            'largest_CAT_output_B': machine.peak_operand,
            'peak_additional_altstack_items': machine.peak_alt}


def negative_controls(program, tips):
    count = 0
    for i, original in enumerate(tips):
        variants = [original[:-1], original + b'\x00', bytes([original[0] ^ 1]) + original[1:]]
        if i + 1 < len(tips):
            variants.append(tips[i + 1])
        for variant in variants:
            changed = list(tips)
            changed[i] = variant
            try:
                evaluate(program, changed)
            except CheckFailed:
                count += 1
            else:
                raise ValueError(f'Accepted a changed endpoint at position {i}')
    return count


def run():
    rows = []
    for radix, (opening_count, witness_bytes) in ARCHIVED.items():
        row = {'radix': radix, 'endpoints': opening_count,
               'T2124_archived_full_witness_B': witness_bytes, 'modes': {}}
        for case in range(2):
            tips, observed = fixture(radix, case)
            for mode in ('direct', 'linear', 'balanced'):
                program = compile_checks(tips, mode)
                measured = evaluate(program, observed)
                if case == 0:
                    measured['negative_controls_rejected'] = negative_controls(program, tips)
                    row['modes'][mode] = measured
                else:
                    require(all(row['modes'][mode][k] == v for k, v in measured.items()),
                            'Fixed-shape metrics varied with the signature')
        direct = row['modes']['direct']
        linear = row['modes']['linear']
        balanced = row['modes']['balanced']
        require(direct['fragment_B'] == 34 * opening_count, 'Literal accounting mismatch')
        require(balanced['fragment_B'] == linear['fragment_B'], 'Schedule byte counts differ')
        require(balanced['endpoint_SHA256_compression_blocks'] == linear['endpoint_SHA256_compression_blocks'], 'Hash work differs')
        require(balanced['CAT_output_bytes_summed'] < linear['CAT_output_bytes_summed'], 'No CAT volume saving')
        row['fragment_B_saved_vs_direct'] = direct['fragment_B'] - balanced['fragment_B']
        require(row['fragment_B_saved_vs_direct'] > 0, 'No fragment byte saving')
        rows.append(row)
    print(json.dumps({'status': 'PASS', 'rows': rows,
                      'scope': 'Endpoint hooks in a restricted interpreter. CAT volume sums logical output lengths. Full leaf integration, native CPU cost, wallet backup safety and deployment remain open.'}, sort_keys=True))


if __name__ == '__main__':
    run()
