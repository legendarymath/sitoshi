"""Count and execute rank-one constraints for a public-weight scalar congruence.

Test convention: z = k + e * sum(a_i * d_i) modulo the secp256k1 order.
The public verifier specializes coefficients to e*a_i mod N. Both schedules
get this optimization. A universal fixed circuit with variable weight wires
would have different costs. Input scalars and k are private 256-bit words.
Their origin, canonical derivation, and nonce-point binding belong to the
surrounding proof. The checker uses synthetic witnesses and emits no ZK proof.
"""
import hashlib
import json
from dataclasses import dataclass

N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
P = (1 << 64) - (1 << 32) + 1
B = 1 << 16
L = 16
MASK = B - 1


def digits(value, width):
    if not 0 <= value < B ** width:
        raise ValueError('integer outside limb vector')
    return [(value >> (16 * i)) & MASK for i in range(width)]


def fixture(label, index):
    raw = hashlib.sha512(f'Sitoshi/BIP84/scalar-cost/v1/{label}/{index}'.encode()).digest()
    return int.from_bytes(raw, 'big') % (N - 1) + 1


@dataclass
class Step:
    indices: list
    quotient: list
    output: list
    intermediate: bool
    carry_width: int
    carry_columns: list


class Circuit:
    def __init__(self, weights, fused):
        if not weights or any(not 0 <= w < N for w in weights):
            raise ValueError('invalid public weights')
        self.weights = tuple(weights)
        self.size = 0
        self.ranges = []
        self.equations = []
        self.steps = []
        self.inputs = [self.vector(L) for _ in weights]
        self.mask = self.vector(L)
        self.public = list(range(self.size, self.size + L))
        self.size += L
        groups = [list(range(len(weights)))] if fused else [[i] for i in range(len(weights))]
        previous = self.mask
        for pos, indices in enumerate(groups):
            intermediate = pos + 1 < len(groups)
            output = self.vector(L) if intermediate else self.public
            self.add_step(indices, previous, output, intermediate)
            previous = output

    def ranged(self, width):
        wire = self.size
        self.size += 1 + width
        self.ranges.append((wire, width))
        return wire

    def vector(self, length):
        return [self.ranged(16) for _ in range(length)]

    def add_step(self, indices, previous, output, intermediate):
        # The bound permits every 256-bit input word, including a noncanonical
        # representative. The quotient never needs a native 256-bit field wire.
        word_max = B ** L - 1
        quotient_max = word_max * (1 + sum(self.weights[i] for i in indices)) // N
        quotient = self.vector(max(1, (quotient_max.bit_length() + 15) // 16))
        count = max(2 * L - 1, len(quotient) + L - 1)
        columns = [[] for _ in range(count)]
        for i in indices:
            for shift, coefficient in enumerate(digits(self.weights[i], L)):
                if coefficient:
                    for j, wire in enumerate(self.inputs[i]):
                        columns[shift + j].append((wire, coefficient))
        for shift, coefficient in enumerate(digits(N, L)):
            if coefficient:
                for j, wire in enumerate(quotient):
                    columns[shift + j].append((wire, -coefficient))
        for j in range(L):
            columns[j].extend([(previous[j], 1), (output[j], -1)])

        # Store signed carries as biased unsigned words. For each column the
        # absolute uncarried sum is bounded even when all its limbs are maximal.
        # The first and last carry are fixed to zero. With ranged limbs and
        # carries, |residual| < P lifts each field equation to integer equality.
        raw_bound = (len(indices) + 1) * L * MASK * MASK + 2 * MASK
        bias = 1 << ((raw_bound + B - 2) // (B - 1)).bit_length()
        carry_width = bias.bit_length()
        if raw_bound + (B + 1) * bias >= P or (1 << carry_width) >= P:
            raise ValueError('column could wrap in the proof field')
        carry_columns = []
        incoming = None
        for j, terms in enumerate(columns):
            constant = 0
            if incoming is not None:
                terms.append((incoming, 1))
                constant -= bias
            outgoing = None
            if j + 1 < count:
                outgoing = self.ranged(carry_width)
                constant += B * bias
            # The witness generator solves for outgoing. The checker always
            # evaluates the entire equation, including the terminal column.
            carry_columns.append((terms, constant, outgoing))
            full = terms if outgoing is None else terms + [(outgoing, -B)]
            self.equations.append((full, constant))
            incoming = outgoing
        self.steps.append(Step(indices, quotient, output, intermediate, carry_width, carry_columns))

    def witness(self, private, mask):
        if len(private) != len(self.inputs):
            raise ValueError('wrong number of private words')
        values = [0] * self.size

        def put(wire, value, width):
            if not 0 <= value < (1 << width):
                raise ArithmeticError('witness range')
            values[wire] = value
            for bit in range(width):
                values[wire + 1 + bit] = (value >> bit) & 1

        def put_vector(wires, value):
            for wire, digit in zip(wires, digits(value, len(wires))):
                put(wire, digit, 16)

        put_vector(self.mask, mask)
        for wires, scalar in zip(self.inputs, private):
            put_vector(wires, scalar)
        acc = mask
        for step in self.steps:
            total = acc + sum(self.weights[i] * private[i] for i in step.indices)
            q, acc = divmod(total, N)
            put_vector(step.quotient, q)
            if step.intermediate:
                put_vector(step.output, acc)
            else:
                for wire, digit in zip(self.public, digits(acc, L)):
                    values[wire] = digit
            for terms, constant, outgoing in step.carry_columns:
                numerator = constant + sum(values[w] * c for w, c in terms)
                if outgoing is None:
                    if numerator:
                        raise ArithmeticError('nonzero terminal carry')
                else:
                    value, remainder = divmod(numerator, B)
                    if remainder:
                        raise ArithmeticError('nonintegral carry')
                    put(outgoing, value, step.carry_width)
        return values

    def accepts(self, values, response):
        if len(values) != self.size or not 0 <= response < N:
            return False
        if any(not 0 <= v < P for v in values):
            return False
        if [values[w] for w in self.public] != digits(response, L):
            return False
        for wire, width in self.ranges:
            bits = values[wire + 1:wire + 1 + width]
            if any((b * (b - 1)) % P for b in bits):
                return False
            if (sum(b << j for j, b in enumerate(bits)) - values[wire]) % P:
                return False
        return all((c + sum(values[w] * a for w, a in terms)) % P == 0
                   for terms, c in self.equations)

    def counts(self):
        boolean = sum(width for _, width in self.ranges)
        linear = len(self.ranges) + len(self.equations)
        return {'boolean_rows': boolean, 'packing_rows': len(self.ranges),
                'column_rows': len(self.equations), 'total_rank_one_rows': boolean + linear,
                'nonzero_column_wire_terms': sum(len(t) for t, _ in self.equations),
                'quotient_vectors': len(self.steps)}


def exercise(weights, challenge, private, mask):
    response = (mask + challenge * sum(a * d for a, d in zip(weights, private))) % N
    effective = [(challenge * a) % N for a in weights]
    result = {}
    for label, fused in [('sequential', False), ('single_reduction', True)]:
        circuit = Circuit(effective, fused)
        witness = circuit.witness(private, mask)
        if not circuit.accepts(witness, response):
            raise AssertionError('honest witness rejected')
        # Keep the range decomposition valid when altering a quotient or carry.
        # This exercises the arithmetic equations separately from bit packing.
        qwire = circuit.steps[0].quotient[0]
        cwire = circuit.steps[0].carry_columns[0][2]
        for wire in [qwire, cwire]:
            witness[wire] ^= 1
            witness[wire + 1] ^= 1
            if circuit.accepts(witness, response):
                raise AssertionError('altered ranged integer accepted')
            witness[wire] ^= 1
            witness[wire + 1] ^= 1
        changed = (response + 1) % N
        for wire, digit in zip(circuit.public, digits(changed, L)):
            witness[wire] = digit
        if circuit.accepts(witness, changed):
            raise AssertionError('altered public response accepted')
        result[label] = circuit.counts()
    return result


def main():
    for weights, e, private, k in [([0, 0, 0], 1, [0, N - 1, 1], 0),
                                   ([N - 1] * 3, 1, [N - 1] * 3, N - 1),
                                   ([1, 1, 1], N - 1, [N - 1] * 3, 1)]:
        exercise(weights, e, private, k)
    for spending in [1, 16, 64, 256]:
        count = spending + 2
        row = exercise([fixture('weight', i) for i in range(count)], fixture('challenge', count),
                       [fixture('secret', i) for i in range(count)], fixture('mask', count))
        before = row['sequential']['total_rank_one_rows']
        after = row['single_reduction']['total_rank_one_rows']
        if after >= before:
            raise AssertionError('no constraint-count improvement on this panel')
        print(json.dumps({'spending_keys': spending, 'parent_keys': 2,
                          'saved_rank_one_rows': before - after, **row}), flush=True)
    print(json.dumps({'status': 'verified', 'scope': 'Specialized public coefficients and private scalar congruence. Transcript binding, SHA-512, nonce derivation, proof bytes, verification time and Core block CPU are outside the count.'}))


if __name__ == '__main__':
    main()
