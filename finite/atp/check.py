"""Independently check and optionally display one orbit certificate, read from stdin."""

import argparse
import json
import sys


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check(data, show_steps=False):
    m = data['period']
    require(m > 1 and m % 2 == 1, 'expected odd period greater than one')
    powers = {1}
    k = 2 % m
    while k != 1:
        powers.add(k)
        k = 2 * k % m

    def b(x):
        return x + m if x < m else ((x - m) * ((m + 1) // 2)) % m

    def theta(x):
        return x // m * m + 2 * (x % m) % m

    def name(x):
        return ('V' if x < m else 'W') + str(x % m)

    conclusions = []
    for idx, (op, *args) in enumerate(data['steps']):
        if op == 'row':
            base, k, i = args
            require(base in (0, m) and k in powers and 0 <= i < m, 'invalid row')
            result = (base + (-k) % m, base + i, base + (i + k) % m)
        elif op in ('unit', 'diag', 'inverse'):
            x, = args
            require(0 <= x < 2 * m, 'invalid orbit label')
            result = {'unit': (0, x, x), 'diag': (x, x, 0), 'inverse': (x, 0, b(x))}[op]
        else:
            if op == 'cancel':
                missing, *args = args
            require(all(0 <= i < idx for i in args), 'invalid parent')
            parents = [conclusions[i] for i in args]
            if op == 'rotate':
                (x, y, z), = parents
                result = (y, z, b(x))
            elif op in ('sq', 'image', 'preimage'):
                (x, y, z), (a, u, v) = parents
                if op == 'sq':
                    require(x == a and z == u, 'square premises disagree')
                    result = (theta(x), y, v)
                elif op == 'image':
                    require(theta(x) == a and y == u, 'image premises disagree')
                    result = (x, z, v)
                else:
                    require(theta(x) == a and z == v, 'preimage premises disagree')
                    result = (x, u, y)
            elif op == 'cancel':
                left, right = parents
                require(idx == len(data['steps']) - 1 and missing in (0, 1, 2), 'invalid conclusion')
                for j in range(3):
                    if j != missing:
                        require(left[j] == right[j], 'cancellation premises disagree')
                result = (left[missing], right[missing])
                require(result[0] // m == result[1] // m and result[0] != result[1],
                        'the equality does not contradict either individual orbit injection')
            else:
                raise ValueError(f'unknown rule {op}')
        conclusions.append(result)
        if show_steps:
            print(f'{idx:3} {op:8} ' + ' '.join(map(name, result)))

    require(bool(conclusions) and len(conclusions[-1]) == 2, 'missing contradiction')
    a, b = conclusions[-1]
    print(f'Period {m} excluded in {len(conclusions)} steps: {name(a)} = {name(b)}.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--trace', action='store_true', help='display indexed product facts')
    args = parser.parse_args()
    check(json.load(sys.stdin), args.trace)
