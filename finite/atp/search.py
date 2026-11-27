"""Find a ground contradiction on two distinguished E13102 translation orbits.

Run with an odd period m > 1. The input consists solely of the orbit axioms
explained in README.md. Standard output is a proof DAG if a clash is found.
"""

import argparse
import json
import sys


class Contradiction(Exception):
    """Carries the index of an equality between distinct orbit labels."""


def search(period):
    """Saturate product triples whose arguments and output are named orbit points."""
    m = period
    half = (m + 1) // 2

    def b(x):
        return m + x if x < m else ((x - m) * half) % m

    def theta(x):
        return (x // m) * m + 2 * (x % m) % m

    def b_squared(x):
        return b(b(x))

    # Each key admits a single value, by functionality or Latin cancellation.
    tables = [{}, {}, {}]
    work = []
    steps = []

    def add(x, y, z, instruction):
        triple = (x, y, z)
        for missing in (2, 1, 0):
            key = tuple(t for i, t in enumerate(triple) if i != missing)
            prior = tables[missing].get(key)
            if prior is None:
                continue
            old, n = prior
            if old != triple[missing] and old // m == triple[missing] // m:
                steps.append(instruction)
                steps.append(('cancel', missing, n, len(steps) - 1))
                raise Contradiction(len(steps) - 1)
            # Equality across the two different orbits is allowed. No inference
            # using such an equality is needed for the certificates in the module.
            return

        n = len(steps)
        steps.append(instruction)
        work.append((x, y, z, n))
        tables[0][y, z] = (x, n)
        tables[1][x, z] = (y, n)
        tables[2][x, y] = (z, n)

    def extract(final):
        compact = []
        indices = {}
        primitives = {'row', 'unit', 'diag', 'inverse'}

        def visit(n):
            if n not in indices:
                opcode, *args = steps[n]
                if opcode not in primitives:
                    k = 1 if opcode == 'cancel' else 0
                    args[k:] = [visit(i) for i in args[k:]]
                indices[n] = len(compact)
                compact.append([opcode, *args])
            return indices[n]

        visit(final)
        return {'period': m, 'steps': compact}

    try:
        for x in range(2 * m):
            add(0, x, x, ('unit', x))
            add(x, x, 0, ('diag', x))
            add(x, 0, b(x), ('inverse', x))
        k = 1
        while True:
            for i in range(m):
                for base in (0, m):
                    add(base + (-k) % m, base + i, base + (i + k) % m,
                        ('row', base, k, i))
            k = 2 * k % m
            if k == 1:
                break

        _, preimages, products = tables
        for x, y, z, n in work:
            add(y, z, b(x), ('rotate', n))
            tx, ix = theta(x), b_squared(x)
            if (x, z) in products:
                d, q = products[x, z]
                add(tx, y, d, ('sq', n, q))
            if (x, y) in preimages:
                d, q = preimages[x, y]
                add(tx, d, z, ('sq', q, n))
            if (tx, y) in products:
                d, q = products[tx, y]
                add(x, z, d, ('image', n, q))
            if (tx, z) in preimages:
                d, q = preimages[tx, z]
                add(x, d, y, ('preimage', n, q))
            if (ix, y) in products:
                d, q = products[ix, y]
                add(ix, d, z, ('image', q, n))
            if (ix, z) in preimages:
                d, q = preimages[ix, z]
                add(ix, y, d, ('preimage', q, n))
    except Contradiction as clash:
        return extract(clash.args[0])
    print(f'Restricted closure stabilized at {len(work)} retained products.', file=sys.stderr)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('period', type=int)
    args = parser.parse_args()
    if args.period <= 1 or args.period % 2 == 0:
        parser.error('the period must be odd and greater than one')
    certificate = search(args.period)
    if certificate is None:
        print('No contradiction in this restricted closure.', file=sys.stderr)
        return 1
    print(json.dumps(certificate, separators=(',', ':')))
    return 0


if __name__ == '__main__':
    sys.exit(main())
