"""Test finite-field versions of Le Floch's two translation charts."""

from itertools import product
from math import isqrt


def positive_halves(prime):
    """Enumerate P stable under doubling with F_p^* the disjoint union P and -P."""
    unused = set(range(1, prime))
    pairs = []
    while unused:
        seed = min(unused)
        orbit = {seed}
        value = 2 * seed % prime
        while value != seed:
            orbit.add(value)
            value = 2 * value % prime
        opposite = {-x % prime for x in orbit}
        if orbit & opposite:
            return
        pairs.append((orbit, opposite))
        unused -= orbit | opposite
    for choices in product(*pairs):
        yield set.union(*choices)


def table(prime, positive):
    chart = [t if t in positive else 2 * t % prime for t in range(prime)]
    inverse = [0] * prime
    for t, image in enumerate(chart):
        inverse[image] = t
    return [
        [
            inverse[(chart[y] - x) % prime] if x in positive else (y - x) % prime
            for y in range(prime)
        ]
        for x in range(prime)
    ]


def first_failure(rows):
    for x, y, z in product(range(len(rows)), repeat=3):
        middle = rows[z][rows[x][rows[x][z]]]
        rhs = rows[y][rows[middle][y]]
        if rhs != x:
            return (x, y, z), rhs
    return None


if __name__ == "__main__":
    for prime in range(3, 128, 2):
        if any(prime % k == 0 for k in range(2, isqrt(prime) + 1)):
            continue
        count = 0
        for positive in positive_halves(prime):
            failed = first_failure(table(prime, positive))
            if failed is None:
                raise RuntimeError(f"Model found for p={prime} and P={sorted(positive)}")
            if prime == 7 and count == 0:
                print(f"p=7, P={sorted(positive)}, (x,y,z)={failed[0]}, RHS={failed[1]}")
            count += 1
        if count:
            print(f"p={prime}: {count} tables refuted")
