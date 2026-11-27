"""Enumerate necessary orbit parameters for finite models of E13102."""

from argparse import ArgumentParser
from collections import defaultdict
from functools import cache
from math import gcd, isqrt, lcm


@cache
def divisors(n):
    small = [i for i in range(1, isqrt(n) + 1) if n % i == 0]
    return small + [n // i for i in reversed(small) if i * i != n]


def cycle_lengths(limit):
    """Group odd moduli by the multiplicative order of 2."""
    smallest = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if smallest[p] == p:
            for n in range(p * p, limit + 1, p):
                if smallest[n] == n:
                    smallest[n] = p
    order = [1] * (limit + 1)
    groups = defaultdict(list)
    max_period = isqrt((limit - 1) // 2)
    for n in range(3, limit + 1, 2):
        p = smallest[n]
        if p == n:
            period = n - 1
            remaining = period
            while remaining > 1:
                factor = smallest[remaining]
                while remaining % factor == 0:
                    remaining //= factor
                while period % factor == 0 and pow(2, period // factor, n) == 1:
                    period //= factor
        elif (n // p) % p == 0:
            period = order[n // p]
            if pow(2, period, n) != 1:
                period *= p
        else:
            period = lcm(order[n // p], order[p])
        order[n] = period
        if 3 <= period <= max_period and period % 2:
            groups[period].append(n)
    return order, groups


def distinguished(length, period, order):
    """Check the pointed-orbit divisors and the disjoint sumsets."""
    if any(order[k] != period for k in divisors(length) if k > 1):
        return False
    powers = [pow(2, k, length) for k in range(period)]
    sums = {(a + b) % length for a in powers for b in powers}
    return all((-s) % length not in sums for s in sums)


def free_affine_orbit(length, period, h):
    """Can j ↦ 2^h j+c on Z/length act freely with order period/h?"""
    a = 2**h
    r = period // h

    def geometric(k):
        return (a**k - 1) // (a - 1)

    shift = length // gcd(length, geometric(r))
    return all(
        (shift * geometric(k)) % gcd(a**k - 1, length) != 0
        for k in divisors(r) if k < r
    )


def representable(blocks, limit):
    """Reachable nonnegative sums of blocks, packed as bits."""
    mask = (1 << (limit + 1)) - 1
    totals = 1
    for length in sorted(blocks):
        step = length
        while step <= limit:
            totals = (totals | (totals << step)) & mask
            step *= 2
    return totals


def search(limit, excluded):
    order, by_period = cycle_lengths(limit)
    survivors = []
    for period, lengths in by_period.items():
        marked = [m for m in lengths if m not in excluded and distinguished(m, period, order)]
        if not marked:
            continue
        blocks = {
            h * length
            for length in lengths for h in divisors(period)
            if h * length <= limit and free_affine_orbit(length, period, h)
        }
        sums = representable(blocks, limit)
        modulus = 2 * period**2
        for n in range(1 + modulus, limit + 1, modulus):
            for m in marked:
                if m <= n and (sums >> (n - m)) & 1:
                    survivors.append((n, period, m))
    return sorted(survivors)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('limit', type=int, help='inclusive upper bound on reduced model order')
    parser.add_argument('--exclude', type=int, nargs='*', default=[],
                        help='distinguished orbit lengths independently excluded')
    parser.add_argument('--first', type=int, default=10, help='number of survivors to display')
    args = parser.parse_args()
    if args.limit < 1:
        parser.error('the order limit must be positive')
    survivors = search(args.limit, set(args.exclude))
    print(f'{len(survivors)} surviving (n, e, m) triples through {args.limit}')
    for n, e, m in survivors[:args.first]:
        print(f'n={n}, e={e}, m={m}')


if __name__ == '__main__':
    main()
