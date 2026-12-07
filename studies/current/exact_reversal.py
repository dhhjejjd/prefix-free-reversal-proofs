#!/usr/bin/env python3
"""Exact minimal state count for reversal of a finite, complete DFA.

JSON input: {"start": 0, "final": [1], "letters": [[1, 0], [0, 0]]}.
Each letter is an array mapping state numbers to state numbers.
No third-party dependencies. The one-permutation case does not expand full
mask orbits. Other cases use explicit orbits of reached representatives.
"""
from collections import defaultdict, deque
from functools import reduce
from math import gcd, lcm
import argparse
import json
import sys


def trim(start, final, letters):
    if not isinstance(start, int) or start < 0:
        raise ValueError("start must be a nonnegative state number")
    if (not letters and start != 0):
        raise ValueError("with no letters use start=0 (only one state is accessible)")
    n = len(letters[0]) if letters else 1
    if not 0 <= start < n:
        raise ValueError("start outside the state set")
    if any(len(f) != n or any(not isinstance(q, int) or not 0 <= q < n for q in f)
           for f in letters):
        raise ValueError("all letters must be complete maps on the same state set")
    if any(not isinstance(q, int) or not 0 <= q < n for q in final):
        raise ValueError("final state outside the state set")
    known, order = {start: 0}, [start]
    for q in order:
        for f in letters:
            r = f[q]
            if r not in known:
                known[r] = len(order)
                order.append(r)
    bits = sum(1 << known[q] for q in set(final) if q in known)
    return len(order), bits, [tuple(known[f[q]] for q in order) for f in letters]


def pull(f, mask):
    return sum(((mask >> q) & 1) << i for i, q in enumerate(f))


def explicit_orbits(seed, perm, singular):
    seen, reps = set(), deque()

    def add(x):
        if x in seen:
            return
        orbit = [x]
        seen.add(x)
        # At this point seen is a union of completed orbits and the
        # current orbit prefix. Distinct permutation orbits never meet.
        for y in orbit:
            for f in perm:
                z = pull(f, y)
                if z not in seen:
                    seen.add(z)
                    orbit.append(z)
        reps.append(orbit)

    add(seed)
    while reps:
        for x in reps.popleft():
            for f in singular:
                add(pull(f, x))
    return len(seen)


def cycle_data(f):
    rows, inverse = [], [None] * len(f)
    for q in range(len(f)):
        if inverse[q] is not None:
            continue
        row, r = [], q
        while inverse[r] is None:
            inverse[r] = (len(rows), len(row))
            row.append(r)
            r = f[r]
        rows.append(row)
    return rows, inverse


def row_signature(row):
    # A straightforward quadratic-in-cycle-length implementation.
    n = len(row)
    period = next(k for k in range(1, n + 1)
                  if n % k == 0 and row == row[k:] + row[:k])
    canon, offset = min((row[k:] + row[:k], k) for k in range(period))
    return canon, offset, period


def same_phase(signature, other, periods):
    # Pairwise gcd compatibility is equivalent to the generalized CRT.
    phase = [x - y for x, y in zip(signature, other)]
    return all((phase[i] - phase[j]) % gcd(periods[i], periods[j]) == 0
               for i in range(len(phase)) for j in range(i))


def cyclic_orbits(seed, perm, singular):
    cycles, pos = cycle_data(perm)
    buckets, todo = defaultdict(list), deque()
    total = 0

    def add(x):
        nonlocal total
        rows = tuple(tuple((x >> q) & 1 for q in c) for c in cycles)
        canons, offsets, periods = zip(*(row_signature(row) for row in rows))
        cell = buckets[canons]
        if any(same_phase(offsets, old, periods) for old in cell):
            return
        cell.append(offsets)
        todo.append((rows, periods))
        total += reduce(lcm, periods, 1)

    add(seed)
    while todo:
        rows, periods = todo.popleft()
        for f in singular:
            coords = tuple(pos[q] for q in f)
            step_period = reduce(lcm, (periods[i] for i, _ in set(coords)), 1)
            for k in range(step_period):
                pattern = sum(rows[i][(j + k) % len(rows[i])] << q
                              for q, (i, j) in enumerate(coords))
                add(pattern)
    return total


def reversal_count(start, final, letters, *, method="auto"):
    n, seed, cols = trim(start, final, letters)
    perm = [f for f in cols if len(set(f)) == n]
    nonperm = [f for f in cols if len(set(f)) != n]
    if method == "cyclic" and len(perm) != 1:
        raise ValueError("cyclic method requires exactly one permutation letter after trim")
    if method != "explicit" and len(perm) == 1:
        return cyclic_orbits(seed, perm[0], nonperm)
    return explicit_orbits(seed, perm, nonperm)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", nargs="?", default="-")
    p.add_argument("--method", choices=["auto", "explicit", "cyclic"], default="auto")
    opts = p.parse_args()
    if opts.input == "-":
        d = json.load(sys.stdin)
    else:
        with open(opts.input, encoding="utf-8") as f:
            d = json.load(f)
    print(reversal_count(d["start"], d["final"], d["letters"], method=opts.method))


if __name__ == "__main__":
    main()
