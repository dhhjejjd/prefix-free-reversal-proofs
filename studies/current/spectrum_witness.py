#!/usr/bin/env python3
"""Construct a minimal DFA for a realizable unrestricted-alphabet pair (n,r).

Outputs the JSON format consumed by exact_reversal.py. Alphabet sizes may grow
with the requested pair; this is not a fixed-alphabet construction.
"""
import argparse
import itertools
import json
from exact_reversal import pull


def extend(required, size, end, forbidden=None):
    selected = set(required)
    assert len(selected) <= size
    for mask in range(end):
        if len(selected) == size:
            break
        if mask != forbidden:
            selected.add(mask)
    assert len(selected) == size
    return sorted(selected)


def edge_table(n, mask, hi, lo):
    return [hi if mask >> i & 1 else lo for i in range(n)]


def upright(n, r):
    """Construct direction n <= r. Every letter has image of size <= 2."""
    q = n - 1
    half = 1 << q
    singles = [1 << i for i in range(q)]
    if r <= half:
        reps = extend([0, *singles], r, half)
        # Use one fixed true destination for all masks, plus n-2
        # navigation letters using the initial singleton.
        letters = [edge_table(n, x << 1, 1, 0) for x in reps]
        letters.extend(edge_table(n, 2, dest, 0) for dest in range(2, n))
        return {"start": 1, "final": [1], "letters": letters}
    top = (1 << n) - 1
    if r % 2:
        reps = extend([0, *singles[1:]], r // 2, half, forbidden=half - 1)
        hi, lo = 0, 1
    else:
        reps = extend([0, *singles], r // 2, half)
        hi, lo = 1, 0
    masks = itertools.chain.from_iterable((x << 1, top ^ (x << 1)) for x in reps)
    letters = [edge_table(n, x, hi, lo) for x in masks]
    letters.extend([dest] * n for dest in range(n))
    return {"start": 0, "final": [hi], "letters": letters}


def reverse_machine(dfa):
    cols = dfa["letters"]
    seed = sum(1 << q for q in dfa["final"])
    todo, seen = [seed], {seed: 0}
    out_cols = [[] for _ in cols]
    for mask in todo:
        for j, f in enumerate(cols):
            y = pull(f, mask)
            if y not in seen:
                seen[y] = len(todo)
                todo.append(y)
            out_cols[j].append(seen[y])
    accepting = [i for i, x in enumerate(todo) if x >> dfa["start"] & 1]
    return {"start": 0, "final": accepting, "letters": out_cols}


def witness(n, r):
    if (n, r) == (1, 1):
        return {"start": 0, "final": [], "letters": [[0]]}
    if min(n, r) < 2 or (n - 1).bit_length() > r or (r - 1).bit_length() > n:
        raise ValueError("pair is not realizable over any finite alphabet")
    if n <= r:
        return upright(n, r)
    return reverse_machine(upright(r, n))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    p.add_argument("r", type=int)
    a = p.parse_args()
    print(json.dumps(witness(a.n, a.r), separators=(",", ":")))


if __name__ == "__main__":
    main()
