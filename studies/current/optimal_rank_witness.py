#!/usr/bin/env python3
"""Construct and prune a DFA attaining the exact minimum letter rank."""
import argparse
import json
from exact_reversal import pull
from spectrum_witness import edge_table, reverse_machine, upright


def least_rank(n, r):
    if (n, r) == (1, 1):
        return 0
    if min(n, r) < 2 or (n - 1).bit_length() > r or (r - 1).bit_length() > n:
        raise ValueError("unrealizable unrestricted-alphabet pair")
    if n == 2 and r <= 3:
        return 1
    if n <= 3 or (n - 1).bit_length() <= r - 1:
        return 2
    if n <= 3 << (r - 2):
        return 3
    return 4


def ordered_upright(small, large):
    # States 0 and 1 are the comparable lo/hi pair.
    n = small
    top = (1 << n) - 1
    S = {0, top, *(1 << i for i in range(1, n))}
    while len(S) < large:
        # Avoid scanning the forbidden pattern on the two anchors.
        for rest in range(1 << (n - 2)):
            for low in (0, 2, 3):
                S.add((rest << 2) | low)
                if len(S) == large:
                    break
            if len(S) == large:
                break
    assert len(S) == large
    letters = [edge_table(n, x, 1, 0) for x in sorted(S)]
    letters += [[q] * n for q in range(n)]
    return {"start": 0, "final": [1], "letters": letters}


def two_constants(both):
    return {"start": 0, "final": [1], "letters": [[1, 1], [0, 0]] if both else [[1, 1]]}


def prune(dfa):
    letters = dfa["letters"]

    def tree(seed, step):
        seen, todo, used = {seed}, [seed], set()
        for x in todo:
            for i, a in enumerate(letters):
                target = step(a, x)
                if target not in seen:
                    used.add(i)
                    seen.add(target)
                    todo.append(target)
        return used

    F = sum(1 << i for i in dfa["final"])
    labels = tree(dfa["start"], lambda a, x: a[x]) | tree(F, pull)
    return {**dfa, "letters": [letters[i] for i in sorted(labels)]}


def full_compression(r):
    """Alphabet-optimal full compression among rank-four witnesses."""
    if r == 2:
        d = {"start": 0, "final": [0], "letters": [[1, 0], [0, 0]]}
        return reverse_machine(d)
    letters = []
    # ★ is state 0, ordinary points are 1,...,r-1.
    for u in range(1, 1 << (r - 1)):
        members = [i for i in range(1, r) if u >> (i - 1) & 1]
        destination = members[1] if len(members) == 2 and members[0] == 1 else 1
        letters.append(edge_table(r, u << 1, 0, destination))
    return reverse_machine({"start": 0, "final": [0], "letters": letters})


def expand_with_rank(n, t):
    """Hand-proved bounded-rank full expansion, with O(2^(n-t)+n) letters."""
    if not (2 <= t <= n):
        raise ValueError("full expansion construction requires 2 <= rank <= n")
    control = t - 2
    payload = n - control
    letters = []
    for x in range(1, (1 << payload) - 1, 2):
        # x's low bit is 1, so each payload-complement pair appears once.
        letters.append([i + 2 for i in range(control)] +
                       [int(not (x >> i & 1)) for i in range(payload)])
    fixed = list(range(t)) + [0] * (n-t)
    for i in range(2, t):
        for dest in (0, 1):
            col = fixed.copy()
            col[i] = dest
            letters.append(col)
    for u in (0, 1):
        for v in (0, 1):
            col = fixed.copy()
            col[0], col[1] = u, v
            letters.append(col)
    letters.extend([q] * n for q in range(n))
    return prune({"start": 0, "final": [1], "letters": letters})

def rank_witness(n, r):
    rank = least_rank(n, r)
    if rank == 0:
        return {"start": 0, "final": [], "letters": []}
    if rank == 1:
        raw = two_constants(r == 3)
    elif n.bit_count() == 1 and n.bit_length() == r+1:
        return full_compression(r)
    elif n <= r:
        raw = upright(n, r)
    elif (n, r) == (3, 2):
        raw = reverse_machine(two_constants(True))
    elif rank == 3:
        raw = reverse_machine(ordered_upright(r, n))
    else:
        raw = reverse_machine(upright(r, n))
    return prune(raw)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    p.add_argument("r", type=int)
    p.add_argument("--expansion-rank", type=int, help="use the bounded-rank drive construction when r=2^n")
    arg = p.parse_args()
    if arg.expansion_rank is not None:
        if arg.r < 1 or arg.r.bit_count() != 1 or arg.r.bit_length() != arg.n+1:
            p.error("--expansion-rank requires r=2^n")
        answer = expand_with_rank(arg.n, arg.expansion_rank)
    else:
        answer = rank_witness(arg.n, arg.r)
    print(json.dumps(answer, separators=(",", ":")))
