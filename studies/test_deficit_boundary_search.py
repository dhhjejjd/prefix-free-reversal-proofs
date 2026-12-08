"""Independent small comparisons; not used in the general proof."""
from collections import deque
from itertools import product
from random import Random
from deficit_boundary_search import reversal_deficit


def truth(p, r):
    k = len(p)
    n = k + 2
    full_dfa = [tuple(p) + (k + 1, k + 1),
                tuple(k if x is None else x for x in r) + (k + 1, k + 1)]
    reached = {frozenset([k])}
    queue = deque(reached)
    while queue:
        x = queue.popleft()
        for a in full_dfa:
            y = frozenset(i for i in range(n) if a[i] in x)
            if y not in reached:
                reached.add(y)
                queue.append(y)
    misses = set(range(1 << k))
    for x in reached - {frozenset([k])}:
        misses.remove(sum(1 << i for i in range(k) if i not in x))
    return misses, len(reached)


def phase_compatible(p, r, long_len):
    k = len(p)
    pairs = [(i, j) for i in range(long_len, k)
                 for j in range(i+1, k) if r[i] == r[j]]
    if any(r[i] in r[i+1:] for i in range(1, long_len)):
        return False
    allowed = [[] for _ in range(long_len)]
    rot = list(range(k))
    while True:
        allowed[rot[0]].append(tuple((rot[i]-long_len, rot[j]-long_len)
                                     for i, j in pairs))
        rot = [p[i] for i in rot]
        if rot == list(range(k)):
            break
    return all(any(all(b[i] == b[j] for i, j in E) for E in case)
               for b in product((0, 1), repeat=k-long_len) for case in allowed)


def main():
    rng = Random(14)
    checked = []
    for k in range(3, 10):
        for _ in range(100):
            L = rng.randrange(2, k+1)
            p = list(range(1, L)) + [0]
            short = list(range(L, k))
            rng.shuffle(short)
            p += short
            r = [None] + rng.sample(range(k), L-1)
            spare = list(set(range(k)) - set(r[1:]))
            r += [rng.choice(spare) for _ in range(k-L)]
            if not phase_compatible(p, r, L):
                continue
            acc = {0}
            while True:
                nxt = acc | {p[i] for i in acc} | {r[i] for i in acc if r[i] is not None}
                if nxt == acc:
                    break
                acc = nxt
            if len(acc) != k:
                continue
            H, R = truth(p, r)
            missing, reverse, result = reversal_deficit(p, r, 0, len(H))
            if (missing, reverse, result) != (len(H), R, H):
                raise AssertionError((p, r, missing, reverse, R))
            checked.append(len(H))
    if len(checked) < 50:
        raise AssertionError("too few eligible diagnostic fixtures")
    print(f"{len(checked)} diagnostics; minimum deficit tested: {min(checked)}")


if __name__ == "__main__":
    main()
