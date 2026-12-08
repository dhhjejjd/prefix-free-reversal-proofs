"""Exact reversal count given a valid deficit promise and the phase condition.

Coordinates are the core states. A mask's set bits are holes (unoccupied
coordinates). A None in the ordinary read table is the unique final exit.
"""
from collections import deque


def reversal_deficit(spin, read, start, budget):
    """Return (missing_count, reverse_minimum, missing_masks).

    Requires an accessible source DFA, a true upper bound budget on its
    reversal deficit, and local compatibility at every long anchor. The
    superpolynomial phase theorem guarantees the latter for its inputs.
    Violating the budget is not in general detected by this routine.
    """
    k = len(spin)
    if len(read) != k or sorted(spin) != list(range(k)) or not 0 <= start < k:
        raise ValueError("invalid core table")
    if any(v is not None and not 0 <= v < k for v in read):
        raise ValueError("invalid core coordinate")
    exits = [i for i, v in enumerate(read) if v is None]
    if len(exits) != 1 or budget < 0:
        raise ValueError("expected one final exit and a nonnegative budget")
    exit_ = exits[0]
    long = {exit_}
    at = spin[exit_]
    while at != exit_:
        long.add(at)
        at = spin[at]
    if len(long) < 2:
        raise ValueError("the exit cycle must have at least two states")
    accessible = {start}
    queue = deque([start])
    while queue:
        i = queue.popleft()
        for j in (spin[i], read[i]):
            if j is not None and j not in accessible:
                accessible.add(j)
                queue.append(j)
    if len(accessible) != k:
        raise ValueError("source core is not accessible")
    short = [i for i in range(k) if i not in long]
    if 1 << len(short) > budget:
        raise ValueError("the proved baseline already exceeds the budget")
    full = (1 << k) - 1
    pin = 1 << exit_
    seeds = {full, full ^ pin}
    unread = full ^ sum(1 << j for j in set(read) - {None})

    def subsets(mask):
        current = mask
        while True:
            yield current
            if current == 0:
                break
            current = (current - 1) & mask

    def next_rot(mask):
        return sum(((mask >> j) & 1) << i for i, j in enumerate(spin))

    def next_gate(mask):
        return pin | sum(((mask >> j) & 1) << i
                         for i, j in enumerate(read) if j is not None)

    def predecessors(target):
        yield sum(((target >> i) & 1) << j for i, j in enumerate(spin))
        if not target & pin:
            return
        zero, one = 0, 0
        for i, j in enumerate(read):
            if j is None:
                continue
            mark = 1 << j
            if target >> i & 1:
                one |= mark
            else:
                zero |= mark
        if zero & one:
            return
        for free in subsets(unread):
            yield one | free

    good = set(seeds)

    def reachable_under_budget(target):
        seen = {target}
        frontier = deque([target])
        while frontier:
            x = frontier.popleft()
            if x in good:
                return True
            for y in predecessors(x):
                if y in good:
                    return True
                if y not in seen:
                    seen.add(y)
                    if len(seen) > budget:
                        return True
                    frontier.append(y)
        return False

    missing = set(subsets(sum(1 << i for i in short)))
    frontier = deque(missing)
    while frontier:
        x = frontier.popleft()
        for y in (next_rot(x), next_gate(x)):
            if y in good or y in missing:
                continue
            if reachable_under_budget(y):
                good.add(y)
            else:
                missing.add(y)
                frontier.append(y)
    return len(missing), 1 + (1 << k) - len(missing), missing
