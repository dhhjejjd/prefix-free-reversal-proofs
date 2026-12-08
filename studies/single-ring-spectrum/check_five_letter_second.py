"""Regression against the actual reverse subset automaton; not the proof."""
from single_ring_all_stripes import marked, minimal_q
from rotation_gap import reverse_masks


def block(m, k, v):
    u = pow(v, -1, m)
    return frozenset(i*u % m for i in range(1, k))


def prediction(m):
    d = m//2
    U = (2*m+9)*2**(d-2+(m%2))+6
    if m == 3:
        return [(20, {frozenset()})]
    if m % 2:
        both = {block(m, d, d), block(m, d, d+1)}
        return [(U-1, both)] if d % 3 == 1 else [(U, {block(m, d, d-1)}), (U-1, both)]
    if m in (4, 8, 10, 12):
        return [(17*2**(d-1)+1, {frozenset(range(2,m,2))})]
    if m == 6:
        return [(63, {frozenset({1,3})})]
    if d % 2:
        return [(U, {block(m, d-1, d-2)})]
    return [(U-1, {block(m, d-1, d-1), block(m, d-1, d+1)})]


if __name__ == '__main__':
    for m in range(3, 17):
        bins = {}
        for mask in range(1<<(m-1)):
            D = frozenset(i for i in range(1,m) if mask & (1<<(i-1)))
            if minimal_q(m,D) == 1:
                R = len(reverse_masks(marked(m,D)))
                bins.setdefault(R,set()).add(D)
        order = sorted(bins,reverse=True)
        expected = prediction(m)
        actual = [(r,bins[r]) for r in order[1:len(expected)+1]]
        assert actual == expected, (m,actual,expected)
        print(m,order[:len(expected)+1])
