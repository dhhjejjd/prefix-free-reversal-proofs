"""Small-table regression, not a proof of the extremum."""
from single_ring_all_stripes import marked, minimal_q
from rotation_gap import reverse_masks


def predicted(d):
    evens = set(range(2, 2*d, 2))
    if d == 1:
        return 18, [set()]
    if d == 3:
        return 69, [evens, {1, 4}]
    j = (d+1)//2
    stripe = set(range(1, 2*j, 2)) | set(range(2*j+2, 2*d, 2))
    if d % 2:
        return (10*d+27)*2**(d-3)+6, [stripe]
    return (4*d+9)*2**(d-1)+6, [stripe]


if __name__ == '__main__':
    for m in range(2, 13):
        d = m//2
        largest, winners = 0, []
        for bits in range(1<<(m-1)):
            stripe = {i for i in range(1, m) if bits & (1<<(i-1))}
            if minimal_q(m, stripe) != 1:
                continue
            value = len(reverse_masks(marked(m, stripe)))
            if value > largest:
                largest, winners = value, []
            if value == largest:
                winners.append(stripe)
        p, w = ((4*d+11)*2**d+6, [set(range(1,m,2))]) if m%2 else predicted(d)
        assert largest == p and set(map(frozenset, winners)) == set(map(frozenset, w))
        print(m, largest, winners)
