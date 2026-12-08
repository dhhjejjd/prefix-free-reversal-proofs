"""Check predictions on small odd rings against direct reverse masks."""
from itertools import combinations
from rotation_gap import reverse_masks
from single_ring_all_stripes import marked, minimal_q


def equals_next_predicate(m, D):
    d = m//2
    if len(D) != d-1 or 1 not in D or any((-x)%m in D for x in D):
        return False
    p = [(x,y) for x,y in combinations(D,2)
         if (x-y)%m not in D and (y-x)%m not in D]
    if len(p) != 1:
        return False
    a,b = p[0]
    for rm in (a,b):
        for x,y,z in combinations(D-{rm},3):
            for i,j in ((y,z),(z,y)):
                if all((v-u)%m not in D for u,v in ((x,i),(i,j),(j,x))):
                    return False
    return True


if __name__ == '__main__':
    for d in range(3,10):
        m = 2*d+1
        V = 3*(2*m+9)*2**(d-3)+6
        values, untagged = set(),set()
        for k in range(d+1):
            for s in combinations(range(1,m-1), k):
                if any(y==x+1 for x,y in zip(s,s[1:])):
                    continue
                D = set(s)
                assert minimal_q(m,D) == 1
                R = len(reverse_masks(marked(m,D)))
                values.add(R)
                assert (R == V) == equals_next_predicate(m,D), (m,s,R,V)
                if len(D)==d-1 and 1 not in D:
                    untagged.add(R)
        assert sorted(values,reverse=True)[2 if d%3==1 else 3] == V
        assert untagged == {(4*m+9*s+18)*2**(d-2-s)+5 for s in range((d-1)//2+1)}
        print(m,V,flush=True)
