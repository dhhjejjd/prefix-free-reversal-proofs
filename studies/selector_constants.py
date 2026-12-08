"""Exact collision repair by sorting, plus a verifier for the dense support."""
from itertools import combinations
from shared_core_gap import collisions, difference_overlaps, weighted_ideal


def collision_loss_sorted(T):
    records=[]
    for d,overlap in difference_overlaps(T).items():
        for k in range(1,len(overlap)+1):
            for X in combinations(overlap,k):
                low=X[0]
                shape=tuple(x-low for x in X)
                records.extend(((shape,low),(shape,low+d)))
    records.sort()
    old=None
    total=0
    for shape,start in records:
        if old and old[0]==shape and old[1]!=start:
            total+=old[1]+1
        old=shape,start
    return total


def dense_support_ok(S):
    S=sorted(set(S))
    w=len(S)
    return bool(w and S[0]>=0 and S[-1]<7*w
        and all(1000*len(L)<143*w for L in difference_overlaps(S).values())
        and weighted_ideal([3*x for x in S])<=168<<w)


if __name__=="__main__":
    for w in range(1,7):
        for T in combinations(range(9),w):
            assert collision_loss_sorted(T)==collisions(T),T
    print("sorted collision routine matches the independent map accumulation")
