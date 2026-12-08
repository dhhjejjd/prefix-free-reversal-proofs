"""Prescribed-gap construction using a shared core and sparse collision repair."""
from collections import defaultdict
from itertools import combinations
from random import SystemRandom
from shared_core_reversal import build, counts_naive
from variable_bifix_interval import tagged_add, witness as fallback
from bifix_interval import reverse_masks, state_machine

W0=16384


def weighted_ideal(T):
    T=sorted(T)
    return sum((t+1)<<(len(T)-i-1) for i,t in enumerate(T))


def difference_overlaps(T):
    groups=defaultdict(list)
    for a,b in combinations(sorted(T),2):
        groups[b-a].append(a)
    return groups


def collisions(T):
    """Recover the overcount without enumerating all 2^w data subsets."""
    starts=defaultdict(set)
    for d,overlap in difference_overlaps(T).items():
        for j in range(1,len(overlap)+1):
            for X in combinations(overlap,j):
                mn=X[0]
                starts[tuple(x-mn for x in X)].update((mn,mn+d))
    return sum(sum(t+1 for t in vals)-max(vals)-1 for vals in starts.values())


def ideal_gap(T):
    T=sorted(T)
    w=len(T)
    return (9<<(w-1))+2*weighted_ideal(T)+2-(2*T[-1]+5*w+8)


def verified_support(w,rng):
    H=4096*w
    k=(w+511)//512
    while True:
        S=sorted(rng.sample(range(H),w))
        if max(map(len,difference_overlaps(S).values()),default=0)<2*k:
            return S


def selector_for_gap(S,D):
    """Use any verified base S of size at least two, with D above its ideal base."""
    base=[3*x for x in sorted(S)]
    w=len(base)
    m,z=divmod(D-ideal_gap(base),(1<<(w+1))-4)
    if m<0:
        raise ValueError("target below this width's ideal base")
    digits,u=divmod(z,4)
    T=[t+m+((digits>>(w-2-i))&1 if i<w-1 else 0) for i,t in enumerate(base)]
    return T,u+2*collisions(T)


def exact_gap(D,rng=None):
    if D<1:
        raise ValueError("positive gap required")
    rng=rng or SystemRandom()
    w=D.bit_length()-1
    while w>=W0 and (65536*w<<w)>D:
        w-=1
    if w<W0:
        return fallback(D)
    T,E=selector_for_gap(verified_support(w,rng),D)
    if E>=D:
        raise ArithmeticError("the certified contraction failed")
    core=build(T)
    return core if not E else tagged_add(core,exact_gap(E,rng))


def reverse_dfa(d):
    first=sum(1<<q for q in d.final)
    def pre(mask,a):
        return sum(1<<q for q,r in enumerate(d.letters[a]) if mask>>r&1)
    return state_machine(first,lambda mask:bool(mask>>d.start&1),pre)


def append_zeros(d,j):
    if j<0:
        raise ValueError("witness does not fit the requested source size")
    start=("q",d.start)
    dead=("dead",)
    def step(q,a):
        if q==dead: return dead
        if q[0]=="p":
            return ("p",q[1]-1) if a==0 and q[1] else dead
        if q[1] in d.final:
            return ("p",j-1) if a==0 and j else dead
        target=d.letters[a][q[1]]
        if target not in d.final and all(col[target]==target for col in d.letters):
            return dead
        return ("q",target)
    return state_machine(start,lambda q:q==("p",0) or
        (j==0 and q[0]=="q" and q[1] in d.final),step)


def realize(n,R):
    """Emit a concrete witness if the prescribed gap fits this source budget."""
    if min(n,R)<2:
        raise ValueError("nonempty bifix-free counts require at least two states")
    if n==R:
        return state_machine(0,lambda q:q==n-2,
            lambda q,a:q+1 if a==0 and q<n-2 else n-1)
    a=exact_gap(abs(n-R))
    if R<n: a=reverse_dfa(a)
    return append_zeros(a,n-len(a.letters[0]))


if __name__=="__main__":
    for w in range(1,7):
        for T in combinations(range(8),w):
            assert collisions(T)==weighted_ideal(T)-counts_naive(T)[0],T
    for S in [(0,1,2),(0,1,3,7),(0,1,2,3,4),(1,3,6,8,10)]:
        base=ideal_gap([3*x for x in S])
        for D in [base,base+1,base+7,base+41]:
            T,E=selector_for_gap(S,D)
            core=build(T)
            out=tagged_add(core,fallback(E)) if E else core
            assert len(reverse_masks(out))==len(out.letters[0])+D,(S,D)
    for n,R in [(100,120),(120,100),(2,2),(35,35)]:
        M=realize(n,R)
        assert (len(M.letters[0]),len(reverse_masks(M)))==(n,R)
    print("selector collision sums, 16 repaired graphs and four exact pairs matched")
