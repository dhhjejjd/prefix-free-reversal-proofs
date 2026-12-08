"""Guarded binary selector witness. Enumeration at the bottom is regression only."""
from itertools import combinations
from bifix_interval import reverse_masks, state_machine
from shared_core_reversal import counts_naive
from shared_core_short_code import minimal


def build(T):
    T=sorted(set(T))
    if not T or T[0]<0:
        raise ValueError("nonempty nonnegative selector support required")
    L,w=T[-1],len(T)
    idx={t:i for i,t in enumerate(T)}

    DE,FI=("dead",0),("final",0)
    G="guard"
    guard=(1,1,1,1,0)
    def step(q,a):
        kind,i=q
        if kind==G:
            if a!=guard[i]: return DE
            return (G,i+1) if i<4 else ("sel",0)
        if kind=="sel":
            if a==0: return ("sel",i+1) if i<L else DE
            return ("adr",idx[i]) if i in idx else DE
        if kind=="adr":
            if a==0: return ("adr",i+1) if i+1<w else DE
            return ("mid",i)
        if kind=="mid": return ("read",i) if a else DE
        if kind=="read": return DE if a else ("half",i)
        if kind=="half":
            if i: return ("read",i-1)
            return ("tail",0) if a else DE
        if kind=="tail": return ("end",2) if a else ("tail-half",0)
        if kind=="tail-half": return ("tail",0)
        if kind=="end":
            if a==0: return DE
            return ("end",1) if i==2 else FI
        return DE

    return state_machine((G,0),lambda q:q==FI,step)


def formula(T,G):
    w=len(T)
    return max(T)+4*w+12,7*(1<<(w-1))+G+7


def ideal_gap(T):
    w=len(T)
    I=sum((t+2) << (w-i-1) for i,t in enumerate(T))
    return 7*(1<<(w-1))+I+7-(T[-1]+4*w+12)


def align(S,D):
    from sharp_dense_support import collision_loss
    base=[3*t for t in sorted(set(S))]
    w=len(base)
    if w<2 or D<ideal_gap(base):
        raise ValueError("width at least two and target above the baseline required")
    m,z=divmod(D-ideal_gap(base),(1<<w)-2)
    digits,u=divmod(z,2)
    T=[t+m+((digits>>(w-2-i))&1 if i<w-1 else 0) for i,t in enumerate(base)]
    return T,u+collision_loss([t+1 for t in T])


def exact_gap(D):
    from fractions import Fraction
    from sharp_dense_support import make_selector
    from variable_bifix_interval import tagged_add,witness
    if D<=0:
        raise ValueError("positive gap required")
    w=D.bit_length()-8
    if w<2:
        return witness(D)
    S=make_selector(w,Fraction(5,2),Fraction(4001,10000))
    if S is None:
        return witness(D)
    T,E=align(S,D)
    if E>=D:
        return witness(D)
    core=build(T)
    return tagged_add(core,exact_gap(E)) if E else core


if __name__=="__main__":
    checked=0
    for w in range(1,9):
        for T in combinations(range(8),w):
            m=build(T)
            r=minimal(m)
            G,_=counts_naive([x+1 for x in T])
            actual=(len(r.letters[0]),len(reverse_masks(r)))
            if actual!=formula(T,G) or len(r.letters[0])!=len(m.letters[0]):
                raise AssertionError((T,actual,formula(T,G)))
            checked+=1
    print(f"{checked} small supports checked independently")
