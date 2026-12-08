"""Shared-core witness using B=0, D=11, A=101, H=1001."""
from itertools import combinations
from bifix_interval import DFA, reverse_masks, state_machine
from shared_core_reversal import counts_naive

CODE = ("101", "0", "11", "1001")
DIRECT = {c: a for a,c in enumerate(CODE)}
PROPER = {c[:j] for c in CODE for j in range(1,len(c))}


def raw_machine(T):
    T = sorted(set(T))
    if not T or T[0] < 0:
        raise ValueError("nonempty nonnegative support required")
    L,w=T[-1],len(T)
    index={t:i for i,t in enumerate(T)}
    dead,final,start,tail=("dead",),("final",),("start",),("tail",)

    def step4(q,a):
        if q in (dead,final): return dead
        if q==start: return ("B",0) if a==3 else dead
        if q==tail: return tail if a<2 else final if a==3 else dead
        phase,i=q
        if phase=="B":
            if a==1 and i<L: return ("B",i+1)
            if a==2 and i in index: return ("A",index[i])
        elif phase=="A":
            if a==0 and i+1<w: return ("A",i+1)
            if a==3: return ("X",i)
        elif a<2:
            if i: return ("X",i-1)
            if a==1: return tail
        return dead

    def step(state,bit):
        q,p=state
        if q==dead: return dead,""
        fragment=p+str(bit)
        if fragment in DIRECT: return step4(q,DIRECT[fragment]),""
        return (q,fragment) if fragment in PROPER else (dead,"")
    return state_machine((start,""),lambda qp:qp==(final,""),step)


def minimal(d):
    # Partition refinement is a check on the claimed closed formulas.
    cls=tuple(int(i in d.final) for i in range(len(d.letters[0])))
    while True:
        k={}
        new=tuple(k.setdefault((cls[i],*(cls[a[i]] for a in d.letters)),len(k))
                  for i in range(len(cls)))
        if len(set(new))==len(set(cls)):
            cls=new
            break
        cls=new
    reps={}
    for i,j in enumerate(cls): reps.setdefault(j,i)
    return DFA(tuple(tuple(cls[a[reps[j]]] for j in range(len(reps))) for a in d.letters),
               cls[d.start],frozenset(cls[j] for j in d.final))


def formula(T,G):
    w=len(T)
    return max(T)+7*w+10,12*(1<<(w-1))+G+4



def ideal_gap(T):
    w=len(T)
    ideal=sum((t+1) << (w-i-1) for i,t in enumerate(T))
    return 12*(1<<(w-1))+ideal+4-(T[-1]+7*w+10)


def aligned_selector(S, D):
    """Align D up to at most one unit, then compute the exact collision loss."""
    from sharp_dense_support import collision_loss

    base=[3*t for t in sorted(set(S))]
    w=len(base)
    if w < 2 or D < ideal_gap(base):
        raise ValueError("the base requires width at least two and ideal gap at most D")
    m,z=divmod(D-ideal_gap(base),(1<<w)-2)
    digits,rem=divmod(z,2)
    T=[t+m+((digits>>(w-2-i))&1 if i<w-1 else 0) for i,t in enumerate(base)]
    return T, rem+collision_loss(T)


def exact_gap(D):
    """Deterministic smaller-side witness; the finite fallback pays only a constant asymptotically."""
    from fractions import Fraction
    from sharp_dense_support import make_selector
    from variable_bifix_interval import tagged_add, witness

    if D <= 0:
        raise ValueError("positive gap required")
    w=D.bit_length()-8  # 128*2^w <= D < 128*2^(w+1)
    if w < 2:
        return witness(D)
    S=make_selector(w,Fraction(17,6),Fraction(353,1000))
    if S is None:
        return witness(D)
    T,E=aligned_selector(S,D)
    if E>=D:
        return witness(D)
    d=minimal(raw_machine(T))
    return tagged_add(d,exact_gap(E)) if E else d

if __name__=="__main__":
    repetitions=0
    for w in range(1,7):
        for T in combinations(range(8),w):
            d=minimal(raw_machine(T))
            G,_=counts_naive(T)
            observed=(len(d.letters[0]),len(reverse_masks(d)))
            if observed!=formula(T,G): raise AssertionError((T,observed,formula(T,G)))
            repetitions+=1
    print(f"{repetitions} independent state-count regression fixtures passed")
