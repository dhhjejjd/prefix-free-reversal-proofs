"""Binary compiler for one shared core. Small subset enumeration is regression only."""
from itertools import combinations
from bifix_interval import state_machine, reverse_masks


def build(T):
    T=tuple(sorted(set(T)))
    if not T or T[0]<0:
        raise ValueError("nonempty nonnegative support required")
    w=len(T)
    L=T[-1]
    index={t:i for i,t in enumerate(T)}
    dead,final,start,tail=("dead",),("final",),("start",),("tail",)

    def step4(q,a):
        if q in (dead,final): return dead
        if q==start: return ("B",0) if a==3 else dead
        if q==tail: return tail if a<2 else final if a==3 else dead
        state,i=q
        if state=="B":
            if a==1 and i<L: return ("B",i+1)
            if a==2 and i in index: return ("A",index[i])
        elif state=="A":
            if a==0 and i+1<w: return ("A",i+1)
            if a==3: return ("X",i)
        elif a<2:
            if i: return ("X",i-1)
            if a==1: return tail
        return dead

    def step(q,a):
        if q[0]=="I": return q[a+1]
        v,w=step4(q,2*a),step4(q,2*a+1)
        return dead if v==w==dead else ("I",v,w)

    return state_machine(start,lambda q:q==final,step)


def counts_naive(T):
    """Return number of shifted supports and normalized shapes."""
    T=sorted(set(T))
    supports=set()
    shapes=set()
    for k in range(1,len(T)+1):
        for S in combinations(T,k):
            shapes.add(tuple(x-S[0] for x in S))
            for j in range(S[0]+1):
                supports.add(tuple(x-j for x in S))
    return len(supports),len(shapes)


def two_blocks(p,q,h,m=0):
    if min(p,q)<1 or h<max(p,q) or m<0:
        raise ValueError("invalid separated blocks")
    L=m+p+h+q-1
    w=p+q
    P=3*2**(w-2)-2**(min(p,q)-1)
    G=(p+h)*2**(q-1)+2**q-1
    G+=sum(2**(u-1)*(p-u) for u in range(q,p))
    G+=(2**p-1)*(2**q-1)+(2**p-p-1)*2**(q-1)+m*P
    return (G,P),(2*L+5*w+8,9*2**(w-1)+2*G+2)


if __name__=="__main__":
    visited=0
    for w in range(1,7):
        for T in combinations(range(8),w):
            a=build(T)
            G,P=counts_naive(T)
            assert (len(a.letters[0]),len(reverse_masks(a)))==(2*T[-1]+5*w+8,9*2**(w-1)+2*G+2), T
            visited+=1
    for p in range(1,5):
        for q in range(1,5):
            for h in range(max(p,q),max(p,q)+4):
                for m in range(3):
                    T=set(range(m,m+p))|set(range(m+p+h,m+p+h+q))
                    expected,_=two_blocks(p,q,h,m)
                    assert counts_naive(T)==expected,(p,q,h,m)
    print(visited,"actual small tables and 192 two-block count regressions passed")
