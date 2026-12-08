"""Reference checks for the full asymmetric stripe formula."""
from rotation_gap import DFA, reverse_masks

def shrink(m, delta, old, t):
    return {y for y in old if (y-t) % m in delta}

def minimal_q(m, delta):
    old = set(delta)|{0}
    for t in range(1,m+1):
        old=shrink(m,delta,old,t)
        if not old:
            return t
    raise AssertionError("D_m must be empty")

def marked(m, delta, p=0, q=None):
    delta=set(delta)
    assert m>=2 and all(0<x<m for x in delta)
    if q is None:
        q=minimal_q(m,delta)
    assert q>=minimal_q(m,delta) and p>=0
    f,g,dead=m,m+1,m+2
    a=[(x+1)%m for x in range(m)]+[f,f,dead]
    b=[f if x==0 else x if x in delta else dead for x in range(m)]+[g,dead,dead]
    W=(0,)*(p+1)+(1,0)*q+(1,1)
    start=len(a)
    for j,h in enumerate(W):
        dst=0 if j+1==len(W) else start+j+1
        a.append(dst if h==0 else dead)
        b.append(dst if h==1 else dead)
    return DFA((tuple(a),tuple(b)),start,frozenset({f}))

def acyclic(m, delta, X):
    todo=set(X)
    while todo:
        z=next((i for i in todo if all((j-i)%m in delta for j in todo if i!=j)),None)
        if z is None:
            return False
        todo.remove(z)
    return True

def count(m, delta, support):
    V=sorted(support)
    return sum(acyclic(m,delta,{v for i,v in enumerate(V) if (x>>i)&1})
               for x in range(1<<len(V)))

def exact_formula(m,delta,p=0,q=None):
    delta=set(delta)
    if q is None:
        q=minimal_q(m,delta)
    assert q>=minimal_q(m,delta) and p>=0
    value=2*count(m,delta,range(m))+7*count(m,delta,delta)+1+p
    old=delta|{0}
    value+=count(m,delta,old)
    for t in range(1,q+1):
        D=shrink(m,delta,old,t)
        value+=count(m,delta,D)+count(m,delta,D|({t%m}&old))
        old=D
    return value

if __name__=='__main__':
    cases=0
    for m in range(2,8):
        for mask in range(1<<(m-1)):
            delta={i for i in range(1,m) if (mask>>(i-1))&1}
            q=minimal_q(m,delta)
            for p,extra_q in [(0,0),(2,0),(1,1)]:
                R=len(reverse_masks(marked(m,delta,p,q+extra_q)))
                assert R==exact_formula(m,delta,p,q+extra_q),(m,delta,p,q,R)
                cases+=1
    print(f'{cases} complete kernel-independent small-table comparisons')
