"""Seven-symbol rotation-gap reduction and three-bit binary compilation."""
from collections import deque
from dataclasses import dataclass

@dataclass(frozen=True)
class DFA:
    letters: tuple
    start: int
    final: frozenset

U,V,A,B,X,E,H = range(7)

def trim(d):
    seen={d.start}
    todo=deque([d.start])
    while todo:
        i=todo.popleft()
        for a in d.letters:
            j=a[i]
            if j not in seen:
                seen.add(j);todo.append(j)
    keep=sorted(seen)
    ix={i:j for j,i in enumerate(keep)}
    return DFA(tuple(tuple(ix[a[i]] for i in keep) for a in d.letters),
               ix[d.start],frozenset(ix[i] for i in d.final if i in ix))

def macro(ds,t):
    ds=tuple(map(trim,ds))
    assert ds and t>0
    L=len(ds)*t
    n=L+sum(len(d.letters[0]) for d in ds)+3
    init,f,dead=range(n-3,n)
    a=[[dead]*n for _ in range(7)]
    a[H][init]=0
    for j in range(L):
        a[A][j]=(j+1)%L
        a[B][j]=dead if j==0 else j
    off=L
    for i,d in enumerate(ds):
        for j in range(i*t,(i+1)*t): a[X][j]=off+d.start
        for j in range(len(d.letters[0])):
            for l in (U,V): a[l][off+j]=off+d.letters[l][j]
            if j in d.final: a[E][off+j]=f
        off+=len(d.letters[0])
    return DFA(tuple(map(tuple,a)),init,frozenset({f}))

def binary(m):
    n=len(m.letters[0])
    f=next(iter(m.final))
    dead=n-1
    # phase nodes rooted at each macro state, excluding final and dead.
    a=[[7*n]* (7*n+1) for _ in range(2)]
    def row(q,p): return 7*q+p
    for q in range(n):
        for p in range(7):
            for bit in (0,1):
                if q in (f,dead): continue
                z=2*p+1+bit
                if z<7: a[bit][row(q,p)]=row(q,z)
                elif z-7<len(m.letters): a[bit][row(q,p)]=row(m.letters[z-7][q],0)
    return DFA(tuple(map(tuple,a)),row(m.start,0),frozenset({row(f,0)}))

def intersection_nonempty(ds):
    start=tuple(d.start for d in ds)
    s={start}
    todo=deque([start])
    while todo:
        u=todo.popleft()
        if all(q in d.final for q,d in zip(u,ds)): return True
        for a in (0,1):
            v=tuple(d.letters[a][q] for q,d in zip(u,ds))
            if v not in s: s.add(v);todo.append(v)
    return False

def reverse_masks(m):
    f=sum(1<<q for q in m.final)
    seen={f}
    todo=deque([f])
    while todo:
        u=todo.popleft()
        for a in m.letters:
            v=sum(1<<q for q,j in enumerate(a) if u>>j&1)
            if v not in seen: seen.add(v);todo.append(v)
    return seen

if __name__=='__main__':
    even=DFA(((1,0),(0,1)),0,frozenset({0}))
    odd=DFA(((1,0),(0,1)),0,frozenset({1}))
    for ds in [(even,odd),(odd,odd),(even,odd,even),(even,even,even)]:
        for t in (1,2,3):
            d=macro(ds,t)
            b=binary(d)
            ms=reverse_masks(d)
            bs=reverse_masks(b)
            L=len(ds)*t
            yes=intersection_nonempty(ds)
            assert ((1<<L)-1 in ms)==yes
            target=sum(1<<(7*j) for j in range(L))
            assert (target in bs)==yes
            assert len(ms)<=len(bs)<=7*len(ms)
            if yes: assert set(range(1<<L)).issubset(ms)
            else: assert len(ms)<=len(ds)*L*2**(L-t)+2**(len(d.letters[0])-L)
            print(f'{yes=} k={len(ds)} {t=} masks={len(ms)} binary={len(bs)}')
