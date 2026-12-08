"""Binary witness with prescribed positive complexity gap; minimality is proved in the note."""
from dataclasses import dataclass


@dataclass(frozen=True)
class DFA:
    letters: tuple
    start: int
    final: frozenset


def reverse_masks(d):
    """Regression only: ordinary reverse subset construction."""
    first=sum(1<<q for q in d.final)
    seen={first}
    work=[first]
    for mask in work:
        for a in d.letters:
            pre=sum(1<<x for x,y in enumerate(a) if (mask>>y)&1)
            if pre not in seen:
                seen.add(pre)
                work.append(pre)
    return seen


@dataclass(frozen=True)
class Plan:
    gap: int
    width: int
    pads: tuple[int, ...]
    forward: int


def plan(D):
    if D < 1:
        raise ValueError("gap must be positive")
    if D < 32:
        return Plan(D, 0, (D-1,), 2*D+5)
    w = D.bit_length()-3
    r = D - (3*2**w-2-(w+1)**2)
    pads = [0]*(w+1)
    for t in range(w,1,-1):
        pads[t], r = divmod(r,2**t-t-1)
    if r:
        raise ArithmeticError("gain at width two must be one")
    return Plan(D,w,tuple(pads),(w+1)**2 + w*pads[w] + sum((t+1)*pads[t] for t in range(2,w)))


def state_machine(start, accept, step):
    """Emit reachable states directly from mode transitions; no accepted words listed."""
    seen={start:0}
    queue=[start]
    finals=set()
    cols=[[],[]]
    for q in queue:
        if accept(q):
            finals.add(seen[q])
        for a in (0,1):
            target=step(q,a)
            if target not in seen:
                seen[target]=len(queue)
                queue.append(target)
            cols[a].append(seen[target])
    return DFA(tuple(map(tuple,cols)),0,frozenset(finals))


def build(P):
    dead, final = ("dead",), ("final",)
    if not P.width:
        k=P.pads[0]
        def step(q,a):
            if q in (dead,final): return dead
            if q==("start",): return ("first",a,k)
            if q[0]=="first":
                _,b,j=q
                if j: return ("first",b,j-1) if a==0 else dead
                if a: return ("tail",0)
                return ("tail",b)
            return final if q==("tail",a) else dead
        return state_machine(("start",),lambda q:q==final,step)
    w=P.width
    events=[]
    for j in range(w):
        events.extend([-1]*P.pads[w-j] if w-j>=2 else ())
        events.append(j)

    def step(q,a):
        if q in (dead,final): return dead
        tag,j,i=q
        if tag=="A":
            if a and i>=0: return dead
            if a: i=j
            if j+1==w: return dead if i<0 else ("Y",0,i)
            return ("A",j+1,i)

        e=events[j]
        if e<0 and a: return dead
        if e>=0 and e==i:
            if not a: return dead
            i=-2
        return final if j+1==len(events) else ("Y",j+1,i)

    return state_machine(("A",0,-1),lambda q:q==final,step)


if __name__ == "__main__":
    for D in range(1,1001):
        P=plan(D)
        d=build(P)
        assert len(d.letters[0])==P.forward, (D,P,len(d.letters[0]))
        assert len(reverse_masks(d))==P.forward+D, (D,P)
    print("1000 independently enumerated reverse graphs matched the exact witness formula")
