"""Emit the encoded variable-length family and exact positive-gap witnesses."""
from bifix_interval import state_machine, reverse_masks
from bifix_binary_address import binary_plan, binary_build


def exact_pair(w,m):
    return 5*w+6+2*m,(4+m)*2**w+3


def anchor(w,m,finite=False):
    if w<1 or m<0:
        raise ValueError("require positive width and nonnegative offset")
    dead=("dead",)
    final=("final",)
    tail=("tail",0)
    start=("start",)

    def ternary(q,a):
        if q in (dead,final):
            return dead
        if q==start:
            return ("A",0) if a==2 else dead
        if q[0]=="tail":
            if a==2: return final
            if not finite: return tail
            return ("tail",q[1]+1) if q[1]+1<w else dead
        mode,i=q
        if mode=="A":
            if a==0 and i+1<m+w:
                return ("A",i+1)
            if a==2 and i>=m:
                return ("X",i-m)
            return dead
        if a==2:
            return dead
        if i:
            return ("X",i-1)
        return tail if a==1 else dead

    def step(q,a):
        if q[0]=="M":
            return q[a+1]
        if a==0:
            p,q_=ternary(q,0),ternary(q,1)
        else:
            p,q_=dead,ternary(q,2)
        return dead if p==q_==dead else ("M",p,q_)

    return state_machine(start,lambda q:q==final,step)


def tagged_add(A,B):
    ds=(A,B)
    deads=[]
    for d in ds:
        deads.append({q for q in range(len(d.letters[0]))
                      if q not in d.final and all(c[q]==q for c in d.letters)})
    start=("start",)
    dead=("dead",)
    final=("final",)

    def step(q,a):
        if q in (dead,final): return dead
        if q==start: return ("B",a,ds[a].start)
        _,i,x=q
        d=ds[i]
        if x in d.final:
            return final if a==i else dead
        y=d.letters[a][x]
        return dead if y in deads[i] else ("B",i,y)
    return state_machine(start,lambda q:q==final,step)


def witness(D):
    if D<1:
        raise ValueError("gap must be positive")
    L=D.bit_length()-1
    if L<16:
        return binary_build(binary_plan(D))
    k=L.bit_length()-1
    w=L-k-3
    base=2**(w+2)-5*w-3
    m,r=divmod(D-base,2**w-2)
    a=anchor(w,m)
    return a if r==0 else tagged_add(a,witness(r))


if __name__=="__main__":
    for w in range(1,9):
        for m in range(5):
            a=anchor(w,m)
            assert (len(a.letters[0]),len(reverse_masks(a)))==exact_pair(w,m),(w,m)
    for D in [1,12,33,67,65536,111111,150000]:
        a=witness(D)
        assert len(reverse_masks(a))==len(a.letters[0])+D,D
    for w in range(1,8):
        a=anchor(w,0,finite=True)
        assert len(a.letters[0])==7*w+3,w
        assert len(reverse_masks(a))>=2**w,w
    print("40 exact anchors, seven compositions, seven capped anchors passed")
