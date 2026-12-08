"""Exact binary-address witness. The reverse enumeration is only a regression."""
from bifix_interval import Plan, build, reverse_masks, state_machine


def base_counts(w):
    k=(w-1).bit_length()
    return w*(w+1)//2+w+2**k, 2**(w+1)+sum(2**(2**a)-1 for a in range(1,k))


def binary_plan(D):
    if D<1:
        raise ValueError("gap must be positive")
    if D<32:
        return Plan(D,0,(D-1,),2*D+5)
    w=D.bit_length()-3
    s,r=base_counts(w)
    remainder=D-r+s
    counts=[0]*(w+1)
    for t in range(w,1,-1):
        counts[t],remainder=divmod(remainder,2**t-t-1)
    if remainder:
        raise ArithmeticError("the last denomination must be one")
    return Plan(D,w,tuple(counts),s+w*counts[w]+sum((t+1)*counts[t] for t in range(2,w)))


def binary_build(P):
    if not P.width:
        return build(P)
    w=P.width
    k=(w-1).bit_length()
    dead,final=("dead",),("final",)
    events=[]
    for j in range(w):
        events.extend([-1]*P.pads[w-j] if w-j>=2 else ())
        events.append(j)

    def step(q,a):
        if q in (dead,final):
            return dead
        tag,j,i=q
        if tag=="A":
            i+=a<<j
            if i>=w:
                return dead
            if j+1==k:
                return ("D",0,i)
            return ("A",j+1,i)
        e=events[j]
        if e<0 and a:
            return dead
        if e>=0 and e==i:
            if not a:
                return dead
            i=-1
        return final if j+1==len(events) else ("D",j+1,i)
    return state_machine(("A",0,0),lambda q:q==final,step)


if __name__=="__main__":
    for D in range(1,1501):
        P=binary_plan(D)
        M=binary_build(P)
        assert len(M.letters[0])==P.forward,(D,P)
        assert len(reverse_masks(M))==P.forward+D,(D,P)
    for w in range(3,13):
        s,r=base_counts(w)
        M=binary_build(Plan(r-s,w,(0,)*(w+1),s))
        assert (len(M.letters[0]),len(reverse_masks(M)))==(s,r),w
    print("1,500 padded gaps and ten unpadded widths matched direct reverse subsets")
