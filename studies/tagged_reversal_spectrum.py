"""Exact spectrum of tagged expressions only; not an unrestricted DFA search."""
from bifix_binary_address import binary_plan
from variable_bifix_interval import exact_pair


def leaves(n):
    types={(3,0)} if n>=2 else set()

    def add(s,r):
        if s<=n:
            types.add((s+1,r-s))
        if r<=n:
            types.add((r+1,s-r))

    for D in range(1,1<<16):
        s=binary_plan(D).forward
        add(s,s+D)
    for w in range(1,(n-6)//5+1):
        for m in range((n-5*w-6)//2+1):
            add(*exact_pair(w,m))
    return types


def spectrum(n):
    if n<2:
        return set()
    U=sorted(leaves(n))
    dp=[set() for _ in range(n+2)]
    dp[0].add(0)
    for c in range(n+2):
        for p,d in U:
            if c+p>n+1:
                break
            dp[c+p].update(e+d for e in dp[c])
    return {n+e for row in dp[1:] for e in row}


def sparse_approximation(n,D,k):
    """Return an attained approximate gap, anchors, and any exact residual.

    Only use for the large-n parameter regime of the paper; the
    code validates the actual source budget even outside that regime.
    """
    if k<1 or D<0 or n<2:
        raise ValueError("invalid parameters")
    M=n//(2048*k)
    if M<1:
        raise ValueError("n is too small for the requested precision")
    b=M.bit_length()-1
    remainder=D
    anchors=[]
    cost=0
    for _ in range(k):
        if remainder<2**(b+6):
            break
        w=remainder.bit_length()-1-b-3
        s,r=exact_pair(w,0)
        m,remainder=divmod(remainder-(r-s),2**w-2)
        anchors.append((w,m))
        cost+=exact_pair(w,m)[0]+1
    exact=0
    if 0<remainder<2**(b+6):
        # This exact residual can instead be implemented by the prior
        # variable-length recursion to stay within the fixed base repertoire.
        from variable_bifix_interval import witness
        cost+=len(witness(remainder).letters[0])+1
        exact,remainder=remainder,0
    if cost>n+1:
        raise ValueError("parameters do not fit the available state budget")
    return D-remainder,anchors,exact


if __name__=="__main__":
    from functools import cache
    spectrum=cache(spectrum)
    old=set()
    for n in range(2,43):
        s=spectrum(n)
        assert n in s and {x+1 for x in old}<=s
        for r in s:
            if r<=42:
                assert n in spectrum(r)
        old=s
    for k in [1,2,4]:
        n=70000*k
        D=2**700-23456789
        g,_,_=sparse_approximation(n,D,k)
        assert 0<=(D-g)*(4*(n//(2048*k)))**k<D
    print("tagged spectra and sparse approximation: small-model regressions passed")
