# First-orbit candidate bounds and binary witnesses

For a minimal complete binary prefix-free DFA with $n$ states, write
$M=1+2^{n-2}-R$, where $R$ is the minimal reversal state count.
On the first-orbit branch of the single-exit theory, if $r$ is the number
of off-cycle core states and $L=n-r-2$, then $M=2^r+L=n+2^r-r-2$.
The condition $M\le\lfloor 3n/2\rfloor$ is equivalent to
$2^r\le\lfloor n/2\rfloor+r+2$.

Let $t=\lfloor\log_2\lfloor n/2\rfloor\rfloor\ge3$. The numerical candidates
on this branch are all $3\le r\le t$ and, if
$2^{t+1}\le\lfloor n/2\rfloor+t+3$, also $r=t+1$. This is not an attainment
classification. For the upper exclusion, $r\ge t+2$ implies
$2^r\ge2^{t+2}+r-t-2>\lfloor n/2\rfloor+r+2$, since $2^{t+1}>t+3$.

The uniformly certified odd-circle construction gives actual witnesses
with short circle size 9, an appended chain of $s$ points, and $L=9u+3$.
Then $\gcd(L,9)=3$. If $9+s<L$ and $2(9+s-2)<L$, the machine is binary and
prefix-free with original minimal size $L+9+s+2$ and deficit $2^{9+s}+L$.
In particular, $L=993,s=0$ gives $(n,M)=(1004,1505)$ inside the window
since $1505\le1506$. Each fixed $s$ gives infinitely many witnesses inside
the window by increasing $u$. These are deductions from a general
construction, not from an enumeration.

## Lean

The bundle includes the local imports and pins Mathlib via
`lake-manifest.json`. From the bundle directory:

    lake exe cache get
    lake build +ReversalFormal.BeyondSixFirstOrbits
    lake env leanchecker ReversalFormal.FirstOrbitCandidateWindow
    lake env leanchecker ReversalFormal.BeyondSixFirstOrbits

The new files are `FirstOrbitCandidateWindow.lean` (the numerical iff)
and `BeyondSixFirstOrbits.lean` (witnesses with original and reversal
minimal state counts, and a sufficient condition for lying in the window).
The latter uses `UniformOddTable.uniform_odd_proper_gcd`. It neither
reproves the single-exit structural theorem nor classifies all deficits.
