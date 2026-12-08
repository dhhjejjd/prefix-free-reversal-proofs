# Phase and congruence restrictions in large deficit windows

Write $k=n-2$ and $M=1+2^k-R$ for a minimal complete binary prefix-free DFA with a nonempty language and $n\ge6$. Use the unique exit cycle $P$ with length $L$, and $r=k-L$ short states. The preceding exponential structure theorem forces one core permutation $p$, one exit to the final state, $2^r\le M$, and all mergers off $P$ when $M<2^{k/12}$.

We prove two different extensions of phase rigidity. The first constrains each merger even in that exponential window. The second proves **simultaneous** local alignment for all mergers in a superpolynomial window; one cannot infer simultaneous alignment from the first theorem alone.

## 1. Congruence stripes in the exponential window

A **blocked anchor** for a fixed short coloring is a long position $h$ such that, whenever the unique exit is aligned with $h$, some required merger equality already fails on the short coordinates. If a set $U$ of long positions is blocked, choose two distinct long positions to keep at one and freely choose the long zero set inside $U$ outside those two positions. All ordinary last gates are impossible: their exit needs a zero, and every present zero is at a blocked anchor. Both seed orbits have weight at most one, so neither can enter this family. Distinct choices give distinct targets, hence
$$M\ge2^{|U|-2}\quad\text{when }|U|\ge2.$$
Only the lower bound is needed; in particular we need not enumerate all options at the nonblocked positions.

Take any distinct merged short rows $x,y$ and consider the constraint that they must have equal bits. Each of the following mechanisms makes at least $2L/3$ anchors blocked by this constraint alone:

1. **Different short cycles of $p$.** Set their entire cycles to opposite colors. All alignments fail.
2. **One short cycle of length $d$, but different $p^L$-orbits.** Index from $x$ and write $y=p^s x$. Let $g=\gcd(L,d)$. The $p^L$-orbits are exactly the residue classes modulo $g$, so $s\not\equiv0\pmod g$. Color constantly on each class. On the quotient $\mathbb Z/g$, the edges $c\to c+s$ form equal-length cycles, length at least two. Alternate on an even cycle and on all but the closing edge of an odd cycle; at least $2/3$ of these edges are cut. At a long anchor $h$, all compatible rotations of the short coordinates have the same class $h\bmod g$ for $x$ and class $h+s\bmod g$ for $y$, using the same orientation for both coordinates. If the quotient edge is cut, that anchor is blocked. Each quotient residue occurs $L/g$ times, so at least $2L/3$ anchors are blocked.
3. **Even order of the step $s$ on a short cycle.** Alternate along its actual $s$-cycles. All alignments fail, whether or not the $p^L$-orbit condition has already been checked.

These are incompatible with the budget. Indeed $r<k/12$, $L>11k/12$, and $2L/3-2>k/12$ for $k\ge4$ (use $19k/36\ge19/9>2$). Thus every merger pair lies on one short cycle, in one $p^L$-orbit, and has an odd-order step. This proof never needs the least common multiple of all short cycle lengths.

Here is a concrete description for **entire merger fibres**. If a short cycle has length $d_i$, put
$$
  g_i=\gcd(L,d_i),\qquad b_i=\operatorname{lcm}(g_i,\,2^{v_2(d_i)}).
$$
The fibre must be contained in one residue class modulo $b_i$ on that short cycle. The condition $g_i\mid s$ encodes the same $p^L$-orbit; the condition $2^{v_2(d_i)}\mid s$ encodes odd order of $s$. Thus there are $b_i$ separate stripes, each of odd size $d_i/b_i$. Each stripe contributes at least one distinct image, and images from different stripes cannot coincide. No long row merges, so if $u$ is the number of core coordinates not read by the ordinary inverse-image map of the exit letter, then
$$
  u\le 1+r-\sum_i b_i.
$$
The extra one accounts for the exit row. None of this is a sufficiency condition for the spectrum.

A merger exists: otherwise every ordinary reverse step is nonincreasing in weight, and from the two seeds only weight at most one is reachable. This gives $M\ge2^k-k-1\ge2^{k-1}$ for $k\ge4$, a contradiction. Its stripe has odd size at least three, so the associated $d_i/\gcd(L,d_i)$ has an odd prime divisor $p$. Then the full $p$-power dividing $d_i$ is at most $r$ and does not divide $L$. This recovers the earlier arithmetic necessary condition in the entire exponential window, not just for saturated hole families.

## 2. Simultaneous compatibility in a superpolynomial window

Let $e$ be the order of $p$ on the whole short region, and $q=\gcd(L,e)$. For a fixed short coloring, local compatibility at a given long anchor depends only on its residue modulo $q$: CRT gives the set of short rotation exponents available at that anchor. This uses that all mergers are wholly short. If any anchor is blocked, a whole residue class of $L/q$ anchors is blocked, giving $M\ge2^{L/q-2}$ by the two forced long ones. Thus global compatibility follows once that inequality would violate the budget. "Compatible" here only means the existence of an ordinary one-gate preimage, not its reachability.

An elementary order estimate makes this budget much larger than a polynomial. Let $r$ be the number of short points and $t\ge1$. All cycle lengths at most $t$ divide $A_t=\operatorname{lcm}(1,\ldots,t)$; there are at most $r/t$ larger cycles, each of length at most $r$. We use the classical bound $A_t\le 2^{3t}$. To prove it, $A_n$ divides $A_{\lceil n/2\rceil}\binom n{\lfloor n/2\rfloor}$: for each prime $p$, a new prime power $p^a$ in $(\lceil n/2\rceil,n]$ adds exactly one to the lcm exponent (its preceding power is at most $\lceil n/2\rceil$). In the formula for the valuation of the binomial coefficient, the $p^a$ term contributes one and every term is nonnegative, since $\lfloor(x+y)/z\rfloor\ge\lfloor x/z\rfloor+\lfloor y/z\rfloor$. That formula follows by counting multiples of each prime power in the factorials. Induction using $\binom nk\le2^n$ gives $A_n\le2^{3n}$: $3\lceil n/2\rceil+n\le3n$ for $n\ge3$, and the cases $n\le2$ are immediate. Therefore
$$
\log_2 e\le3t+(r/t)\log_2(r+2)
\le4\sqrt{r\log_2(r+2)}+3
$$
by choosing $t=\lceil\sqrt{r\log_2(r+2)}\rceil$ for $r\ge1$; if $r=0$, $e=1$.

**Superpolynomial theorem.** Let $\ell=\log_2 k$ and $v=\log_2\ell$. For all sufficiently large $k$, if
$$M\le 2^{\,\ell^2/(1024(v+1))},$$
then every short coloring has a compatible phase at **every** long anchor. In fact this budget lies inside $M<2^{k/12}$. We have $r\le\ell^2/(1024(v+1))$ from $2^r\le M$ and $\log_2(r+2)\le2(v+1)$ for $\ell\ge2$. The order bound yields $\log_2 e\le4\ell\sqrt{2/1024}+3\le\ell/2$ for sufficiently large $\ell$. Since $L\ge k/2$, we have $L/q\ge\sqrt k/2$. The exponential lower bound $2^{L/q-2}$ for any blocked residue class exceeds the allowed $M$: this follows from $\sqrt k/2-2>\ell^2/(1024(v+1))$ for sufficiently large $k$. This is larger than every fixed polynomial budget and still does not decide the full spectrum.

## Formal boundary and originality

**SuperpolyPhaseBudget.lean** uses the standard Mathlib Chebyshev estimate (hence a deliberately looser $2^{10t}$ in the finite bound) and permutation cycle types. It proves a split-lcm order bound and substitutes it into the previously kernel-checked exact simultaneous-phase theorem on the concrete cyclic gate. The asymptotic substitution with the stated explicit constant, the single-pair quotient-cut argument and the full DFA structure at exponent $1/12$ are paper proofs. The new inference is using short quotient cuts for individual merger restrictions, and a subexponential order estimate to extend *simultaneous* alignment beyond all polynomial budgets. Neither the CRT nor the classical order bound is a novelty claim.

The checked finite version can use $t=2^a$ and $2^b\le L<2^{b+1}$. It assumes $b\ge24t$, $r\le t^2$, $r(2a+1)\le2t^2$, and at most $2^{t^2}$ extra missing boards. It then constructs a compatible conjugate, and for a supplied target hole at the chosen anchor constructs its ordinary preimage. The dyadic hypotheses are integer comparisons, not a hidden test of the conclusion. Taking $t$ to be the largest power of two at most $(\log_2 L)/24$ gives the same superpolynomial scale. The coordinate-transport version starts with an unlabeled single-exit table and builds its actual long-circle coordinates. This result does not assume a reachable preimage.

For background on the classical order bound, see [Deléglise, Nicolas and Zimmermann, *Landau's function for one million billions*](https://www.numdam.org/item/JTNB_2008__20_3_625_0/). The binary prefix-free reversal problem comes from [Jirásek et al.](https://doi.org/10.1016/j.tcs.2015.08.031).
