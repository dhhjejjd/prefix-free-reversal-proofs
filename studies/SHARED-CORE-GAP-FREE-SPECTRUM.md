# An exponential gap-free interval in fixed binary reversal

**Prescribed difference theorem.** There is an absolute C such that for every integer D≥1, a binary bifix-free regular language has exact complexities (s,s+D) with
[
s\le C\log_2(D+2).
]
Consequently, for suitable absolute constants C₁,c₁>0 and every sufficiently large n, **every integer R in [C₁ log₂ n, 2^(c₁ n)]** is the reversal size of a complete minimal binary n-state DFA for a bifix-free language. This is a global interval in the fixed-binary prefix-free spectrum. Its order cannot be attained by block languages or by the previously analyzed tagged-additive anchor model. The full spectrum, including the bands above the right endpoint, is not claimed.

The constructive idea is to put w−1 adjustable binary digits in *one* shared core. A linear-span selector set with small relative translate intersections makes almost all normalized subset shapes unique. Correcting the residual overcount recursively is cheap because the logarithmic size drops by at least a constant factor.

## 1. Shared core and notation

The actual binary machine and its exact quotient counts are proved in [Shared-core reversal](SHARED-CORE-REVERSAL.md). If T is a nonempty set of selectors, w=|T| and L=max T, its source and reverse counts are
[
s(T)=2L+5w+8,\qquad
r(T)=9\cdot2^{w-1}+2G(T)+2.
]
Here G(T) counts nonempty subsets contained in some nonnegative shift down from T. In particular
[
G(T)=\sum_U (\operatorname{last}_T(U)+1),
]
where U ranges over normalized nonempty subset shapes (min U=0) occurring in T and last_T(U) is the largest placement of its minimum. The machine is binary and bifix-free. Its shared countdown states do not depend on the numerical selector positions.

## 2. A linear-span support with small translate intersections

For sufficiently large w, set H=4096w and k=ceil(w/512). There is a w-element S⊆{0,…,H−1} with
[
|S\cap(S-d)|<2k\quad\text{for every }d>0.
]
Choose S uniformly among w-subsets. For fixed positive d<H, the d-edges on the ambient interval are a disjoint union of paths. If at least 2k d-edges lie entirely in S, there is a matching of k such edges (take alternating edges in each path). The number of candidate k-edge matchings is at most binom(H,k). For any fixed matching, the probability that its 2k distinct endpoints all belong to S is at most (w/H)^(2k), by sampling without replacement. If 2k>w the event is impossible. Thus the failure probability at d is at most
[
\binom Hk(w/H)^{2k}\le (e w^2/(kH))^k\le(e/8)^k<2^{-k}.
]
The union over d has probability <1/2 for large w. In particular such supports can be found by repeated sampling and checking their positive differences, with expected polynomial work in w. The existence proof is the probability estimate and the matching argument, not a numerical search.

Order S as s₁<⋯<s_w. For any ε_1,…,ε_(w−1)∈{0,1}, set ε_w=0 and
[
T=\{3s_i+m+\varepsilon_i:1\le i\le w\},\qquad m\ge0.
]
Its order and maximum are independent of the ε choices. The translate-intersection upper bound persists uniformly: a positive difference has form 3d+ε_j−ε_i in the band [3d−1,3d+1], and these bands are disjoint for distinct d. Thus its multiplicity is at most the multiplicity of d in S. Use the convenient upper bound K=2k. For w≥512, K≤w/128.

## 3. Encode a target gap by perturbations and a common offset

Put
[
I(T)=\sum_{i=1}^w(t_i+1)2^{w-i},\qquad t_1<\cdots<t_w.
]
This counts every actual nonempty subset placement with weight minimum plus one. In G(T) we count only the largest placement of each normalized shape. A shape whose cardinality exceeds K has at most one placement, because two placements separated by d>0 would place more than K points in the intersection at d. Therefore
[
0\le I(T)-G(T)\le (L+1)\sum_{j=1}^{K}\binom wj
\le (L+1)2^{w/8}.
]
For the last inequality, multiply the sum by 2^(−7K), bounding it by `(1+2^(-7))^w` by the binomial theorem. Since K≤w/128 and log₂(1+1/128)<1/64 (use ln 2>1/2), the exponent is at most 9w/128<w/8. No estimate on the collision structure of small shapes is needed.

Define the ideal gap to be `9·2^(w−1)+2I(T)+2−s(T)`. For m fixed, its ε-increments are the independent powers 4,8,…,2^w, because ε_w is fixed and s(T) is unchanged. Their sums are exactly 0,4,…,2^(w+1)−4. Translating the entire selector set up by one increases I by 2^w−1 and source size by 2, so the ideal gap increases by Q_w=2^(w+1)−4.

Let B_w be the ideal gap at m=0, all ε=0. For w≥2,
[
B_w\le A_w=16H_w\,2^w,\qquad H_w=4096w,
]
because the unshifted maximum is below 3H_w. Given D≥A_w with D<A_(w+1), set m=floor((D−B_w)/Q_w) and ℓ=(D−B_w) mod Q_w. Then m≥0 and m≤32H_(w+1), using Q_w≥2^w (for w≥2). Choose the ε vector to give increment 4·floor(ℓ/4). If u=ℓ mod 4, the resulting **actual** gap is D−E, where
[
E=u+2(I(T)-G(T))\ge0.
]
The source has O(w) states (L≤3H_w+32H_(w+1)=O(w)). For all sufficiently large w, the error is at most `3+2(L+1)2^(w/8)≤2^(w/4)`. All bounds on w are absolute.

## 4. Close the error by strong induction—not by a separate larger theorem

The intervals [A_w,A_(w+1)) tile all large positive gaps. For the bounded prefix use the previously proved exact-gap constructions. For larger D use §3. If E=0, the shared-core witness itself suffices. Otherwise recursively build a witness for gap E and combine it with the shared witness by tagged addition. The two gaps add exactly, and the source size is the sum plus one; both languages are bifix-free. The shared component is allowed to be infinite. The proofs of tagged addition and common padding use bifix-freeness and a shortest accepted length, not finiteness (see the earlier variable-length paper).

Here E<D, since D≥A_w≥2^w and E≤2^(w/4). For large w we also have
[
\log_2(E+2)\le w/4+1\le \tfrac12\log_2(D+2).
]
The shared-core contribution plus the tag costs at most C₀w≤C₀ log₂(D+2). Enlarge C so it bounds the fixed prefix and C≥2C₀. Strong induction gives total source size at most Clog₂(D+2). This closes the prescribed difference theorem. There is no external assumption about the availability of a smaller exact-gap witness at the improved cost: it is the induction hypothesis on E.

Computing I and certifying the chosen support are cheap. Recovering the exact error requires G(T), and the direct method takes exponential time in w. The theorem is a state-size and constructive-existence result; it does not claim polynomial-time synthesis in the bit length of D. The files include the explicit quotient-table emitter and an independent subset regression for small parameters.

## 5. Transfer to exact source size and the growth interpretation

For R<n, set D=n−R, reverse the gap witness and commonly pad both counts. The lower endpoint makes R at least Clog₂(D+2), so the smaller (reverse) side can be raised to R. For R>n, set D=R−n and do not flip. If R≤2^(n/(2C)) and n≥2, Clog₂(D+2)≤n, and common padding raises the source to exactly n. For R=n a singleton suffices. Constants may be enlarged or decreased to handle all endpoint roundings.

In the other direction, since reversal twice returns the original language, every pair satisfies n≤2^R by ordinary subset construction; hence no target below log₂ n can be attained. The order of the logarithmic lower threshold is therefore optimal (the constant is not). The longest contiguous run in the full binary prefix-free reversal spectrum now has length 2^Θ(n), since the counting upper bound is at most 2^n. We do not identify the maximal exponent constant or all positions of the runs, and we have not connected this interval to the near-maximum classification.

## 5. Deterministic support selection

The probability estimate in §2 actually bounds the expected total number of selected k-matchings across all positive differences by less than one. Derandomize this particular certificate by fixing the H membership bits one at a time while preserving the final chosen cardinality w. At each step use a feasible choice of the next bit whose conditional expected total is no greater than the current one (the current expectation is the weighted average of the feasible children).

For each d, compute the conditional contribution by a path dynamic program, not by listing matchings. Discard any edge incident to a fixed-absent vertex. On each d-path, keep tables by number of selected disjoint edges and number of their endpoints still unfixed. An edge can be skipped, or selected while skipping the next edge; counts from distinct components are combined by convolution. Because the edges in a matching are vertex-disjoint, their unfixed endpoint counts add. If M vertices remain unfixed and q more must be selected, a matching whose endpoints include v unfixed vertices is completed with probability binom(M−v,q−v)/binom(M,q), taken as zero if v>q. This is the same for all matchings with the same v, regardless of their positions. All table dimensions and integer bit lengths are polynomial in H, and summing over d is polynomial as well. At completion the expected count is an integer smaller than one, hence zero. This gives a deterministic method to choose a support; an actual implementation may use the simpler randomized selector and an independent check.

## Audit boundary

The argument uses the exact actual binary transition table from the shared-core note, the probability calculation for a verified support, and induction on the gap. Finite regression is not used as a proof of the interval. The Lean modules check the normalized-shape shift identities and collision implication, and the abstract decreasing-logarithm cost argument; the quotient-state count, randomized support existence and final complexity theorem are not yet connected end to end in Lean. Relevant antecedents include [the block reversal paper](https://cgi.cse.unsw.edu.au/~eptcs/paper.cgi?NCMA2024.5.pdf) and [the binary prefix-free reversal paper](https://doi.org/10.1016/j.tcs.2015.08.031); these comparisons do not establish global priority.

## Reproduction

The code records the small-support regressions separately from the proof. Run `python3 shared_core_reversal.py` and `python3 shared_core_gap.py` alongside the previous witness scripts. The latter contains the exact collision dictionary, the recursive gap constructor, and a function to pad to a prescribed source state count. No large-parameter subset enumeration is being claimed.

For Lean replay put `SharedSelectorSupports.lean` and `SelectorCollisionRepair.lean` under `ReversalFormal/` in a Lean 4.33.1 project with Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474; compile in that order and run leanchecker on both modules. The proof-log public axioms are only propext, Classical.choice and Quot.sound. The kernels confirm the exact shift identity, intersection injection/uniqueness, separation of perturbed difference buckets and the abstract recursive cost closure.
