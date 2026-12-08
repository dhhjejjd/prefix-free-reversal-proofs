# A variable-length binary construction beyond the block-language ceiling

For absolute constants A,a>0 and all sufficiently large n, the binary prefix-free reversal spectrum at source size n contains **every integer** in
[
left[A\frac{(\log_2 n)^2}{\log_2\log_2 n},\quad 2^{a\sqrt{n\log_2 n}}\right].
]
The witnesses are bifix-free regular languages; they may be infinite and need not have words of one length. The previous block-language maximum is only Θ(2^sqrt(2n)), so the added factor sqrt(log n) in the exponent cannot come from any uniform-length construction. The new interval does not establish a contiguous range up to 2^(cn), nor solve the full spectrum.

## 1. An exact two-parameter binary family

Temporarily use symbols a,b,#. For w≥1 and m≥0, set
[
L_{w,m}=\{\ \#a^{m+i}\# x b y\#\ :\ 0\le i<w,\ x\in\{a,b\}^i,\ y\in\{a,b\}^{*}\ \}.
]
All accepted words contain exactly three # symbols, at start, at the address boundary and at end. A proper prefix comparison between two accepted words would force both third # symbols to occupy the same position, so it is impossible; the suffix claim follows by the same argument from the right. Encode a,b,# as 00,01,11, respectively. A prefix or suffix comparison of whole code words aligns all two-bit boundaries, hence the binary image is still bifix-free.

The exact pair for the binary image is
[
(s,r)=(5w+6+2m,\ (4+m)2^w+3).
]

### Original states

At the ternary letter boundaries there are an initial state; m+w address states remembering the number of a's; w countdown states for the remaining arbitrary bits of x; one tail state looping on a,b after the mandatory b; and final and dead. All are accessible. Different stages have different required numbers of # symbols in a completion, other than countdown and tail which are distinguished by minimum accepted continuation length. Address states at different depths have different maximum numbers of leading a's before the next #. Thus there are m+2w+4 boundary states.

A binary intermediate quotient is determined by its ordered pair of boundary successors after the two possible second bits. Ignore the all-dead pair. Nonempty boundary and intermediate quotients cannot merge because their accepted continuation lengths have opposite parity. For a first bit 0 the nondead successor pairs are: m+w−1 address increments with b dead; w−1 diagonal countdown pairs; (dead,tail) for the mandatory b; and (tail,tail). This is m+2w. A first bit 1 yields (dead,next) with w+2 distinct next states (first address, the w countdowns, or final); these do not overlap the first-bit-0 list. The total is 2m+5w+6.

### Reversal states

In reverse the # between data and address permits completion by a^{m+i}# exactly if the i-th most recent data letter was b, indexing the most recent by i=0 and treating missing letters as a. Thus the data phase is the sliding mask of the last w bits, and all 2^w masks occur. They are distinguished by an immediate address test. Every mask language is nonempty, even the zero mask, because more data can be read. After the middle #, the remaining language is determined by a nonempty finite set of allowed a-run lengths; after reading more a's these sets are shifted down, discarding negative lengths.

Write G for the number of distinct such nonempty unary sets. They are precisely the nonempty subsets of shifted intervals [m−j,m+w−1−j] intersected with the nonnegative integers, j≥0. Subsets with minimum at least m occur already at j=0 and contribute 2^w−1. For each minimum u<m, the largest possible interval with that minimum is [u,u+w−1], attained by j=m−u; each subset containing u is possible, giving 2^(w−1) choices. Therefore G=2^w−1+m·2^(w−1). The number of nonempty unary sets obtained by at least one a step is G−2^(w−1): for m>0 use the same formula at m−1, and for m=0 all nonempty subsets of [0,w−2] occur. The ternary boundary count is 2^w+G+3, from initial, final and dead in addition to the two phases; phases are distinguished by the number of remaining # symbols.

The reversed binary code is a=00, b=10, #=11. After a first 0, the pair is (a-successor,dead). The data phase contributes 2^(w−1) distinct a-successors, and the unary phase contributes G−2^(w−1); no other nondead pairs arise. After a first 1, the pair is (b-successor,#-successor). Data states contribute 2^w distinct pairs, because the # successor is distinct per nonzero mask, and dead for the zero mask alone. The initial state and the unary phase supply the two other pairs (dead,zero mask) and (dead,final). These do not overlap first-bit-0 pairs: the only potential data overlap would require a dead # successor, but every b-successor mask is odd and every a-successor mask is even. Hence there are G+2^w+2 binary intermediate states. Substitution gives the claimed reverse count.

## 2. Add exact differences and common padding

If A,B are nonempty binary bifix-free languages, 0A0 ∪ 1B1 is bifix-free. The nonempty quotients inside branch i are distinct old nonempty quotients followed by i, and the two branches cannot share one because their continuations end in different bits. A branch completes in the common final quotient; the global initial quotient accepts words ending in both tags and is new; the dead quotient is common. More explicitly, the branch collections contribute (sc(A)−1)+(sc(B)−1), and start, final and dead add three. Thus the source size is sc(A)+sc(B)+1. Reversal replaces A,B by their reverses, so differences add exactly. Finiteness of the languages was not used.

Commonly appending j zeros preserves bifix-freeness and increases both counts by exactly j. This is the earlier quotient argument: in the forward machine cancellation gives precisely the old nonempty quotients with the suffix appended, plus the j shorter singleton tails; in the reverse machine each remaining prefix shift is new, because equality with an old quotient would mean the original suffix-free language is its own quotient by a nonempty word. Distinct shifts have different minimum accepted lengths. This proof only needs nonemptiness and bifix-freeness, not finiteness. The dead quotient exists because consuming an accepted word and then an extra letter cannot lead to another accepted word.

## 3. A larger radix per recursion level

The gap of the two-parameter family is
[
D_w + m g_w,\qquad D_w=2^{w+2}-5w-3,\quad g_w=2^w-2 .
]
Each additional unit of m costs just two source states. This is different from adding a whole new branch for each leading digit.

For a positive target gap D, write L=floor(log₂ D). If L<16, use the previous block gap construction (bounded cost for this fixed range). Otherwise let k=floor(log₂ L), w=L−k−3. Then w≥3, 0<D_w<D, and g_w≥2^(w−1). Choose m=floor((D−D_w)/g_w) and let d be its remainder. The leading witness costs at most
[
5w+6+2m\le 70L,
]
since m<2^(L+1)/2^(w−1)=2^(k+5)≤32L. The remainder satisfies 0≤d<2^w, so for d>0 its logarithmic size L' is at most w−1 = L−k−4: it drops by Ω(log L) in one step. Recursively realize the remainder and add by the two-tag construction; if zero, stop. All words are binary after the initial two-bit compilation.

For an initial logarithm L0 sufficiently large, above sqrt(L0) each recursion step drops the logarithm by at least (log₂ L0)/2, so there are at most 1+2L0/log₂ L0 such steps, costing at most 70L0+1 each. Below sqrt(L0), the trivial bound of sqrt(L0) steps of cost O(sqrt(L0)) suffices, and the bounded base cost is independent of D. Thus the prescribed gap has an exact complexity pair (s,s+D) with
[
s=O((\log D)^2/\log\log D).
]

## 4. Translate the gap bound into a global interval

For R<n, take D=n−R, reverse the gap witness, and pad both counts until reaching the desired pair. The lower endpoint A(log₂ n)²/log₂log₂ n makes the available R at least the smaller witness size uniformly over D≤n; the bounded exceptional D are covered by enlarging A. For R>n take D=R−n without flipping. The function t²/log₂ t is increasing for t≥2. If R≤2^(a sqrt(n log₂ n)), then at the upper endpoint t=a sqrt(n log₂ n) we have log₂ t≥(log₂ n)/3 for all sufficiently large n, so the source size is at most 3C a²n, where C is the constant in the gap bound. Choose a small enough that this is at most n, and pad to size n. A singleton handles R=n.

## 5. Finite variable-length witnesses also attain exponential peaks

Cap the tail y at length w−1 and set m=0. This does not change bifix-freeness. In the forward count, the loop tail is replaced by w distinct tail states (distinguished by their maximum possible further data length); their common # transition still has just one target. The encoded boundary count becomes 3w+3. First-bit-0 successors now contribute w−1 tail increments instead of one looping pair, with all other terms unchanged, and the w+2 first-bit-1 pairs are unchanged. Thus the exact encoded source size is 7w+3. In the reversal, read the opening # followed by exactly w bits of data. For each i, immediately appending #a^i# tests bit i from the end, because the inferred tail length is w−1−i and so does not violate the cap. Consequently all 2^w masks lead to distinguishable residual languages (even if the zero mask is dead). Common padding gives, for every n≥10, a finite binary bifix-free language of source size n with reverse size at least 2^floor((n−3)/7). This is a peak lower bound, not a finite-witness claim for the enlarged contiguous spectrum.

## Scope and verification

The interval is a constructive realization theorem for the full fixed-binary prefix-free spectrum, not an assertion that sizes outside it are forbidden. It improves the endpoints of the two block-language constructions in this study. The exact count is proved from the actual binary code and distinct quotient languages; small direct subset calculations are regression only. The continuation still needs to close the gap between the stretched-exponential and genuinely exponential scales and to formalize the full automaton and interpolation theorem.

For context, [Duarte–Moreira–Prigioniero–Reis](https://cgi.cse.unsw.edu.au/~eptcs/paper.cgi?NCMA2024.5.pdf) treat worst-case block reversal, while [Jirásek et al.](https://doi.org/10.1016/j.tcs.2015.08.031) study binary prefix-free reversal bounds. These do not supply the interpolation above. This comparison is not a comprehensive priority claim.

## Reproduction

`VariableLengthCharges.lean` verifies the exact membership criterion for the union of translated unary supports, the effect of a first shift, and the digit-cost and remainder bounds. Compiled with Lean 4.33.1 and Mathlib and independently replayed with leanchecker (no sorry or added axioms). The actual coded DFA quotient counts, tagged composition and global interval are not yet connected end to end in Lean. Run `python3 variable_bifix_interval.py` alongside the already published `bifix_interval.py` and `bifix_binary_address.py` for the direct reverse-subset regressions (40 exact anchors, seven composed gaps and seven finite capped anchors).
