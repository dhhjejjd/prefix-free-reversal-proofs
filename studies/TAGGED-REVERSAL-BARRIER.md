# An exact algorithm and a growth barrier for tagged reversal constructions

Consider the binary bifix-free languages generated from the nonuniform anchors of the preceding study and any fixed finite repertoire of bifix-free base languages, using:
- tagged addition (A,B)↦0A0∪1B1;
- reversal of any subexpression;
- common zero padding.

Include the singleton ε language and the bounded-range base gadgets used in the preceding gap theorem. If S(n) is the set of reverse sizes attainable in this model at exact source size n, then
[
|S(n)|=2^{\Theta(\sqrt{n\log n})}
]
for all sufficiently large n. The largest contiguous run in S(n) has the same growth order. These statements are specific to the tagged model, not to all binary prefix-free languages. In particular, iterating tagged sums alone cannot produce the desired 2^(cn)-long contiguous run.

The entire S(n) also has an exact output-enumerating algorithm taking 2^O(sqrt(n log n)) time and space. Separately, although large holes cannot all be removed in this model, the high part of its spectrum is dense to any fixed inverse-polynomial *relative* precision on a suitable exponential range.

## 1. Normal form and exact enumeration

The preceding anchor with w≥1,m≥0 has pair
(s_i,r_i)=(5w+6+2m,(m+4)2^w+3).
Its gap δ_i=r_i−s_i is nonnegative (at w=1 it is 2m; subsequently the base and slope increase). For each anchor or base gadget allow both orientations. Write (p_i,q_i) for the oriented pair, use cost p_i+1, and attach signed integer gap q_i−p_i.

Tagged addition adds both pairs with an extra state on each side. Reversal distributes over tags and exchanges the two sizes of each component. After pushing such flips to the leaves, the total pair before padding is therefore (Σp_i+t−1, Σq_i+t−1) for t leaves. If padding occurred inside the expression, it contributes the same count in both orientations, and can be moved to the root at the level of state counts. Hence for n fixed, exactly the following signed integers occur as R−n:
[
\sum_i(q_i-p_i)\quad\text{for a nonempty multiset with}\quad
\sum_i(p_i+1)\le n+1.
]
The sufficiency constructs the tagged expression in any order and then appends the exact common padding. This proves the claimed normal form for both signs and arbitrary nesting.

There are only O(n²) orientation types of cost at most n+1, since w,m are each O(n), plus the fixed base types. Run the unbounded knapsack DP by exact cost, storing at each cost the set of signed attainable sums (only the cost-zero seed has an empty expression). Each transition adds the cost and the gap of one available type. Read all costs 1 through n+1 and add n to each resulting gap. This is an exact algorithm for the tagged class, not a search over DFAs or a claim about the full spectrum.

## 2. Binary carrying gives a subexponential ceiling

In any allowed multiset, even if a leaf is flipped, its unflipped source size s_i is at most the paid source size. Thus Σw_i and Σ(m_i+4) over all anchors are both O(n). The gap is
[
D=P_+-P_-+E,\qquad
P_\pm=\sum_{i\text{ with sign }\pm}(m_i+4)2^{w_i},
\qquad |E|=O(n).
]
Indeed the linear corrections 3−s_i, with signs, have absolute total O(n); any fixed base-gap contribution is O(n) too. No term depends on the parenthesization.

For a binary integer P define its position charge as the sum of the indices of its one bits. For each coefficient c_i=m_i+4, expand c_i2^w_i separately. Before carrying, its charge is at most
[
w_i(1+\lfloor\log_2 c_i\rfloor)+(1+\lfloor\log_2 c_i\rfloor)^2 .
]
The first terms sum to O(n log n). The second sum is O(n), because (1+floor log₂ c)^2≤4c for integer c≥1 (prove (1+b)^2≤4·2^b by checking b=0,1,2 and using the ratio ≤(4/3)^2 thereafter). Carries never increase the charge: replacing two positions j by one position j+1 changes it by 1−j≤0, and initially all positions are at least 1. Each carry reduces the total number of terms and preserves the represented value. Thus each of P_+,P_- has position charge at most M=O(n log n).

To count the possible P with charge at most M, count subsets of positive indices of sum at most M. For t>0 this count is at most
[
e^{tM}\prod_{j\ge1}(1+e^{-tj})
\le\exp\left(tM+\sum_{j\ge1}e^{-tj}\right)
\le\exp(tM+1/t)
]
using 1+x≤exp(x) and e^t−1≥t. Use t=M^(−1/2). The product bound follows first for finite ranges and then by monotone limits. Accounting for the two signs and the O(n) correction values still gives at most 2^O(sqrt(n log n)) distinct gaps, and the same bound on S(n).

The lower follows from the preceding constructive interval, because every witness there uses exactly this anchor repertoire, tagged addition, a possible flip and common padding. The interval from n to 2^Ω(sqrt(n log n)) alone gives the claimed order for cardinality and longest consecutive run. Each intermediate DP row is also bounded by the same counting argument and contains only O(n)-bit integers (all anchor widths are O(n)); hence polynomial overhead in n yields the stated total running time. The output size already has the same order on an exponential scale.

## 3. Inverse-polynomial relative gaps at a genuinely exponential scale

Fix any positive integer k. For all sufficiently large n, put M=floor(n/(2048k)). For every integer target R=n+D with 0≤D≤2^(n/(100k)), an attainable R' from this model satisfies
[
0\le R-R' < D/(4M)^k
]
unless D=0, when use R'=R. If the algorithm finishes the gap exactly then the strict inequality holds trivially for D>0.

To see this, as long as the remaining target D0 is at least 2^(b+6), where b=floor(log₂ M), set ℓ=floor(log₂ D0) and w=ℓ−b−3≥3. The anchor gap is δ_w+m(2^w−2), where 0<δ_w<4·2^w. Greedily choose m=floor((D0−δ_w)/(2^w−2)). This is nonnegative since D0≥8·2^w, and m<2^(b+5)≤32M. The remaining error is strictly below 2^w≤D0/(8·2^b)≤D0/(4M), and the source cost of this anchor is at most 5n/(100k)+6+64M. Do at most k such steps and add by tags. Their total cost including tags is less than n/2 for all sufficiently large n (depending on k). If the remainder is smaller than 2^(b+6)≤64M at any stage, use the previous exact block-gap witness to finish it at O(log² n) additional cost; that witness is available *in the tagged model* via the preceding variable-length recursion on this smaller gap using the fixed-range block base cases. Either way pad commonly to exact source size. This shows local density on an exponential range, not a contiguous range there; the cardinality bound above forbids the latter within the model.

## 4. What the barrier does and does not say

The argument exploits positive-index binary carrying and linear overhead for each separately paid leaf. Sharing read/countdown states between different widths is not represented by tagged addition and is not ruled out. In particular the barrier does not decide the full fixed-binary spectrum. The Lean source certifies the central positive-position carry reduction; the analytic partition estimate, the exact tagged-expression normal form at the language level and the complete enumeration complexity are currently hand proofs.

## Reproduction

`TaggedBinaryCharge.lean` checks that any finite list of positive binary positions has a duplicate-free normalization with the same value and no larger charge. `TaggedGapComposition.lean` checks the equivalence between signed-cost reachability and finite lists of leaves. Both compiled with Lean 4.33.1 and passed leanchecker, with no sorry or added axioms. Run `python3 tagged_reversal_spectrum.py` alongside the preceding constructor scripts to test the enumerator on small state budgets and the sparse approximation on larger parameters. These tests do not supply the asymptotic estimates.
