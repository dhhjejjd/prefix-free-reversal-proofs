# An explicit exponent for the exponential binary reversal interval

There is an absolute constant B such that every positive gap D has a binary bifix-free witness with complexity pair (s,s+D) and
[
s\le116\log_2(D+2)+B.
]
Consequently, for sufficiently large n the binary prefix-free reversal spectrum at exact source size n contains every integer R with
[
116\log_2(n+2)+B\ \le R\le\ 2^{(n-B)/116}.
]
In particular, any fixed exponent c<1/116 works in a right endpoint 2^(cn). This is an explicit constant for the shared-core proof, not an optimal exponent and not a characterization of the top band.

## 1. A denser support with bounded first weighted moments

Choose a uniform w-subset S of {0,…,7w−1}. We show it can satisfy simultaneously, for all sufficiently large w:

1. Each positive shift intersection has size strictly less than θw, where θ=143/1000.
2. If S={s₁<⋯<s_w}, then I(3S)=∑_i(3s_i+1)2^(w−i)≤168·2^w.

For the first property, initially select each point independently with probability 1/7. For any given d>0, the distance-d edges form disjoint paths, so split them into two matchings. Within each matching, the two-endpoint selection indicators are independent because the edges are disjoint. Their combined mean is at most w/7. If total is at least θw, one matching is at least (θ−1/7)w/2 above its own mean. By [Hoeffding's inequality](https://www.cs.rpi.edu/academics/courses/spring06/random/hoefding.pdf), failure for a fixed d has probability at most 2exp(−κw) for an absolute κ>0 (each matching has at most 7w indicators). Conditioning on exactly w selected points costs at most a 7w+1 factor: w is a mode of Bin(7w,1/7), by its successive probability ratios. Union bounding over the at most 7w−1 differences still gives failure o(1).

For the second property, the w+1 gaps of a uniform w-subset, including the two edge gaps and excluding the selected points, form a uniform weak composition of 6w. Thus their expectations are equal, and
[
\mathbb E(s_i+1)=i\frac{7w+1}{w+1}<7i.
]
It follows that E[I(3S)/2^w]<21∑_{i≥1}i2^(−i)=42. Markov's inequality bounds failure of the threshold 168 by 1/4. The two required properties therefore hold simultaneously with probability bounded away from zero. One can sample and directly verify the two finite conditions; no deterministic efficient dense-support selection is claimed.

## 2. Compose with the shared-core exact count

At width w set T={3s_i+m+ε_i}, where ε_i∈{0,1} and ε_w=0. The disjoint difference buckets preserve property 1. Use the ideal gap of the prior shared-core argument: replace G(T) by I(T), and subtract source size. At m=0 and ε=0 its baseline B_w satisfies B_w≤512·2^w. For targets
[
512\cdot2^w\le D<512\cdot2^{w+1}
]
apply the same quotient/remainder construction with Q_w=2^(w+1)−4; it chooses 0≤m≤1024 and an ideal gap equal to D−u, 0≤u≤3. Thus max T≤21w+1024, so the actual shared core costs at most 47w+2056 source states.

As before, any repeated normalized shape has at most θw elements. Let K=floor(θw). The weighted overcount is at most (max T+1) times ∑_(j≤K) binom(w,j). Using the binomial generating function with x=1/6,
[
\sum_{j\le K}\binom wj\le 6^K(7/6)^w
\le (6^{143/1000}(7/6))^w <2^{0.594w}.
]
The strict inequality is the exact integer comparison `7^1000 < 2^594 · 6^857`. The nonnegative repair gap E consequently satisfies log₂(E+2)≤0.594w+O(log w).

Induct on D in the prescribed-gap construction. A nonzero E<D is corrected at cost ≤116log₂(E+2)+B by induction, and tags cost one more state. Because 47+116·0.594=115.904<116, for sufficiently large w the linear slack absorbs the O(log w) and constant costs, so the total is at most 116log₂(D+2)+B. The constant B is charged once along any recursion path; enlarge it for the finitely many smaller D. A zero correction omits the additional branch. Common padding and reversal then transfer to the stated exact-source interval.

## 3. State-size and synthesis-time variants

The dense construction gives the displayed source constant. The previous sparse support, with H=4096w, instead yields an especially cheap exact correction. Write V_i=(T−t_i)∩ℕ. Then the overcount equals
[
\sum_i (t_i+1)\cdot\left|\bigcup_{j>i}
\{U\subseteq V_i\cap V_j:0\in U\}\right|.
]
Indeed a placement at t_i loses its weight precisely when the same normalized shape has a later placement, and counting a union avoids subtracting twice. Generate pair-intersection subsets only, sort and deduplicate by shape and placement to obtain the exact weight.

For these sparse supports, K=2ceil(w/512)≤w/256+2 bounds each intersection. Deterministic polynomial support selection from the previous proof and pair-intersection enumeration yield synthesis in O(poly(log D)·D^(1/256)) bit operations for the smaller-side witness. The old recursion halves logarithmic size and carries finite bit lengths. This does not assert polynomial time in log D, and does not describe the time needed to output the much larger reversed automaton. The dense state-size guarantee and sparse running-time guarantee are not claimed simultaneously.

More generally, for every fixed η>0 one can obtain source size O_η(log D) and deterministic synthesis time O(D^η poly(log D)). In the sparse proof choose H=λw with integer λ≥4096 and 16/λ≤η. The same matching argument works with k=ceil(8w/λ), so K≤16w/λ+2. The error still contracts the logarithmic gap by a fixed factor for sufficiently large w (the binomial tail bound only improves as λ increases). State costs per level are O_η(w). Sorting collision placements costs at most 2^K poly(w)≤4D^η poly(log D) at each level; the deterministic support selector of the earlier proof is polynomial for fixed λ.

## Scope

The state-size constant and the faster sparse synthesis both concern the already established global interval; they do not say all sizes above it are forbidden. The probability argument uses Hoeffding as stated, and regular-language count/recursion inherits the exact shared-core proofs. The accompanying Lean files check the numerical entropy inequality and the two-bit compiler/counting machinery; the full dense probability argument and asymptotic theorem are still hand proofs.


## Lean checkpoint and reproduction

The files included in this batch separate what is formally checked.

- PairCodeResiduals.exact_count partitions all quotients of a two-bit encoding into old boundary quotients and the distinct live ordered successor-language pairs. The all-dead signature is omitted and parity proves disjointness.
- PairCodeMachine.compiled_correct proves this for an actual binary transition-table compiler. PairCodeMachine.from_transition_count turns the quotient statement into a formula directly in terms of the two-letter signatures of an accessible minimal four-letter input machine.
- PairCodeLanguageClass proves that reversing the binary code reverses the symbols and swaps their two bits, and that prefix- and suffix-freeness are preserved.
- SharedForwardSignatures instantiates the shared-core **forward** four-letter table, proves accessibility and the dead state, classifies the intermediate pairs, and obtains the exact binary number 2L+5w+8 under original four-letter state distinguishability. This distinguishability remains a paper proof.
- SharedRollingMask proves actual width-step reachability of all 2^w rolling masks, that a single lookup distinguishes different masks, and that the fixed-first-bit slices have size 2^(w−1) for width w≥1. This is not yet a full formalization of the reverse quotient count.
- DenseSelectorNumbers checks the integer entropy comparison and numerical induction slack. Probability, language-side minimality of the forward/reverse four-letter tables, and the full interval are not yet proved end to end.

The files were compiled in Lean 4.33.1 with Mathlib and replayed using leanchecker, with standard axioms only. Put modules in ReversalFormal/ so imports resolve. Compile PairCodeResiduals after BifixPaddingResiduals, then PairCodeMachine and PairCodeLanguageClass, then SharedForwardSignatures. SharedRollingMask and DenseSelectorNumbers can be checked independently. The Python selector_constants.py verifies a supplied dense selector and compares sorted collision correction with the existing map implementation on small supports; this regression does not prove the theorem.
