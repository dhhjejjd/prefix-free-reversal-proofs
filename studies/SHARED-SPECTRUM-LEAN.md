# Exact binary reversal counts for shared selectors, in Lean

Let \(T\subseteq\{0,\ldots,L\}\) contain \(L\), put \(w=|T|\), and let \(G(T)\)
count the nonempty finite supports \(S\subseteq\mathbb N\) for which \(S+j\subseteq T\)
for some \(j\ge 0\). For the actual binary shared-selector transition table,
`SharedSpectrumEndToEnd.both_minima` pairs the minimum sizes
\[
2L+5w+8,\qquad 9\cdot 2^{w-1}+2G(T)+2.
\]
The theorem asserts both a lower bound for every equivalent finite DFA and
existence at that bound. The language is both prefix-free and suffix-free.
The theorem takes a finite selector set, a proof of its size, and membership
of its final coordinate. It does not assume accessibility, separation,
phase closure, or uniqueness of signatures.

### Proof modules (in dependency order)

1. `SharedReverseSimulation`: inverse images under the actual four-letter
   table. Proves the complete forward-and-backward reachability characterization
   of reverse subsets. Also proves that reversing a binary word reverses the
   order of its letter pairs **and swaps the two coordinates of each pair**.
2. `SharedReverseQuotients`: separates distinct reachable reverse subsets
   by reversing a word that reaches a state in their symmetric difference.
   Reduces binary residuals to letter-boundary residuals and nondead ordered
   successor pairs, and characterizes exactly which pairs occur.
3. `SharedReverseCardinality`: partitions and counts the boundary and
   intermediate classes. If \(w=|T|\), the boundary contribution is
   \(2^{w+1}+G(T)+2\); the intermediate contribution is
   \(5\cdot 2^{w-1}+G(T)\).
4. `SharedSpectrumEndToEnd`: constructs the residual DFA and proves the
   universal lower bound, then packages both minima and the language class.

For the second-bit signatures, the five classes have sizes
\(1,2^{w-1},2^w,2^w-1,G(T)\), respectively. Their proofs distinguish the two
data classes by the most recently read bit, not by the presence of a query
successor (which can be empty). An all-zero query is the dead set, but an
all-zero data mask is not: it still contains the data-tail state. An empty
unary support is also dead. A nonempty unary support is reconstructed from
its shifted support and the test for membership of zero. This treatment
allows \(w=1\), holes in (T), and \(0\notin T\).

Place these modules and their earlier dependencies in `ReversalFormal/`
in the Mathlib workspace. Build them in the order above and run
`lake env leanchecker ReversalFormal.SharedSpectrumEndToEnd`.
The theorem formalizes the shared-core exact pair already given in
`SHARED-CORE-REVERSAL.md`; it is not a new claim of priority for the
underlying combinatorial formula. It does not formalize the selector
existence proof for the gap-free exponential interval or settle the
complete binary prefix-free reversal spectrum.
