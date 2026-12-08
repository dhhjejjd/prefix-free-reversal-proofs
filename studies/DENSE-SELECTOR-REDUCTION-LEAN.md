# Dense-selector reduction for the exponential interval

The interval with coefficient 116 is now connected in Lean to a single
combinatorial input, `DenseGapReduction.denseSupportExists`.
No automata-theoretic hypotheses remain in the input. This release does
not prove that input in Lean.

For every width w above a fixed threshold, the input asks for w distinct
positions, with maximum at most 7w, ordered from largest to smallest.
Tripling the positions must give weighted placement count at most
168·2^w. Every positive shift overlap must have cardinality bounded by
an integer K with 1000K ≤ 143w. The paper used uniform random supports
to prove these simultaneous conditions; that existence argument is the
remaining formalization target.

## Modules, in build order

1. `SelectorIdealArithmetic`: arbitrary binary digits offset the
   weighted count, independently of the common shift. Euclidean division
   aligns any target in the width band with remainder 0–3 and a common
   shift of at most 1024.
2. `SelectorCollisionCounting`: the projection from subset placements
   to reachable normalized supports is surjective. It is injective on
   placements of cardinality above the overlap cap. Lower and upper
   bounds are proved with finite-set injections, not with regressions.
3. `SelectorWeightedPlacements`: a dependent finite bijection counts
   all placements by their smallest selector. At a given selector, each
   greater selector can be independently present or absent.
4. `SelectorPerturbation`: triple-spacing and the 0/1 perturbations
   preserve the overlap cap. The collision bound transfers to genuine
   selector sets in the transition-table construction.
5. `SelectorBinomialBudget`: exact small-subset count and a weighted
   binomial bound, with the entropy comparison expressed in natural
   numbers (1000th powers).
6. `SharedSelectorApproximation`: packages actual reversal sizes and
   the resulting exact error identity.
7. `DenseGapReduction`: uses an explicit polynomial-absorption
   threshold, integer logarithms, recursive exact repair and common
   padding. `explicit_interval_of_dense_support` gives the interval at
   prescribed source size, including both sides of the diagonal.

`DistanceMatchingSplit` is a separate helper for the remaining support
existence proof: for d>0, splitting starting positions by the parity of
floor(i/d) produces two edge matchings, and exactly partitions the
positive shift overlap.

The fixed threshold used to absorb overhead is deliberately loose.
The proof controls the exponential rate, not the practicality of its
finite cutoff. It does not classify the complete fixed-binary spectrum.
