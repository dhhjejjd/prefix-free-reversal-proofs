# From selector approximations to exact binary bifix-free state pairs

This release proves the language-level operations used to repair gaps
and reach a prescribed source size. It uses the actual shared-selector
two-bit transition table proved in the previous release.

- `TaggedBifixComposition` proves the exact forward count for
  `0 K 0 ∪ 1 J 1` and proves that reversal commutes with this operation.
  Both branches must be nonempty. Their tagged nonempty quotients
  differ by the last letter; the branches share the empty quotient.
  The initial language and the singleton epsilon quotient are two
  additional states, making the net charge one. The proof does not
  assume the component languages are finite.
- `FiniteWordResiduals` proves that the finite list of accepted words
  yields all nonempty quotients by taking only their prefixes, plus the
  common empty quotient. It checks a four-word base language
  `{000,001,100,110}` with minimum sizes 7 and 8. Only this explicit
  example uses closed kernel computation. There is no DFA search in the
  proof.
- `BifixGapRepair` derives the base witness `(8D-1,9D-1)` for every
  positive D, then closes budgeted exact repair by strong induction on
  D. No availability of a smaller witness is assumed.
- `BifixCommonPadding` proves both precise padding counts, exact
  transfer on either side of the diagonal, and the concrete reduction
  `spectrum_from_selectors` to a numerical selector-set premise. It
  also proves an unconditional band: for min(n,m) at least two, the
  pair (n,m) is attained whenever
  `8 * |n-m| ≤ min(n,m)+1`.

The exponential-band proof now has one outstanding substantive formal
ingredient: supply the selector sets with the numerical existence and
error-budget guarantees required by `spectrum_from_selectors`. The
unconditional linear band above is not a new best bound for the project;
it is a machine-checked consequence that does not use that ingredient.
The full fixed-binary prefix-free spectrum is not classified.

Build the Lean modules in the preceding order after the four shared-core
reverse proof modules, then check `ReversalFormal.BifixCommonPadding`
with `leanchecker`.
