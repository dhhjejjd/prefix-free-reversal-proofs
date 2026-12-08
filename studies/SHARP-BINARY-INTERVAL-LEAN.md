# Unconditional Lean proof of the binary bifix-free interval

The coefficient-34 interval in `SHARP-OVERLAP-REVERSAL-INTERVAL.md`
now has an unconditional end-to-end Lean proof. Build the modules below
in order in the same workspace as `SharpGapReduction`, and run
`lake env leanchecker ReversalFormal.SharpBinaryInterval`.

- `ForcedSelectorPrefix`: insert a reserved prefix of b positions and
  remove excess positions elsewhere. The set keeps exactly w positions
  and each positive-shift overlap increases by at most 2b. The sorted
  prefix positions are proved to be exactly 0 through b−1.
- `AnchoredSelectorMass`: the weighted contribution of those positions
  is controlled by a telescoping sum. The remaining normalized weight
  is at most (3N+1)/2^b. Thus no random order-statistic estimate is needed.
- `UniformMatchingMoment`: proves the exact-size inclusion bound for
  any prescribed subcollection, using finite choice identities and a
  descending-factorial inequality. Expanding a product over disjoint
  edges proves the exponential moment for sampling **without**
  replacement. It does not assume the edge indicators are independent.
- `SharpOverlapExistence`: splits each distance into two matchings.
  A closed rational power inequality, a binomial lower bound and a
  finite average give a w-element set in [0,ceil(7w/3)) for which every
  positive shift has overlap at most 0.4298w.
- `SharpBinaryInterval`: reserving floor(w/100000) lowest selectors
  raises the overlap bound by at most 0.00002w and gives the required
  weighted count. This discharges the last support-existence premise,
  and connects back to the actual binary construction, to exact
  reachable subsets, to tagged repair and padding, and to both
  minimum-DFA state counts.

The exported statements are:

- `absolute_gap`: for every positive gap D the family realizes an exact
  pair (s,s+D), with s at most 34 floor(log₂(D+2))+B for one absolute B.
- `absolute_interval`: for that form of absolute constant B, every
  integer r satisfying n≥B+68, r≥34 floor(log₂(n+2))+B and
  r+2≤2^floor((n−B)/34) is realized by the reversal of a binary bifix-free
  language of exactly n states.

The proof uses very loose finite thresholds. It asserts the asymptotic
rate and exact state counts, not practical thresholds for small n. The
deterministic polynomial conditional-expectation algorithm and its
synthesis-time bound from the preceding paper are not claimed to be
machine verified here. The results make no assertion about all numbers
outside this interval.
