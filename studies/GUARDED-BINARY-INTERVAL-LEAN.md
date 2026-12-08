# Coefficient 19.2: an unconditional Lean theorem

`GuardedBinaryInterval.absolute_gap` proves that one absolute constant
B suffices for all positive gaps D: there is a binary bifix-free
language with minimum complete DFA sizes s and s+D (after reversal),
where s is at most `floor(96 * floor(log₂(D+2)) / 5) + B`.

`GuardedBinaryInterval.absolute_interval` proves that for n≥B+40,
every integer r from `floor(96 * floor(log₂(n+2)) / 5) + B` to
`2^floor(5*(n−B)/96) − 2` occurs with exactly n original states.
The constants are asymptotic and the cutoff from this derivation is
deliberately very large. No optimal endpoint or full spectrum is claimed.

## Proof chain

1. `GuardedSelectorLanguage` proves the actual binary table accepts
   precisely the displayed guarded words.
2. `GuardedMarker` shows the opening guard takes any nonstart state to
   the sink and cannot be used from a nonempty prefix of an accepted
   word. This gives suffix-freeness and the finite state cardinality.
3. `GuardedReversePhases` classifies exactly which inverse-image subsets
   are reachable. The one-half state carries both the updated data mask
   and the old mid-marker flags. The unary phase uses T+1 because the
   zero that ends the opening guard also belongs to the reverse zero run.
4. `GuardedReverseCount` counts the disjoint phase populations. Original
   accessibility separates distinct reverse subsets.
5. `GuardedForwardMinimum` proves distinguishability in the other
   direction. Every live state is isolated by reachable inverse images
   or their Boolean combinations. For example, a half-one mask with one
   flag has one mid-marker state after subtracting its two possible
   half-data contributions. This proves the exact forward count without
   relying on informal regular-expression separation.
6. `GuardedGapArithmetic`, `GuardedOverlapExistence`, and
   `GuardedDenseSupports` provide the numerical alignment and suitable
   supports at density 5/2. The moment bound uses finite counts under
   sampling without replacement; the anchored low positions supply
   the weight bound by a deterministic telescoping sum.
7. `GuardedExactSpectrum` gives both minima and the exact approximation
   error. `GuardedBinaryInterval` combines these with the collision
   count, strong-induction repair and common padding. In particular, no
   separate selector-existence, state-distinguishability, or reachability
   assumption remains in either main theorem.

Build the modules in dependency order in the same Mathlib workspace as
the earlier interval formalizations. The sources below call
`leanchecker` in a prepared workspace; the only nonlogical deployment
requirements are the pinned Lean and Mathlib versions already used
by the project.

```sh
for m in GuardedSelectorMachine GuardedSelectorLanguage GuardedMarker \
 GuardedReversePhases GuardedReverseCount GuardedForwardMinimum \
 GuardedGapArithmetic GuardedOverlapExistence GuardedDenseSupports \
 GuardedExactSpectrum GuardedBinaryInterval; do
  lake env leanchecker ReversalFormal.$m || exit 1
done
```

The earlier deterministic runtime guarantee remains a separate
mathematical result, not a verified bit-complexity theorem. The
255 finite code regressions are checks, not premises of this proof.
