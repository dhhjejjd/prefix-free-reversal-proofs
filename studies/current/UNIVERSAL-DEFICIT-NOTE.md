# Arbitrary-DFA top-band normal form: permutation letter

These three additional modules are in the same Lean project.

* RestrictionCount proves the one- or two-coordinate repair injection into masks that violate both restrictions, retaining the original updated bits for injectivity. It handles equal supports (including reversed pairs) separately, and proves the quarter bound without enumerating the masks.
* UniversalDeficit reconciles the core-mask deficit with the actual number of reversal residuals, removes at most the two one-letter seeds, and proves that an arbitrary accessible separated binary prefix-free DFA with k≥17 and M≤k+11 has exactly one core-permuting letter. The language-level theorem uses minimal state counts for both the original and reversed languages.
* CoreRotation realizes natural powers by real repeated letters, realizes inverse transformations using a positive finite-period power, and proves that these preserve both reachability and nonreachability. It coordinates actual permutation cycles by ZMod and uses one common nonnegative exponent for two independently chosen shifts when periods are coprime.

The combined top-spectrum iff is not yet formalized. The next steps are to use the last-letter split and cyclic coordinates to exclude multiple exits, then exclude mergers meeting the exit cycle, then attach the sharp gap and explicit witness proofs. No change to the candidate k+11 range is being claimed here.

Rechecked with lake build, lake env lean Audit.lean, and leanchecker for all three modules.
