# Closing the translation-to-weight interface

Fix a positive length l and a marked set B in ZMod l. The translation orbit and its stabilizer have product of cardinalities l. A stabilizer preserves B, hence B is a union of its additive cosets. The finite counting lemma works with the image of the coset map, so repeating a coset among representatives does not require representatives to be chosen. This proves that the stabilizer size divides B.card. The same argument feeds actual orbit and weight to the k+11 arithmetic lemmas, including the 2-versus-4 small orbit case.

Lean also verifies that two orbits of different weights embed disjointly in any excluded set containing both, with at least seven excluded masks under the k+11 close-weight hypotheses. This does not prove that the orbits are missing for any particular DFA: that translation-to-binary-word bridge is still required.

Separately, any letter failing to permute the actual core has a restriction: either a coordinate of each preimage is zero, or two distinct coordinates agree. If neither letter permutes the core, every mask reached after at least two reverse letters satisfies one of those two restrictions. The next step is to count their union and handle the two seeds separately.

Verified by `lake build`, `lake env lean Audit.lean`, and leanchecker for both new modules. Pinned references: [orbit–stabilizer](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/GroupTheory/GroupAction/Quotient.lean), [finite pointwise coset counting](https://github.com/leanprover-community/mathlib4/blob/v4.33.1/Mathlib/Algebra/Group/Action/Pointwise/Finset.lean).
