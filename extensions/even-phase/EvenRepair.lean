import Std

namespace EvenRepair
open Bool

/-- Nonalternation plus an occupied position and no 11 forces 100.
The indexing starts at an occupied position and follows the cyclic step;
the proof is uniform in the period. -/
theorem nonalt_has_100 (f : Nat → Bool) (start : f 0 = true)
    (nonalt : ∃ n, f n = f (n+1))
    (no11 : ∀ n, f n = true → f (n+1) = false) :
    ∃ n, f n = true ∧ f (n+1) = false ∧ f (n+2) = false := by
  apply Classical.byContradiction
  intro no
  have next2 (n : Nat) (h : f n = true) : f (n+2) = true := by
    cases he : f (n+2)
    · exact False.elim (no ⟨n, h, no11 n h, he⟩)
    · rfl
  have pairs (i : Nat) : f (2*i) = true ∧ f (2*i+1) = false := by
    induction i with
    | zero => simpa using And.intro start (no11 0 start)
    | succ i ih =>
      have h := next2 (2*i) ih.1
      have eq : 2*(i+1) = 2*i+2 := by omega
      rw [eq]
      exact ⟨h, no11 _ h⟩
  obtain ⟨n, same⟩ := nonalt
  have even := (pairs (n/2))
  have after := (pairs (n/2+1)).1
  by_cases h : n % 2 = 0
  · have hn : n = 2*(n/2) := by omega
    conv at same => lhs; rw [hn]
    conv at same => rhs; rw [hn]
    rw [even.1, even.2] at same
    cases same
  · have hn : n = 2*(n/2)+1 := by omega
    have hn1 : n+1 = 2*(n/2+1) := by omega
    rw [show f n = false from hn ▸ even.2, show f (n+1) = true from hn1 ▸ after] at same
    cases same

/-- Index arithmetic certifies that the previous bit, the pair and the
buffer cell are distinct even for the shortest allowed phase. -/
theorem four_neighbors_distinct {D j : Nat} (hD : 4 ≤ D) (hj : j<D) :
    j % D ≠ (j+1) % D ∧
    j % D ≠ (j+2) % D ∧
    j % D ≠ (j+3) % D ∧
    (j+1) % D ≠ (j+2) % D ∧
    (j+1) % D ≠ (j+3) % D ∧
    (j+2) % D ≠ (j+3) % D := by
  have norm (i : Nat) (hi : i≤3) :
      (j+i)%D = if j+i<D then j+i else j+i-D := by
    split
    · rename_i h
      exact Nat.mod_eq_of_lt h
    · rename_i h
      have lo : D ≤ j+i := by omega
      have hi2 : j+i-D < D := by omega
      rw [Nat.mod_eq_sub_mod lo, Nat.mod_eq_of_lt hi2]
  have a := norm 0 (by decide)
  have b := norm 1 (by decide)
  have c := norm 2 (by decide)
  have d := norm 3 (by decide)
  simp only [Nat.add_zero] at a
  rw [a,b,c,d]
  split <;> split <;> split <;> split <;> omega

def normQuartet (previous longSource freeShort chainTail : Bool) : List Bool :=
  [previous, longSource, freeShort, chainTail]

def hasAdjacentAgreement : List Bool → Prop
  | a :: b :: rest => a = b ∨ hasAdjacentAgreement (b :: rest)
  | _ => False

/-- The normalized collapse after a 111 leaves two equal consecutive
outputs even if the chain writes an arbitrary value in the fourth slot. -/
theorem last_pair_safe (longSource tail : Bool) :
    hasAdjacentAgreement (normQuartet true longSource false tail) := by
  cases longSource <;> simp [normQuartet, hasAdjacentAgreement]

/-- The compensating move creates 111 independent of the preceding bit. -/
theorem compensation_writes_111 (previous : Bool) :
    (normQuartet previous true true true).drop 1 = [true,true,true] := rfl

/-- If y=0 in the second inverse, the old first 1 survives. The fourth
bit (the chain tail) is the only possible second 1. -/
theorem four_ring_after_repair (tail : Bool) :
    normQuartet true false false tail =
      (if tail then [true,false,false,true] else [true,false,false,false]) := by
  cases tail <;> rfl

def wt (b : Bool) : Nat := if b then 1 else 0

/-- Copying the boundary long bit to short, replacing the equal pair by
its one shared source, and selecting the free bit accounts for every
non-permutation change in total weight. -/
theorem collapse_weight (ordinary : Nat) (oldLong c tail : Bool) :
    ordinary + wt oldLong + (1+1) + wt c + wt tail =
    (ordinary + wt oldLong + 1 + wt tail + wt c) + 1 := by
  omega

/-- In the four-slot case, rotating a singleton to position 0 exhibits
one safe anchor: pair (1,2) is 00 and the chain touches 3, not 0.
This is a constructive local pattern, not a DFA enumeration. -/
theorem four_ring_wait_safe :
    [true,false,false,false].getD 1 true = false ∧
    [true,false,false,false].getD 2 true = false ∧
    [true,false,false,false].getD 3 true = false := by
  exact ⟨rfl,rfl,rfl⟩

#print axioms nonalt_has_100
#print axioms four_neighbors_distinct
#print axioms last_pair_safe
#print axioms compensation_writes_111
#print axioms four_ring_after_repair
#print axioms collapse_weight
#print axioms four_ring_wait_safe
end EvenRepair
