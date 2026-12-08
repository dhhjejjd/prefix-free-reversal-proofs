import ReversalFormal.SelectorCollisionRepair
import Mathlib.Tactic

namespace DistanceMatchingSplit
open SelectorCollisionRepair

def parity (d i : ℕ) : ℕ := (i/d)%2

theorem parity_succ (d i : ℕ) (p : 0<d) :
    parity d (i+d) ≠ parity d i := by
  unfold parity
  rw [Nat.add_div_right _ p]
  omega

theorem disjoint_same_parity (d i j : ℕ) (p : 0<d) (ne : i≠j)
    (h : parity d i=parity d j) :
    Disjoint ({i,i+d} : Finset ℕ) {j,j+d} := by
  apply Finset.disjoint_left.mpr
  intro z hi hj
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with q|q
  · exact ne q
  · exact parity_succ d j p (by simpa [q] using h)
  · exact parity_succ d i p (by simpa [←q] using h.symm)
  · exact ne (Nat.add_right_cancel q)

def part (S : Finset ℕ) (d c : ℕ) : Finset ℕ :=
  (overlap S d).filter (fun i => parity d i=c)

theorem split_overlap (S : Finset ℕ) (d : ℕ) :
    part S d 0 ∪ part S d 1 = overlap S d := by
  ext i
  simp only [part,Finset.mem_union,Finset.mem_filter]
  constructor
  · rintro (h|h) <;> exact h.1
  · intro hi
    have H : parity d i<2 := Nat.mod_lt _ (by decide)
    by_cases z : parity d i=0
    · exact Or.inl ⟨hi,z⟩
    · exact Or.inr ⟨hi,by omega⟩

theorem split_disjoint (S : Finset ℕ) (d : ℕ) : Disjoint (part S d 0) (part S d 1) := by
  apply Finset.disjoint_left.mpr
  intro i hi hj
  have a := (Finset.mem_filter.mp hi).2
  have b := (Finset.mem_filter.mp hj).2
  omega

theorem sum_card_parts (S : Finset ℕ) (d : ℕ) :
    (part S d 0).card+(part S d 1).card=(overlap S d).card := by
  rw [← Finset.card_union_of_disjoint (split_disjoint S d),split_overlap]

theorem endpoint_matching (S : Finset ℕ) (d c : ℕ) (hd : 0<d) :
    (↑(part S d c) : Set ℕ).Pairwise (fun i j => Disjoint ({i,i+d} : Finset ℕ) {j,j+d}) := by
  intro i hi j hj e
  exact disjoint_same_parity d i j hd e
    ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

end DistanceMatchingSplit
#print axioms DistanceMatchingSplit.endpoint_matching
