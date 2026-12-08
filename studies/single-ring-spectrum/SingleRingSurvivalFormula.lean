import Mathlib.Tactic

namespace SingleRingSurvivalFormula

variable {A : Type*} [Ring A]

/-- The board operator after the two clock-clearing b letters. -/
def survive (D : A → Prop) : ℕ → (A → Prop) → A → Prop
  | 0, S, x => S x
  | t+1, S, x => D x ∧ survive D t S (x+1)

/-- A datum after t erasing steps has exactly one original coordinate,
    and all intermediate coordinates must pass the same distance test. -/
theorem survive_spec (D S : A → Prop) (t : ℕ) (x : A) :
    survive D t S x ↔ S (x+t) ∧ ∀ j : ℕ, j < t → D (x+j) := by
  induction t generalizing x with
  | zero => simp [survive]
  | succ t ih =>
    rw [survive, ih]
    simp only [Nat.cast_succ]
    have sh : (x + 1 + (t : A)) = x + (t + 1) := by abel
    rw [sh]
    constructor
    · rintro ⟨hD,hS,hall⟩
      refine ⟨hS,fun j hj=>?_⟩
      cases j with
      | zero => simpa using hD
      | succ j =>
        have h := hall j (by omega)
        have s : x+1+(j:A) = x+(j+1) := by abel
        rw [s] at h
        simpa [Nat.cast_succ] using h
    · rintro ⟨hS,hall⟩
      have hz := hall 0 (by omega)
      refine ⟨by simpa using hz, hS, fun j hj=>?_⟩
      have h := hall (j+1) (by omega)
      have s : x+1+(j:A) = x+(j+1) := by abel
      rw [s]
      simpa [Nat.cast_succ] using h

/-- The marker's length-one tail bit examines the position which
    would be deleted in the last erasing step. -/
theorem tag_spec (D S : A → Prop) (t : ℕ) :
    survive D t S 1 ↔ S ((t:A)+1) ∧ ∀ j : ℕ, j<t → D ((j:A)+1) := by
  rw [survive_spec]
  simp only [add_comm]

theorem target_reads_different (D S : A → Prop) (h0 : ¬ D 0) (t : ℕ)
    (x : A) (h : survive D (t+1) S x) : x+(t+1:ℕ) ≠ ((t:A)+1) := by
  intro e
  have hx : x=0 := by
    rw [Nat.cast_succ] at e
    exact add_right_cancel (show x+((t:A)+1)=0+((t:A)+1) by rw [zero_add]; exact e)
  exact h0 (hx ▸ h.1)

end SingleRingSurvivalFormula
#print axioms SingleRingSurvivalFormula.survive_spec
#print axioms SingleRingSurvivalFormula.tag_spec
#print axioms SingleRingSurvivalFormula.target_reads_different
