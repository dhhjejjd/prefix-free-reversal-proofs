import Mathlib

namespace SingleRingSinkCount

variable {V : Type*} [DecidableEq V]

/-- Acyclicity is provided by a rank increasing along every arc. -/
theorem sink_of_rank (S : Finset V) (hne : S.Nonempty)
    (arc : V → V → Prop) (r : V → ℕ)
    (hr : ∀ x ∈ S, ∀ y ∈ S, arc x y → r x < r y) :
    ∃ x ∈ S, ∀ y ∈ S, ¬ arc x y := by
  classical
  obtain ⟨x, hx, hxmax⟩ := Finset.exists_max_image S r hne
  exact ⟨x, hx, fun y hy ha => (not_lt_of_ge (hxmax y hy)) (hr x hx y hy ha)⟩

/-- Count each object by its nonempty finite set of witnesses. -/
theorem witness_upper (F : Finset (Finset V)) (w : Finset V → Finset V)
    (h : ∀ S ∈ F, (w S).Nonempty) :
    F.card ≤ (F.sigma w).card := by
  rw [Finset.card_sigma]
  simpa using (Finset.sum_le_sum (s := F) (f := fun _ => (1:ℕ))
    (g := fun S => (w S).card) (fun S hS => Finset.card_pos.mpr (h S hS)))

/-- If at most two witnesses exist, the excess is exactly the number of
    objects counted twice; this does not assume disjoint input supports. -/
theorem witness_twice (F : Finset (Finset V)) (w : Finset V → Finset V)
    (lower : ∀ S ∈ F, (w S).Nonempty)
    (upper : ∀ S ∈ F, (w S).card ≤ 2) :
    (F.sigma w).card = F.card + (F.filter (fun S => (w S).card = 2)).card := by
  classical
  rw [Finset.card_sigma]
  calc
    ∑ S ∈ F, (w S).card = ∑ S ∈ F, (1 + if (w S).card = 2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro S hS
      have h₁ := Finset.card_pos.mpr (lower S hS)
      have h₂ := upper S hS
      split <;> omega
    _ = _ := by simp [Finset.sum_add_distrib, ← Finset.sum_filter]

/-- The coefficient comparison for the odd case is strict for all lengths. -/
theorem odd_competitor (d T : ℕ) (hT : 0 < T) :
    5 * (4*d+9) * T < 2 * (10*d+27) * T := by
  apply Nat.mul_lt_mul_of_pos_right _ hT
  omega

#print axioms sink_of_rank
#print axioms witness_upper
#print axioms witness_twice
#print axioms odd_competitor

end SingleRingSinkCount
