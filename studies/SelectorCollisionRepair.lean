import ReversalFormal.SharedSelectorSupports

namespace SelectorCollisionRepair
open SharedSelectorSupports

def overlap (T : Finset ℕ) (d : ℕ) : Finset ℕ :=
  T.filter (fun t => t+d∈T)

/-- Two placements of U put a full translate of it inside the
corresponding intersection. This is an injection, not an averaging bound. -/
theorem repeated_placement_charges_overlap (T U : Finset ℕ) (a b : ℕ)
    (hab : a < b) (A : placed T U a) (B : placed T U b) :
    U.card ≤ (overlap T (b-a)).card := by
  let e : ℕ ↪ ℕ := ⟨fun x => x+a, fun _ _ h => Nat.add_right_cancel h⟩
  have H : U.map e ⊆ overlap T (b-a) := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp ht
    refine Finset.mem_filter.mpr ⟨A u hu,?_⟩
    change u+a+(b-a) ∈ T
    have eq : u+a+(b-a)=u+b := by omega
    rw [eq]
    exact B u hu
  have h := Finset.card_le_card H
  simpa using h

theorem large_shape_has_unique_placement (T U : Finset ℕ) (K a b : ℕ)
    (small : ∀ d>0, (overlap T d).card ≤ K)
    (big : K < U.card) (A : placed T U a) (B : placed T U b) :
    a=b := by
  rcases lt_trichotomy a b with h | h | h
  · have c := repeated_placement_charges_overlap T U a b h A B
    have d := small (b-a) (by omega)
    omega
  · exact h
  · have c := repeated_placement_charges_overlap T U b a h B A
    have d := small (a-b) (by omega)
    omega

/-- Distinct differences remain in distinct buckets after the 0/1
perturbations of triple-spaced selectors. -/
theorem triple_bucket (x y : ℕ) (a b c d : ℕ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (E : 3*x+a+d=3*y+c+b) : x=y := by omega

/-- Abstract exact repair. Every recursive call must strictly decrease the
gap and at least halve the budget index; no smaller witness is assumed
beyond the induction hypothesis. -/
theorem repair_induction (level : ℕ→ℕ) (C : ℕ) (Witness : ℕ→ℕ→Prop)
    (join : ∀ {s t D E}, Witness s D → Witness t E → Witness (s+t+1) (D+E))
    (step : ∀ D, (∃ s ≤ C*level D, Witness s D) ∨
      ∃ s E, E < D ∧ 2*level E ≤ level D ∧ 2*(s+1) ≤ C*level D ∧ Witness s (D-E)) :
    ∀ D, ∃ s ≤ C*level D, Witness s D := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    rcases step D with base | ⟨s,E,he,hl,hcost,hw⟩
    · exact base
    · obtain ⟨t,ht,hw'⟩ := ih _ he
      have adj : D-E+E=D := by omega
      refine ⟨s+t+1,?_ , adj ▸ join hw hw'⟩
      have bound := Nat.mul_le_mul_left C hl
      nlinarith

end SelectorCollisionRepair
#print axioms SelectorCollisionRepair.large_shape_has_unique_placement
#print axioms SelectorCollisionRepair.triple_bucket
#print axioms SelectorCollisionRepair.repair_induction
