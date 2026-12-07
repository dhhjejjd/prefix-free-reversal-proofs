import ReversalFormal.UpperBandComplete
import Mathlib.Combinatorics.Enumerative.InclusionExclusion

namespace ReversalFormal.PhaseColorCount
open scoped BigOperators

/-- Color equality along the given directed edges; the equivalence closure
automatically treats them as undirected for this purpose. -/
def Respects {A : Type u} (E : A→A→Prop) (C : A→Bool) : Prop :=
  ∀ x y, E x y→C x=C y

abbrev Components {A : Type u} (E : A→A→Prop) := Quotient (Relation.EqvGen.setoid E)

theorem respects_path {A : Type u} {E : A→A→Prop} {C : A→Bool}
    (h : Respects E C) (x y : A) (xy : Relation.EqvGen E x y) : C x=C y := by
  induction xy with
  | rel a b hE => exact h a b hE
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Every component supplies exactly one independent bit. -/
def colorEquiv {A : Type u} (E : A→A→Prop) :
    {C : A→Bool // Respects E C} ≃ (Components E→Bool) where
  toFun C := Quotient.lift C.val (fun x y h => respects_path C.prop x y h)
  invFun C := ⟨fun x => C (Quotient.mk _ x),fun x y H =>
    congrArg C (Quotient.sound (Relation.EqvGen.rel x y H))⟩
  left_inv C := Subtype.ext rfl
  right_inv C := by
    funext x
    induction x using Quotient.inductionOn
    rfl

theorem component_color_count {A : Type u} [Finite A] (E : A→A→Prop) :
    Nat.card {C : A→Bool // Respects E C}=2^Nat.card (Components E) := by
  classical
  letI : Fintype (Components E) := Fintype.ofFinite _
  rw [Nat.card_congr (colorEquiv E),Nat.card_fun]
  simp

section FinitePhases
variable {A : Type u} [Fintype A] {I : Type v} [DecidableEq I]

noncomputable def phaseColors (E : A→A→Prop) : Finset (A→Bool) := by
  classical exact Finset.univ.filter (Respects E)

@[simp] theorem phaseColors_mem (E : A→A→Prop) (C : A→Bool) :
    C∈phaseColors E ↔ Respects E C := by
  classical simp [phaseColors]

def unionEdges (t : Finset I) (E : I→A→A→Prop) (x y : A) : Prop :=
  ∃ i∈t, E i x y

theorem respects_union_iff (t : Finset I) (E : I→A→A→Prop) (C : A→Bool) :
    Respects (unionEdges t E) C ↔ ∀ i∈t, Respects (E i) C := by
  constructor
  · intro H i hi x y e
    exact H _ _ ⟨i,hi,e⟩
  · rintro H x y ⟨i,hi,e⟩
    exact H i hi x y e

theorem phaseColors_card (E : A→A→Prop) :
    (phaseColors E).card=2^Nat.card (Components E) := by
  classical
  have Y := component_color_count E
  have X : Nat.card {C : A→Bool // Respects E C}=(phaseColors E).card := by
    letI : Fintype {C : A→Bool // Respects E C} := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (phaseColors_mem E)
  exact X.symm.trans Y

theorem intersection_colors (t : Finset I) (E : I→A→A→Prop) (ht : t.Nonempty) :
    t.inf' ht (fun i => phaseColors (E i))=phaseColors (unionEdges t E) := by
  classical
  ext C
  rw [phaseColors_mem,respects_union_iff]
  simp

/-- Exact inclusion-exclusion over phase tests. The intersection term uses
the components of the union of the selected phase graphs. -/
theorem phase_union_color_count (s : Finset I) (E : I→A→A→Prop) :
    ((s.biUnion (fun i => phaseColors (E i))).card : ℤ) =
      ∑ t : s.powerset.filter (·.Nonempty),
        (-1 : ℤ)^(t.val.card+1) * (2 : ℤ)^Nat.card (Components (unionEdges t.val E)) := by
  classical
  rw [Finset.inclusion_exclusion_card_biUnion]
  apply Finset.sum_congr rfl
  intro t _
  rw [intersection_colors,phaseColors_card]
  norm_cast

end FinitePhases
end ReversalFormal.PhaseColorCount
