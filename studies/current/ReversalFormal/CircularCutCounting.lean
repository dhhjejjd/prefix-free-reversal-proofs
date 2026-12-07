import ReversalFormal.CircularCutBridge
import ReversalFormal.OrbitWeights

namespace ReversalFormal.ExitObstructions
open scoped Pointwise
open ReversalFormal.TopBand

abbrev CircularValid {l : Nat} (s t : ZMod l) (H : Finset (ZMod l)) :=
  ∀ u ∈ H, u+s∈H ↔ u+t∉H

theorem valid_empty {l : Nat} (s t : ZMod l) :
    CircularValid s t ∅ := by simp [CircularValid]

theorem valid_translate {l : Nat} (s t a : ZMod l) (H : Finset (ZMod l))
    (h : CircularValid s t H) : CircularValid s t (a +ᵥ H) := by
  classical
  have mem (u : ZMod l) : a+u ∈ a +ᵥ H ↔ u∈H :=
    Finset.add_mem_vadd_finset_iff a
  intro z hz
  let u := z-a
  have eq : a+u=z := by rw [add_comm]; exact sub_add_cancel z a
  have hu : u∈H := (mem u).mp (eq.symm ▸ hz)
  rw [←eq,add_assoc,add_assoc,mem,mem]
  exact h u hu

theorem valid_union_separated {l : Nat} (s t : ZMod l) (H K : Finset (ZMod l))
    (hH : CircularValid s t H) (hK : CircularValid s t K)
    (hHK : ∀ u∈H, u+s∉K ∧ u+t∉K) (hKH : ∀ u∈K, u+s∉H ∧ u+t∉H) :
    CircularValid s t (H∪K) := by
  classical
  intro u hu
  obtain hu|hu := Finset.mem_union.1 hu
  · obtain ⟨s0,t0⟩ := hHK u hu
    simpa [Finset.mem_union,s0,t0] using hH u hu
  · obtain ⟨s0,t0⟩ := hKH u hu
    simpa [Finset.mem_union,s0,t0] using hK u hu

theorem count_from_translation_orbit {l : Nat} [NeZero l]
    (s t : ZMod l) (H : Finset (ZMod l)) (hv : CircularValid s t H) (hn : H.Nonempty) :
    1 + translationCount H ≤ Nat.card (CircularCuts s t) := by
  classical
  let A := AddAction.orbit (ZMod l) H
  have hv' (X : A) : CircularValid s t X.val := by
    obtain ⟨a,ha⟩ := AddAction.mem_orbit_iff.1 X.prop
    exact ha ▸ valid_translate s t a H hv
  let f : Unit ⊕ A → CircularCuts s t :=
    fun z => match z with
      | .inl _ => ⟨∅,valid_empty s t⟩
      | .inr X => ⟨X.val,hv' X⟩
  have noempty (X : A) : X.val ≠ ∅ := by
    have Hpos : 0 < H.card := Finset.card_pos.2 hn
    have pp := translated_weight X.prop
    intro e
    rw [e,Finset.card_empty] at pp
    omega
  have fi : Function.Injective f := by
    rintro (x|x) (y|y) e
    · cases x; cases y; rfl
    · exact (noempty y (congrArg (fun z : CircularCuts s t => z.val) e).symm).elim
    · exact (noempty x (congrArg (fun z : CircularCuts s t => z.val) e)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun z : CircularCuts s t => z.val) e))
  letI : Fintype (CircularCuts s t) := by unfold CircularCuts; infer_instance
  have K := Nat.card_le_card_of_injective f fi
  rw [Nat.card_sum] at K
  simpa [A,translationCount] using K

/-- Two different translation orbits of nonempty valid zero-sets,
together with the empty set, represent disjoint circular obstructions. -/
theorem count_from_two_translation_orbits {l : Nat} [NeZero l]
    (s t : ZMod l) (H K : Finset (ZMod l))
    (hH : CircularValid s t H) (hK : CircularValid s t K)
    (pH : H.Nonempty) (pK : K.Nonempty)
    (dis : Disjoint (AddAction.orbit (ZMod l) H) (AddAction.orbit (ZMod l) K)) :
    1 + (translationCount H + translationCount K) ≤ Nat.card (CircularCuts s t) := by
  classical
  let A := AddAction.orbit (ZMod l) H
  let B := AddAction.orbit (ZMod l) K
  have valid {T : Finset (ZMod l)} (hv : CircularValid s t T)
      {X : Finset (ZMod l)} (hx : X∈AddAction.orbit (ZMod l) T) : CircularValid s t X := by
    obtain ⟨a,rfl⟩ := AddAction.mem_orbit_iff.1 hx
    exact valid_translate s t a T hv
  let f : Unit ⊕ (A ⊕ B) → CircularCuts s t :=
    fun z => match z with
      | .inl _ => ⟨∅,valid_empty s t⟩
      | .inr (.inl X) => ⟨X.val,valid hH X.prop⟩
      | .inr (.inr X) => ⟨X.val,valid hK X.prop⟩
  have noempty {T X : Finset (ZMod l)} (hp : T.Nonempty) (hp' : X ∈ AddAction.orbit (ZMod l) T) :
      X ≠ ∅ := by
    have Hpos := Finset.card_pos.2 hp
    have pp := translated_weight hp'
    intro e
    rw [e,Finset.card_empty] at pp
    omega
  have fi : Function.Injective f := by
    rintro (x|x|x) (y|y|y) e
    · cases x; cases y; rfl
    · exact (noempty pH y.prop (congrArg (fun z : CircularCuts s t => z.val) e).symm).elim
    · exact (noempty pK y.prop (congrArg (fun z : CircularCuts s t => z.val) e).symm).elim
    · exact (noempty pH x.prop (congrArg (fun z : CircularCuts s t => z.val) e)).elim
    · exact congrArg (fun z => Sum.inr (Sum.inl z))
        (Subtype.ext (congrArg (fun z : CircularCuts s t => z.val) e))
    · have E := congrArg (fun z : CircularCuts s t => z.val) e
      change x.val=y.val at E
      exact (Set.disjoint_left.1 dis x.prop (E.symm ▸ y.prop)).elim
    · exact (noempty pK x.prop (congrArg (fun z : CircularCuts s t => z.val) e)).elim
    · have E := congrArg (fun z : CircularCuts s t => z.val) e
      change x.val=y.val at E
      exact (Set.disjoint_left.1 dis y.prop (E ▸ x.prop)).elim
    · exact congrArg (fun z => Sum.inr (Sum.inr z))
        (Subtype.ext (congrArg (fun z : CircularCuts s t => z.val) e))
  letI : Fintype (CircularCuts s t) := by unfold CircularCuts; infer_instance
  have Hbound := Nat.card_le_card_of_injective f fi
  rw [Nat.card_sum,Nat.card_sum] at Hbound
  simpa [A,B,translationCount] using Hbound

end ReversalFormal.ExitObstructions
