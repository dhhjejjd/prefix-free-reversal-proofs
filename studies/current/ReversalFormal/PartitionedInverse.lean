import ReversalFormal.InverseFiber

namespace ReversalFormal

abbrev OutsideEmbedding {A B : Type*} (e : A ↪ B) := {x : B // x∉Set.range e}

noncomputable def partitionByEmbedding {A B : Type*} (e : A ↪ B) :
    A ⊕ OutsideEmbedding e ≃ B := by
  classical
  let f : A ⊕ OutsideEmbedding e → B := Sum.elim e Subtype.val
  have I : Function.Injective f := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (e.injective eq)
    · exact (b.prop ⟨a,eq⟩).elim
    · exact (a.prop ⟨b,eq.symm⟩).elim
    · exact congrArg Sum.inr (Subtype.ext eq)
  have S : Function.Surjective f := by
    intro x
    by_cases H : x∈Set.range e
    · obtain ⟨a,E⟩ := H
      exact ⟨.inl a,E⟩
    · exact ⟨.inr ⟨x,H⟩,rfl⟩
  exact Equiv.ofBijective f ⟨I,S⟩

/-- Extend a prescribed inside mask and pull back the outside bits
through a bijection. Independent of alphabets or DFA acceptance. -/
noncomputable def liftPartitionMask {A B : Type*} (e : A ↪ B) (q : Equiv.Perm (OutsideEmbedding e))
    (T : Mask B) (X : Mask A) : Mask B :=
  fun x => match (partitionByEmbedding e).symm x with
    | .inl x => X x
    | .inr x => T (q.symm x).val

theorem liftPartition_inside {A B : Type*} (e : A ↪ B) (q : Equiv.Perm (OutsideEmbedding e))
    (T : Mask B) (X : Mask A) (a : A) :
    liftPartitionMask e q T X (e a)=X a := by
  have E : (partitionByEmbedding e) (Sum.inl a)=e a := rfl
  rw [←E,liftPartitionMask,Equiv.symm_apply_apply]

theorem liftPartition_outside {A B : Type*} (e : A ↪ B) (q : Equiv.Perm (OutsideEmbedding e))
    (T : Mask B) (X : Mask A) (a : OutsideEmbedding e) :
    liftPartitionMask e q T X (q a).val=T a.val := by
  have E : (partitionByEmbedding e) (Sum.inr (q a))=(q a).val := rfl
  rw [←E,liftPartitionMask,Equiv.symm_apply_apply]
  change T (q.symm (q a)).val=T a.val
  rw [q.symm_apply_apply]

/-- This implication is not mere forward intertwining: it constructs the
full predecessor of a *given* target with the compatible inside projection. -/
theorem liftPartition_pullback {A B : Type*} (e : A ↪ B)
    (u : A → A) (v : B → B) (q : Equiv.Perm (OutsideEmbedding e))
    (inside : ∀ a, v (e a)=e (u a))
    (outside : ∀ a : OutsideEmbedding e, v a.val=(q a).val)
    (T : Mask B) (X : Mask A) (C : ∀ a, X (u a)=T (e a)) :
    ∀ x, liftPartitionMask e q T X (v x)=T x := by
  intro x
  obtain ⟨a,rfl⟩ := (partitionByEmbedding e).surjective x
  cases a with
  | inl a =>
    change liftPartitionMask e q T X (v (e a))=T (e a)
    rw [inside,liftPartition_inside,C]
  | inr a =>
    change liftPartitionMask e q T X (v a.val)=T a.val
    rw [outside,liftPartition_outside]

theorem liftPartition_unique {A B : Type*} (e : A ↪ B) (q : Equiv.Perm (OutsideEmbedding e))
    (T Y : Mask B) (X : Mask A)
    (a : ∀ x, Y (e x)=X x) (b : ∀ x : OutsideEmbedding e, Y (q x).val=T x.val) :
    Y=liftPartitionMask e q T X := by
  funext x
  obtain ⟨z,rfl⟩ := (partitionByEmbedding e).surjective x
  cases z with
  | inl z => exact (a z).trans (liftPartition_inside e q T X z).symm
  | inr z =>
    change Y z.val=liftPartitionMask e q T X z.val
    simpa only [q.apply_symm_apply] using
      (b (q.symm z)).trans (liftPartition_outside e q T X (q.symm z)).symm


open scoped BigOperators

/-- A permutation lift preserves the outside total of any fixed cost of
a bit. No accessibility of the full predecessor is assumed here. -/
theorem outside_cost_conserves {A B : Type*} (e : A ↪ B) (q : Equiv.Perm (OutsideEmbedding e))
    [Fintype (OutsideEmbedding e)] (T Y : Mask B) (cost : Bool → Nat)
    (H : ∀ x, Y (q x).val=T x.val) :
    (∑ x : OutsideEmbedding e, cost (Y x.val))=
      ∑ x : OutsideEmbedding e, cost (T x.val) := by
  calc
    (∑ x : OutsideEmbedding e, cost (Y x.val)) =
      ∑ x : OutsideEmbedding e, cost (Y (q x).val) :=
      (Equiv.sum_comp q (fun x : OutsideEmbedding e => cost (Y x.val))).symm
    _ = _ := Finset.sum_congr rfl (fun x _ => congrArg cost (H x))

end ReversalFormal
