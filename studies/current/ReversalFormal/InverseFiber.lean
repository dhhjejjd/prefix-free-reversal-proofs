import ReversalFormal.GeneralInverseSemantics

namespace ReversalFormal

section General
variable {A B : Type*} (f : A → B)

/-- A prescribed pullback is compatible precisely when it is constant on
each fibre of the forward state transformation. -/
def PullbackCompatible (X : Mask A) : Prop :=
  ∀ a b, f a=f b → X a=X b

private noncomputable def fillPullback (X : Mask A) (free : {b : B // b∉Set.range f} → Bool) :
    Mask B := by
  classical
  exact fun b => if h : ∃ a, f a=b then X (Classical.choose h) else free ⟨b,h⟩

private theorem fillPullback_apply (X : Mask A) (C : PullbackCompatible f X)
    (free : {b : B // b∉Set.range f} → Bool) (a : A) :
    fillPullback f X free (f a)=X a := by
  classical
  unfold fillPullback
  have H : ∃ a', f a'=f a := ⟨a,rfl⟩
  rw [dif_pos H]
  exact C _ _ (Classical.choose_spec H)

theorem pullback_exists_iff (X : Mask A) :
    (∃ Y : Mask B, ∀ a, Y (f a)=X a) ↔ PullbackCompatible f X := by
  constructor
  · rintro ⟨Y,E⟩ a b eq
    rw [←E a,←E b,eq]
  · intro C
    exact ⟨fillPullback f X (fun _ => false),fillPullback_apply f X C _⟩

/-- Every compatible inverse fibre is a Boolean cube indexed by unread
states. This description holds for every transition word, not only letters. -/
noncomputable def pullbackFiberEquiv (X : Mask A) (C : PullbackCompatible f X) :
    {Y : Mask B // ∀ a, Y (f a)=X a} ≃ ({b : B // b∉Set.range f} → Bool) where
  toFun Y b := Y.val b.val
  invFun free := ⟨fillPullback f X free,fillPullback_apply f X C free⟩
  left_inv Y := by
    classical
    apply Subtype.ext
    funext b
    by_cases m : b∈Set.range f
    · obtain ⟨a,rfl⟩ := m
      change fillPullback f X (fun b => Y.val b.val) (f a)=Y.val (f a)
      exact (fillPullback_apply f X C _ a).trans (Y.prop a).symm
    · change fillPullback f X (fun b => Y.val b.val) b=Y.val b
      simp [fillPullback,show ¬∃ a, f a=b from m]
  right_inv free := by
    classical
    funext b
    change fillPullback f X free b.val=free b
    unfold fillPullback
    rw [dif_neg (show ¬∃ a, f a=b.val from b.prop)]

theorem pullbackFiber_card [Finite B] (X : Mask A) (C : PullbackCompatible f X) :
    Nat.card {Y : Mask B // ∀ a, Y (f a)=X a}=2^Nat.card {b : B // b∉Set.range f} := by
  classical
  rw [Nat.card_congr (pullbackFiberEquiv f X C),Nat.card_fun]
  simp

end General

/-- A word of the reversed DFA acts by pulling back along exactly one
original word transformation, with reversed order. -/
theorem inverse_word_fiber {Q : Type} [Finite Q] (D : DFA Q) (w : Word) (X : Mask Q)
    (C : PullbackCompatible (fun q => run D q w.reverse) X) :
    Nat.card {Y : Mask Q // play D Y w=X} =
      2^Nat.card {b : Q // b∉Set.range (fun q => run D q w.reverse)} := by
  let f := fun q => run D q w.reverse
  have E : {Y : Mask Q // play D Y w=X} ≃ {Y : Mask Q // ∀ q, Y (f q)=X q} :=
    ⟨fun Y => ⟨Y.val,fun q => (play_spec D Y.val w q).symm.trans (congrFun Y.prop q)⟩,
      fun Y => ⟨Y.val,funext (fun q => (play_spec D Y.val w q).trans (Y.prop q))⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr E,pullbackFiber_card f X C]

end ReversalFormal
