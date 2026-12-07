import ReversalFormal.BlockProfileReversal

namespace ReversalFormal.AlphabetReversal

variable {I A : Type*} {B : I → Type*} [∀ i, Fintype (B i)] [Fintype I]

noncomputable def fiberWeight (D : Machine (Σ i, B i) A) (a : A) (i : I) (v : Σ i, B i) :=
  Nat.card {x : B i // D.step ⟨i,x⟩ a = v}

/-- Each selected destination contributes its entire fibre in the source
block. Empty fibres are included (with weight zero). -/
noncomputable def weightedPullback (D : Machine (Σ i, B i) A) (a : A)
    (X : Mask (Σ i, B i)) (i : I) : Nat :=
  ∑ v : Σ i, B i, if X v = true then fiberWeight D a i v else 0

private def splitFiber (D : Machine (Σ i, B i) A) (a : A)
    (X : Mask (Σ i, B i)) (i : I) :
    {x : B i // X (D.step ⟨i,x⟩ a) = true} ≃
    Σ v : Σ i, B i, {x : B i // D.step ⟨i,x⟩ a = v ∧ X v = true} where
  toFun x := ⟨D.step ⟨i,x.val⟩ a,⟨x.val,rfl,x.prop⟩⟩
  invFun y := ⟨y.2.val,y.2.prop.1.symm ▸ y.2.prop.2⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨v,⟨x,h,hx⟩⟩
    subst v
    rfl

theorem weightedPullback_spec (D : Machine (Σ i, B i) A) (a : A)
    (X : Mask (Σ i, B i)) (i : I) :
    (blockProfile (pre D a X) i).val = weightedPullback D a X i := by
  classical
  change (support (fun x : B i => X (D.step ⟨i,x⟩ a))).card = _
  rw [support_card,Nat.card_congr (splitFiber D a X i),Nat.card_sigma,weightedPullback]
  apply Finset.sum_congr rfl
  intro v _
  by_cases h : X v = true
  · rw [if_pos h,fiberWeight]
    exact Nat.card_congr (Equiv.subtypeEquivRight (fun x => and_iff_left h))
  · rw [if_neg h]
    haveI : IsEmpty {x : B i // D.step ⟨i,x⟩ a = v ∧ X v = true} :=
      ⟨fun x => h x.prop.2⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem block_edge_weighted (D : Machine (Σ i, B i) A) (p r : BlockShape B) :
    ProfileEdge D blockProfile p r ↔
    ∃ a X, blockProfile X = p ∧ ∀ i, weightedPullback D a X i = (r i).val := by
  constructor
  · rintro ⟨a,X,hp,hr⟩
    exact ⟨a,X,hp,fun i => (weightedPullback_spec D a X i).symm.trans
      (congrArg Fin.val (congrFun hr i))⟩
  · rintro ⟨a,X,hp,hr⟩
    exact ⟨a,X,hp,funext (fun i => Fin.ext ((weightedPullback_spec D a X i).trans (hr i)))⟩

section Bridge
variable {Q : Type*}

/-- The arbitrary-alphabet semantics specialize literally to the prior
binary semantics. In particular there is no change in what is counted. -/
def liftBinary (D : ReversalFormal.DFA Q) : Machine Q Bool :=
  ⟨D.start,D.step,D.final⟩

@[simp] theorem liftBinary_run (D : ReversalFormal.DFA Q) (q : Q) (w : List Bool) :
    run (liftBinary D) q w = ReversalFormal.run D q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (D.step q a)

theorem liftBinary_accessible (D : ReversalFormal.DFA Q) :
    Accessible (liftBinary D) ↔ ReversalFormal.accessible D := by
  unfold Accessible ReversalFormal.accessible
  change (∀ q, ∃ w, run (liftBinary D) D.start w = q) ↔ _
  simp only [liftBinary_run]

theorem liftBinary_hit (D : ReversalFormal.DFA Q) (X : Mask Q) :
    Hit (liftBinary D) X ↔ ∃ w, ReversalFormal.play D D.final w = X := by
  have E (w : List Bool) : applyWord (liftBinary D) w D.final =
      ReversalFormal.play D D.final w.reverse := by
    funext q
    simp [applyWord,ReversalFormal.play_spec]
  constructor
  · rintro ⟨w,W⟩
    exact ⟨w.reverse,(E w).symm.trans W⟩
  · rintro ⟨w,W⟩
    exact ⟨w.reverse,(E w.reverse).trans (by simpa using W)⟩

def liftBinary_residual (D : ReversalFormal.DFA Q) :
    Residual (liftBinary D) ≃ Residuals (reverseLang (accepts D)) := by
  unfold Residual Residuals
  refine Equiv.subtypeEquivRight (fun L => ?_)
  have E (w : Word) : (fun v => reverseLanguage (liftBinary D) (w ++ v)) =
      derivative (reverseLang (accepts D)) w := by
    funext v
    change D.final (run (liftBinary D) D.start ((w ++ v).reverse)) =
      D.final (ReversalFormal.run D D.start ((w ++ v).reverse))
    rw [liftBinary_run]
  simp only [E]

end Bridge
end ReversalFormal.AlphabetReversal
