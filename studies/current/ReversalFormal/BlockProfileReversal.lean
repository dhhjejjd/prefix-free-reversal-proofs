import ReversalFormal.AlphabetReversal
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

namespace ReversalFormal.AlphabetReversal

section Local
variable {B : Type*}

noncomputable def support [Fintype B] (X : Mask B) : Finset B :=
  Finset.univ.filter (fun b => X b = true)

@[simp] theorem mem_support [Fintype B] (X : Mask B) (b : B) :
    b ∈ support X ↔ X b = true := by simp [support]

noncomputable def supportEquiv [Fintype B] : Mask B ≃ Finset B where
  toFun := support
  invFun s := by classical exact fun b => decide (b ∈ s)
  left_inv X := by
    classical
    funext b
    simp
  right_inv s := by
    classical
    ext b
    simp

theorem support_card [Fintype B] (X : Mask B) :
    (support X).card = Nat.card {b // X b = true} := by
  have E : (support X : Type _) ≃ {b // X b = true} :=
    Equiv.subtypeEquivRight (mem_support X)
  rw [←Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe]

noncomputable def weight [Fintype B] (X : Mask B) :
    Fin (Fintype.card B + 1) :=
  ⟨(support X).card,Nat.lt_succ_of_le ((support X).card_le_univ)⟩

/-- Equal weights are sufficient for an actual permutation, not just an
injective map on the occupied points. -/
theorem equal_weight_permutation [Fintype B] (X Y : Mask B)
    (H : weight X = weight Y) : ∃ e : B ≃ B, ∀ b, X (e b) = Y b := by
  classical
  have hT : Nat.card {b // Y b = true} = Nat.card {b // X b = true} := by
    rw [←support_card,←support_card]
    exact congrArg Fin.val H.symm
  have compl (Z : Mask B) :
      Nat.card {b // Z b = true} + Nat.card {b // ¬ Z b = true} = Nat.card B := by
    rw [←Nat.card_sum,Nat.card_congr (Equiv.sumCompl (fun b => Z b = true))]
  have hF : Nat.card {b // ¬ Y b = true} = Nat.card {b // ¬ X b = true} := by
    have h₁ := compl X
    have h₂ := compl Y
    omega
  let et : {b // Y b = true} ≃ {b // X b = true} := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hT)
  let ef : {b // ¬ Y b = true} ≃ {b // ¬ X b = true} := Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using hF)
  let E := (Equiv.sumCompl (fun b => Y b = true)).symm.trans
    ((Equiv.sumCongr et ef).trans (Equiv.sumCompl (fun b => X b = true)))
  have good (z : {b // Y b = true} ⊕ {b // ¬ Y b = true}) :
      X (E (Equiv.sumCompl (fun b => Y b = true) z)) =
        Y (Equiv.sumCompl (fun b => Y b = true) z) := by
    have h : E (Equiv.sumCompl (fun b => Y b = true) z) =
        (Equiv.sumCompl (fun b => X b = true)) ((Equiv.sumCongr et ef) z) := by simp [E]
    rw [h]
    cases z with
    | inl t => exact (et t).prop.trans t.prop.symm
    | inr f =>
      have e1 : X (ef f).val = false := Bool.eq_false_iff.mpr (ef f).prop
      have e2 : Y f.val = false := Bool.eq_false_iff.mpr f.prop
      exact e1.trans e2.symm
  exact ⟨E,fun b => by simpa using good ((Equiv.sumCompl (fun b => Y b = true)).symm b)⟩

noncomputable def weightFiberEquiv [Fintype B] (k : Fin (Fintype.card B + 1)) :
    {X : Mask B // weight X = k} ≃ {s : Finset B // s.card = k.val} := by
  classical
  exact Equiv.subtypeEquiv supportEquiv (fun X => ⟨fun h => congrArg Fin.val h,fun h => Fin.ext h⟩)

theorem weightFiber_card [Fintype B] (k : Fin (Fintype.card B + 1)) :
    Nat.card {X : Mask B // weight X = k} = (Fintype.card B).choose k.val := by
  classical
  rw [Nat.card_congr (weightFiberEquiv k),Nat.card_eq_fintype_card,Fintype.card_finset_len]

end Local

section Blocks

variable {I A : Type*} {B : I → Type*} [∀ i, Fintype (B i)]

abbrev BlockShape (B : I → Type*) [∀ i, Fintype (B i)] :=
  ∀ i, Fin (Fintype.card (B i) + 1)

noncomputable def blockProfile (X : Mask (Σ i, B i)) : BlockShape B :=
  fun i => weight (fun x => X ⟨i,x⟩)

/-- Each independently chosen tuple of in-block permutations has a word.
Letters not belonging to those words may mix blocks arbitrarily. -/
def HasBlockSymmetry (D : Machine (Σ i, B i) A) : Prop :=
  ∀ e : ∀ i, B i ≃ B i, ∃ w, ∀ i x, run D ⟨i,x⟩ w = ⟨i,e i x⟩

theorem block_saturates (D : Machine (Σ i, B i) A) (H : HasBlockSymmetry D) :
    Saturates D blockProfile := by
  intro X Y E
  have h i := equal_weight_permutation (fun x => X ⟨i,x⟩) (fun x => Y ⟨i,x⟩) (congrFun E i)
  choose e hE using h
  obtain ⟨w,W⟩ := H e
  let f : (Σ i, B i) ≃ (Σ i, B i) := Equiv.sigmaCongrRight e
  have F : (fun q => run D q w) = f := by
    funext q
    obtain ⟨i,x⟩ := q
    exact W i x
  refine ⟨w,?_ ,?_⟩
  · unfold PermutationWord
    rw [F]
    exact f.bijective
  · funext q
    obtain ⟨i,x⟩ := q
    change X (run D ⟨i,x⟩ w) = Y ⟨i,x⟩
    rw [W]
    exact hE i x

noncomputable def blockFiberEquiv (p : BlockShape B) :
    {X : Mask (Σ i, B i) // blockProfile X = p} ≃
      (∀ i, {X : Mask (B i) // weight X = p i}) where
  toFun X i := ⟨fun b => X.val ⟨i,b⟩,congrFun X.prop i⟩
  invFun Y := ⟨fun q => (Y q.1).val q.2,funext (fun i => (Y i).prop)⟩
  left_inv _X := rfl
  right_inv _Y := rfl

theorem blockFiber_card [Fintype I] (p : BlockShape B) :
    Nat.card {X : Mask (Σ i, B i) // blockProfile X = p} =
      ∏ i, (Fintype.card (B i)).choose (p i).val := by
  rw [Nat.card_congr (blockFiberEquiv p),Nat.card_pi]
  exact Finset.prod_congr rfl fun i _ => weightFiber_card (p i)

/-- Decompose actual residuals into their reachable profiles and their masks.
All masks on a reached layer occur, so multiplicities are not estimates. -/
noncomputable def blockResidualLayers (D : Machine (Σ i, B i) A)
    (acc : Accessible D) (H : HasBlockSymmetry D) :
    Residual D ≃ Σ p : {p : BlockShape B // ProfileHit D blockProfile p},
      {X : Mask (Σ i, B i) // blockProfile X = p.val} :=
  (profileResidualEquiv D acc _ (block_saturates D H)).trans
    ⟨fun X => ⟨⟨blockProfile X.val,X.prop⟩,⟨X.val,rfl⟩⟩,
      fun p => ⟨p.2.val,p.2.prop.symm ▸ p.1.prop⟩,
      fun _ => rfl, by rintro ⟨⟨p,hp⟩,⟨X,hX⟩⟩; cases hX; rfl⟩

theorem block_reversal_count [Fintype I] (D : Machine (Σ i, B i) A)
    (acc : Accessible D) (H : HasBlockSymmetry D) :
    let : Fintype {p : BlockShape B // ProfileHit D blockProfile p} := Fintype.ofFinite _
    Nat.card (Residual D) =
      ∑ p : {p : BlockShape B // ProfileHit D blockProfile p},
        ∏ i, (Fintype.card (B i)).choose (p.val i).val := by
  classical
  letI : Fintype {p : BlockShape B // ProfileHit D blockProfile p} := Fintype.ofFinite _
  rw [Nat.card_congr (blockResidualLayers D acc H),Nat.card_sigma]
  exact Finset.sum_congr rfl fun p _ => blockFiber_card p.val

end Blocks
end ReversalFormal.AlphabetReversal
