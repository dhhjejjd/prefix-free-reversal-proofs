import ReversalFormal.ExitPairShadow
import ReversalFormal.MergeObstructions

namespace ReversalFormal.CrossMergeShadow
open ExitObstructions ExitPairShadow

variable {Q : Type} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-- An arbitrary long zero subset avoiding every rotated pair cannot
occur if the short merger row's cycle is absent. The weight
hypothesis rules out the only two one-letter seed orbits. -/
theorem cross_avoiding_missing (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hm : D.step x.val (!a)=D.step y.val (!a))
    (X : Mask (F.CoreState D)) (heavy : 1<(occupied X).card)
    (ind : ∀ j : ℤ, X ((p^j) h)=true ∨ X ((p^j) x)=true)
    (short : ∀ j : ℤ, X ((p^j) y)=false) : ¬ F.CoreHit D X := by
  classical
  intro R
  obtain ⟨Y,j,hf,hz,e⟩ := ordinary_representation_for_heavy_hit D F a p hp h he R heavy
  obtain ⟨A,B⟩ := ordinary_gate_exit_and_merge D F a p (h:=h) (by simp [he]) hm j Y.val hf hz e
  rw [short _] at B
  rcases ind (-(j : ℤ)) with C|C
  · exact Bool.false_ne_true (A.symm.trans C)
  · exact Bool.false_ne_true (B.symm.trans C)

/-- One independent cube for the merger offset and a free cube outside
the two involved permutation cycles. -/
theorem crossing_bound (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x∈PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h)
    (hl : 3≤Nat.card (PairOrbits.Points p h)) :
    2^((Nat.card (PairOrbits.Points p h)+2)/3 +
      Nat.card {z // z∉PairOrbits.Points p h ∧ z∉PairOrbits.Points p y}) ≤ F.deficit D := by
  classical
  have ne : x≠y := fun H => hy (H ▸ hx)
  have xh := (merge_not_exit D F (!a) he ne hm).1
  obtain ⟨j,jx⟩ := hx
  change (p^j) h=x at jx
  let C := PairOrbits.Points p h
  let J := {z : F.CoreState D // z∉PairOrbits.Points p h ∧ z∉PairOrbits.Points p y}
  letI : Fintype C := Fintype.ofFinite _
  letI : Fintype J := Fintype.ofFinite _
  let q : Equiv.Perm C := (p^j).subtypePerm (fun z=>PairOrbits.points_shift_iff p h z j)
  have qval (z : C) : (q z).val=(p^j) z.val := rfl
  have qmove (z : C) : q z≠z := by
    intro H
    obtain ⟨i,E⟩ := z.prop
    have V := congrArg Subtype.val H
    change (p^j) z.val=z.val at V
    rw [←E,Equiv.Perm.zpow_apply_comm,jx] at V
    exact xh ((p^i).injective V)
  obtain ⟨U,uc,ind⟩ := large_free_set q
  have lcard : Fintype.card C=Nat.card (PairOrbits.Points p h) := by rw [Nat.card_eq_fintype_card]
  let I := U.powerset ×ˢ (Finset.univ : Finset J).powerset
  let A (S : Finset C) (T : Finset J) : Mask (F.CoreState D) :=
    fromOccupied (((Finset.univ : Finset C) \ S).map
      ⟨Subtype.val,Subtype.val_injective⟩ ∪ T.map ⟨Subtype.val,Subtype.val_injective⟩)
  have long_mem (S : Finset C) (T : Finset J) (z : C) :
      A S T z.val=true ↔ z∉S := by
    rw [←mem_occupied,occupied_fromOccupied]
    simp only [Finset.mem_union,Finset.mem_map,Finset.mem_sdiff,Finset.mem_univ,true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨w,wh,E⟩|⟨w,_,E⟩)
      · exact (Subtype.ext E : w=z) ▸ wh
      · exact False.elim (w.prop.1 (E.symm ▸ z.prop))
    · intro X
      exact Or.inl ⟨z,X,rfl⟩
  have outer_mem (S : Finset C) (T : Finset J) (z : J) :
      A S T z.val=true ↔ z∈T := by
    rw [←mem_occupied,occupied_fromOccupied]
    simp only [Finset.mem_union,Finset.mem_map,Finset.mem_sdiff,Finset.mem_univ,true_and,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro (⟨w,_,E⟩|⟨w,wh,E⟩)
      · exact False.elim (z.prop.1 (E ▸ w.prop))
      · exact (Subtype.ext E : w=z) ▸ wh
    · intro X
      exact Or.inr ⟨z,X,rfl⟩
  have low (S : Finset C) (HS : S⊆U) : 2*S.card≤Fintype.card C := by
    have dis : Disjoint S (S.image q) := by
      apply Finset.disjoint_left.mpr
      intro w ws wi
      obtain ⟨z,zs,rfl⟩ := Finset.mem_image.mp wi
      exact ind z (qmove z) ⟨HS zs,HS ws⟩
    have H := Finset.card_le_univ (S ∪ S.image q)
    rwa [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective S q.injective,
      ← two_mul] at H
  have out (S : Finset C) (T : Finset J) (HS : S⊆U) :
      ¬ F.CoreHit D (A S T) := by
    apply cross_avoiding_missing D F a p hp h x y he hm
    · rw [occupied_fromOccupied]
      have B := Finset.card_le_card (Finset.subset_union_left :
        ((Finset.univ : Finset C) \ S).map
          ⟨Subtype.val,Subtype.val_injective⟩ ⊆ _ ∪ T.map ⟨Subtype.val,Subtype.val_injective⟩)
      rw [Finset.card_map,Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ] at B
      have k := low S HS
      have hC : 3≤Fintype.card C := lcard.symm ▸ hl
      change Fintype.card C-S.card ≤ _ at B
      omega
    · intro i
      let z : C := ⟨(p^i) h,⟨i,rfl⟩⟩
      have e : (q z).val=(p^i) x := by rw [qval,show z.val=(p^i) h from rfl,Equiv.Perm.zpow_apply_comm,jx]
      by_cases H : z∈S
      · right
        rw [←e,long_mem]
        exact fun W=>ind z (qmove z) ⟨HS H,HS W⟩
      · left
        exact (long_mem _ _ _).mpr H
    · intro i
      have notC : (p^i) y∉C := fun B=>hy ((PairOrbits.points_shift_iff p h y i).mp B)
      have yesY : (p^i) y∈PairOrbits.Points p y := ⟨i,rfl⟩
      rw [←Bool.not_eq_true,←mem_occupied,occupied_fromOccupied]
      intro E
      rcases Finset.mem_union.mp E with E|E
      · obtain ⟨z,_,h⟩ := Finset.mem_map.mp E
        exact notC (h ▸ z.prop)
      · obtain ⟨z,_,h⟩ := Finset.mem_map.mp E
        change z.val=(p^i) y at h
        exact z.prop.2 (h.symm ▸ yesY)
  let f (Z : ↥I) : F.Missing D :=
    ⟨A Z.val.1 Z.val.2,out _ _ (Finset.mem_powerset.mp (Finset.mem_product.mp Z.prop).1)⟩
  have inj : Function.Injective f := by
    intro Z W E
    have E' : A Z.val.1 Z.val.2=A W.val.1 W.val.2 := congrArg Subtype.val E
    apply Subtype.ext
    apply Prod.ext
    · ext z
      have E'' := long_mem Z.val.1 Z.val.2 z
      rw [E'] at E''
      simpa only [not_not] using not_congr (E''.symm.trans (long_mem W.val.1 W.val.2 z))
    · ext z
      have E'' := outer_mem Z.val.1 Z.val.2 z
      rw [E'] at E''
      exact E''.symm.trans (outer_mem W.val.1 W.val.2 z)
  have b := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at b
  change I.card ≤ F.deficit D at b
  dsimp [I] at b
  rw [Finset.card_product,Finset.card_powerset,Finset.card_powerset,Finset.card_univ,
    ←Nat.card_eq_fintype_card,←pow_add] at b
  change 2^((Nat.card (PairOrbits.Points p h)+2)/3+Nat.card J)≤F.deficit D
  exact (Nat.pow_le_pow_right (by decide : 0<2) (by omega)).trans b

/-- In the quarter-exponent window every merge remains on one side
of the cut defined by the unique exit cycle. -/
theorem no_cross_in_exponential_window (acc : accessible D)
    (hk : 4≤Nat.card (F.CoreState D))
    (hd : F.deficit D < 2^(Nat.card (F.CoreState D)/4)) :
    ∃ (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D),
      (∀ x,(p x).val=D.step x.val a) ∧
      D.step h.val (!a)=F.acceptState ∧ exits D F (!a)={h} ∧
      2^Nat.card {x // x∉PairOrbits.Points p h}≤F.deficit D ∧
      ∀ x y : F.CoreState D, D.step x.val (!a)=D.step y.val (!a) →
        (x∈PairOrbits.Points p h ↔ y∈PairOrbits.Points p h) := by
  classical
  let k := Nat.card (F.CoreState D)
  have H : F.deficit D<2^((k+2)/3-1) :=
    hd.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : k/4≤(k+2)/3-1))
  obtain ⟨a,p,h,A,J,E,lmin,B,sum⟩ := long_exit_below_exponential D F acc hk H
  let L := Nat.card (PairOrbits.Points p h)
  let r := Nat.card {x // x∉PairOrbits.Points p h}
  change L+r=k at sum
  have small : r<k/4 := by
    by_contra H
    exact (not_le_of_gt hd)
      ((Nat.pow_le_pow_right (by decide : 0<2) (by omega : k/4≤r)).trans B)
  have L3 : 3≤L := by omega
  have exp : k/4≤(L+2)/3 := by omega
  refine ⟨a,p,h,A,J,E,B,?_⟩
  have rule (x y : F.CoreState D) (M : D.step x.val (!a)=D.step y.val (!a))
      (X : x∈PairOrbits.Points p h) : y∈PairOrbits.Points p h := by
    by_contra Y
    have U := crossing_bound D F a p A h x y E M X Y L3
    exact (not_le_of_gt hd) ((Nat.pow_le_pow_right (by decide : 0<2)
      (exp.trans (Nat.le_add_right _ _))).trans U)
  exact fun x y M => ⟨rule x y M,rule y x M.symm⟩

/-- The size and deficit are the actual Myhill–Nerode counts. -/
theorem residual_no_cross (acc : accessible D) (sep : separation D)
    (pf : prefixFree (accepts D)) (nonempty : ∃ w, accepts D w = true)
    (size : 6≤Nat.card (Residuals (accepts D)))
    (budget : 1 + 2^(Nat.card (Residuals (accepts D))-2) -
      Nat.card (Residuals (reverseLang (accepts D))) <
        2^((Nat.card (Residuals (accepts D))-2)/4)) :
    let F := prefixNormalForm D acc sep pf nonempty
    ∃ (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D),
      (∀ x,(p x).val=D.step x.val a) ∧
      D.step h.val (!a)=F.acceptState ∧ exits D F (!a)={h} ∧
      2^Nat.card {x // x∉PairOrbits.Points p h}≤
        1 + 2^(Nat.card (Residuals (accepts D))-2) -
          Nat.card (Residuals (reverseLang (accepts D))) ∧
      ∀ x y : F.CoreState D, D.step x.val (!a)=D.step y.val (!a) →
        (x∈PairOrbits.Points p h ↔ y∈PairOrbits.Points p h) := by
  let J := prefixNormalForm D acc sep pf nonempty
  let eq := originalEquiv D acc sep
  have K := Nat.card_congr (Equiv.mk eq.toFun eq.invFun eq.left_inv eq.right_inv)
  rw [←K] at budget size
  have R := J.residual_add_deficit D acc
  have C := J.card_core D
  have M : 1 + 2^(Nat.card Q-2) - Nat.card (Residuals (reverseLang (accepts D))) =
      J.deficit D := by omega
  rw [M,←C] at budget
  rw [←K,M]
  exact no_cross_in_exponential_window D J acc (by omega) budget

#print axioms cross_avoiding_missing
#print axioms crossing_bound
#print axioms residual_no_cross
end ReversalFormal.CrossMergeShadow
