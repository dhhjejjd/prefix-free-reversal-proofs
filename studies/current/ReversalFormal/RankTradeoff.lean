import ReversalFormal.SpectrumRankSharp
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ReversalFormal.AlphabetReversal
open scoped BigOperators

variable {Q A : Type*}

abbrev Img (D : Machine Q A) (a : A) := Set.range (fun q => D.step q a)

theorem alphabet_source_capacity [Fintype Q] [Fintype A]
    (D : Machine Q A) (H : Accessible D) :
    Nat.card Q≤1+∑ a : A, Nat.card (Img D a) := by
  classical
  let f : Unit ⊕ (Σ a, Img D a) → Q
    | .inl _ => D.start
    | .inr ⟨_,x⟩ => x.val
  have I : Function.Surjective f := by
    intro q
    obtain ⟨w,W⟩ := H q
    cases w using List.reverseRecOn with
    | nil => exact ⟨.inl (),W⟩
    | append_singleton w a =>
      rw [run_append] at W
      exact ⟨.inr ⟨a,⟨q,⟨run D D.start w,W⟩⟩⟩,rfl⟩
  letI (a : A) : Fintype (Img D a) := Fintype.ofFinite _
  have K := Nat.card_le_card_of_surjective f I
  rwa [Nat.card_sum,Nat.card_sigma,show Nat.card Unit=1 by simp] at K

def Nonuniform (X : Mask Q) := X≠(fun _ => false) ∧ X≠(fun _ => true)

abbrev NonuniformKernel (f : Q → Q) :=
  {X : Mask Q // PullbackCompatible f X ∧ Nonuniform X}

theorem nonuniform_kernel_count [Fintype Q] [Nonempty Q] (f : Q → Q) :
    Nat.card (NonuniformKernel f)=2^Nat.card (Set.range f)-2 := by
  classical
  let U := {X : Mask Q // PullbackCompatible f X}
  let g : Bool ⊕ NonuniformKernel f → U
    | .inl b => ⟨fun _ => b,fun _ _ _ => rfl⟩
    | .inr x => ⟨x.val,x.prop.1⟩
  have I : Function.Injective g := by
    rintro (x|x) (y|y) E
    · have e := congrFun (congrArg (fun X : U => X.val) E) (Classical.arbitrary Q)
      exact congrArg Sum.inl e
    · cases x
      · exact (y.prop.2.1 (congrArg (fun X : U => X.val) E).symm).elim
      · exact (y.prop.2.2 (congrArg (fun X : U => X.val) E).symm).elim
    · cases y
      · exact (x.prop.2.1 (congrArg (fun X : U => X.val) E)).elim
      · exact (x.prop.2.2 (congrArg (fun X : U => X.val) E)).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun X : U => X.val) E))
  have S : Function.Surjective g := by
    rintro ⟨X,K⟩
    by_cases X0 : X=(fun _ => false)
    · exact ⟨.inl false,Subtype.ext X0.symm⟩
    by_cases X1 : X=(fun _ => true)
    · exact ⟨.inl true,Subtype.ext X1.symm⟩
    exact ⟨.inr ⟨X,K,X0,X1⟩,rfl⟩
  have C := Nat.card_congr (Equiv.ofBijective g ⟨I,S⟩)
  change Nat.card (Bool ⊕ NonuniformKernel f)=Nat.card {X : Mask Q // PullbackCompatible f X} at C
  rw [Nat.card_sum,kernelMask_count,show Nat.card Bool=2 by simp] at C
  omega

/-- Every non-seed, nonuniform mask is in one pullback cube, regardless
of the number of letters in its witnessing word. -/
theorem alphabet_reverse_capacity [Fintype Q] [Fintype A]
    (D : Machine Q A) (H : Accessible D) :
    Nat.card (Residual D)≤3+∑ a : A, (2^Nat.card (Img D a)-2) := by
  classical
  letI : Nonempty Q := ⟨D.start⟩
  let P (X : Mask Q) := X=D.final ∨ (∃ b : Bool, X=fun _ => b) ∨
    ∃ a, PullbackCompatible (fun q => D.step q a) X ∧ Nonuniform X
  have E (Y : {X // Hit D X}) : P Y.val := by
    by_cases Z : Y.val=D.final
    · exact Or.inl Z
    by_cases U : ∃ b : Bool, Y.val=fun _ => b
    · exact Or.inr (Or.inl U)
    obtain ⟨w,W⟩ := Y.prop
    cases w with
    | nil => exact (Z W.symm).elim
    | cons a w =>
      refine Or.inr (Or.inr ⟨a,?_,fun X => U ⟨false,X⟩,fun X => U ⟨true,X⟩⟩)
      intro x y S
      rw [←W]
      exact congrArg (applyWord D w D.final) S
  let src : {X // Hit D X} → {X // P X} := fun x => ⟨x.val,E x⟩
  have I : Function.Injective src := fun _ _ h =>
    Subtype.ext (congrArg (fun x : {X // P X} => x.val) h)
  let g : Unit ⊕ (Bool ⊕ (Σ a, NonuniformKernel (fun q => D.step q a))) → {X // P X}
    | .inl () => ⟨D.final,Or.inl rfl⟩
    | .inr (.inl b) => ⟨fun _ => b,Or.inr (Or.inl ⟨b,rfl⟩)⟩
    | .inr (.inr ⟨a,x⟩) => ⟨x.val,Or.inr (Or.inr ⟨a,x.prop⟩)⟩
  have S : Function.Surjective g := by
    rintro ⟨x,h⟩
    rcases h with e|⟨b,e⟩|⟨a,e⟩
    · exact ⟨.inl (),Subtype.ext e.symm⟩
    · exact ⟨.inr (.inl b),Subtype.ext e.symm⟩
    · exact ⟨.inr (.inr ⟨a,⟨x,e⟩⟩),rfl⟩
  letI (a : A) : Fintype (NonuniformKernel (fun q => D.step q a)) := Fintype.ofFinite _
  have B := (Nat.card_le_card_of_injective src I).trans (Nat.card_le_card_of_surjective g S)
  rw [←Nat.card_congr (residualEquiv D H)]
  rw [Nat.card_sum,Nat.card_sum,Nat.card_sigma,show Nat.card Unit=1 by simp,
    show Nat.card Bool=2 by simp] at B
  simp only [nonuniform_kernel_count] at B
  change Nat.card {X // Hit D X} ≤ 1+(2+∑ a : A, (2^Nat.card (Img D a)-2)) at B
  exact B.trans_eq (by omega)

theorem uniform_rank_capacity [Fintype Q] [Fintype A]
    (D : Machine Q A) (H : Accessible D) (k : Nat) (B : ImageRankBound D k) :
    Nat.card Q≤1+Fintype.card A*k ∧
    Nat.card (Residual D)≤3+Fintype.card A*(2^k-2) := by
  classical
  constructor
  · apply (alphabet_source_capacity D H).trans
    have K : (∑ a : A, Nat.card (Img D a))≤∑ _ : A, k :=
      Finset.sum_le_sum (fun a _ => B a)
    simpa [nsmul_eq_mul] using Nat.add_le_add_left K 1
  · apply (alphabet_reverse_capacity D H).trans
    have K : (∑ a : A, (2^Nat.card (Img D a)-2))≤∑ _ : A, (2^k-2) :=
      Finset.sum_le_sum (fun a _ =>
        Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (B a)) _)
    simpa [nsmul_eq_mul] using Nat.add_le_add_left K 3

/-- The coordinates lost by retaining just one original next state are
at most the coordinates outside two distinct reverse images. -/
theorem two_columns_bound [Fintype Q] (D : Machine Q A) (J : Separates D)
    (a : A) (x y : {X // Hit D X}) (N : x≠y)
    (X : x∈Set.range (fun t => (reversedMachine D).step t a))
    (Y : y∈Set.range (fun t => (reversedMachine D).step t a)) :
    Nat.card Q≤Nat.card (Img D a) * 2^(Nat.card {X // Hit D X}-2) := by
  classical
  let T := {z : {X // Hit D X} // z≠x ∧ z≠y}
  let f (q : Q) : Img D a × Mask T :=
    (⟨D.step q a,⟨q,rfl⟩⟩,fun z => rowEvaluation D q z.val)
  have I : Function.Injective f := by
    intro q r E
    have V : D.step q a=D.step r a := congrArg (fun z : Img D a × Mask T => z.1.val) E
    apply rowEvaluation_inj D J
    funext z
    have regular (z : {X // Hit D X}) (Z : z∈Set.range (fun t => (reversedMachine D).step t a)) :
        rowEvaluation D q z=rowEvaluation D r z := by
      obtain ⟨u,W⟩ := Z
      rw [←W,←rowEvaluation_intertwines,←rowEvaluation_intertwines,V]
    by_cases A : z=x
    · exact A.symm ▸ regular x X
    · by_cases B : z=y
      · exact B.symm ▸ regular y Y
      · exact congrFun (congrArg (fun z : Img D a × Mask T => z.2) E) ⟨z,A,B⟩
  have cardT : Nat.card T=Nat.card {X // Hit D X}-2 := by
    letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Mask Q // Hit D X})
    have C := Fintype.card_subtype_compl (p:=fun z : {X // Hit D X} => z=x ∨ z=y)
    have Dxy : Fintype.card {z : {X // Hit D X} // z=x ∨ z=y}=2 := by
      let p : Bool → {z : {X // Hit D X} // z=x ∨ z=y}
        | false => ⟨x,Or.inl rfl⟩
        | true => ⟨y,Or.inr rfl⟩
      have bi : Function.Bijective p := by
        constructor
        · intro u v h
          cases u <;> cases v
          · rfl
          · exact (N (congrArg (fun z : {w : {X // Hit D X} // w=x ∨ w=y} => z.val) h)).elim
          · exact (N (congrArg (fun z : {w : {X // Hit D X} // w=x ∨ w=y} => z.val) h).symm).elim
          · rfl
        · rintro ⟨z,H⟩
          rcases H with rfl|rfl
          · exact ⟨false,rfl⟩
          · exact ⟨true,rfl⟩
      rw [←Fintype.card_congr (Equiv.ofBijective p bi),Fintype.card_bool]
    have e : T ≃ {z : {X // Hit D X} // ¬ (z=x ∨ z=y)} :=
      Equiv.subtypeEquivRight (fun z => not_or.symm)
    rw [Dxy] at C
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,C]
  have K := Nat.card_le_card_of_injective f I
  rwa [Nat.card_prod,Nat.card_fun,cardT,show Nat.card Bool=2 by simp] at K

theorem density_rank_bound {n r k : Nat} (H : HasBoundedRankPair n r k) (N : 4≤n) :
    n≤k*2^(r-2) := by
  classical
  obtain ⟨Q,A,u,v,D,H,J,M,R,K⟩ := H
  letI : Fintype Q := u
  letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Mask Q // Hit D X})
  let S := reversedMachine D
  have W : ¬∀ a, ∃ q, ∀ x, S.step x a=q := by
    intro E
    have C := constant_letters_reverse_bound S (reversedMachine_accessible D) E
    rw [Nat.card_congr (doubleReverseResidual D),←Nat.card_congr (sourceResidualEquiv D H J),M] at C
    omega
  push Not at W
  obtain ⟨a,E⟩ := W
  obtain ⟨z,Z⟩ := E (S.step S.start a)
  have B := two_columns_bound D J a (S.step z a) (S.step S.start a) Z ⟨z,rfl⟩ ⟨S.start,rfl⟩
  rw [M,Nat.card_congr (residualEquiv D H),R] at B
  exact B.trans (Nat.mul_le_mul_right _ (K a))

end ReversalFormal.AlphabetReversal
