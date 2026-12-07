import ReversalFormal.ExactLetterRank

namespace ReversalFormal.AlphabetReversal
open scoped BigOperators

variable {Q A : Type*}

theorem all_masks_hit [Fintype Q] (D : Machine Q A) (H : Accessible D)
    (S : Nat.card (Residual D)=2^Nat.card Q) : ∀ X : Mask Q, Hit D X := by
  classical
  letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Mask Q // Hit D X})
  have E : Nat.card {X // Hit D X}=Nat.card (Mask Q) := by
    rw [Nat.card_congr (residualEquiv D H),S,Nat.card_fun,show Nat.card Bool=2 by simp]
  have B := (Fintype.bijective_iff_injective_and_card
    (Subtype.val : {X // Hit D X} → Mask Q)).mpr
    ⟨Subtype.val_injective,by simpa only [Nat.card_eq_fintype_card] using E⟩
  intro X
  obtain ⟨Y,R⟩ := B.2 X
  exact R ▸ Y.prop

theorem nonuniform_seed_covered [Fintype Q] (D : Machine Q A)
    (H : ∀ X : Mask Q, Hit D X) (N : Nonuniform D.final) :
    ∃ a, PullbackCompatible (D.step · a) D.final := by
  let F := fun q => !(D.final q)
  obtain ⟨w,W⟩ := H F
  cases w with
  | nil =>
    have E := congrFun W D.start
    change D.final D.start= !(D.final D.start) at E
    cases K : D.final D.start <;> simp [K] at E
  | cons a w =>
    refine ⟨a,fun x y E => ?_⟩
    have C := (congrFun W x).symm.trans ((congrArg (applyWord D w D.final) E).trans (congrFun W y))
    change (! (D.final x)) = (! (D.final y)) at C
    simpa only [Bool.not_not] using congrArg Bool.not C

theorem saturated_alphabet_capacity [Fintype Q] [Fintype A] (D : Machine Q A)
    (H : Accessible D) (E : Nat.card (Residual D)=2^Nat.card Q) :
    2^Nat.card Q≤2+∑ a : A, (2^Nat.card (Img D a)-2) := by
  classical
  letI : Nonempty Q := ⟨D.start⟩
  letI (a : A) : Fintype (NonuniformKernel (fun q => D.step q a)) := Fintype.ofFinite _
  let P (X : Mask Q) := (∃ b : Bool, X=fun _ => b) ∨
    ∃ a, PullbackCompatible (fun q => D.step q a) X ∧ Nonuniform X
  have C (X : Mask Q) : P X := by
    by_cases S : ∃ b : Bool, X=fun _ => b
    · exact Or.inl S
    have N : Nonuniform X := ⟨fun f => S ⟨false,f⟩,fun t => S ⟨true,t⟩⟩
    right
    obtain ⟨w,W⟩ := all_masks_hit D H E X
    cases w with
    | nil =>
      have v : D.final=X := W
      obtain ⟨a,A⟩ := nonuniform_seed_covered D (all_masks_hit D H E) (v.symm ▸ N)
      exact ⟨a,v ▸ A,N⟩
    | cons a w =>
      exact ⟨a,fun x y J => by rw [←W]; exact congrArg (applyWord D w D.final) J,N⟩
  let f : Bool ⊕ (Σ a, NonuniformKernel (D.step · a)) → Mask Q
    | .inl b => fun _ => b
    | .inr ⟨_,y⟩ => y.val
  have S : Function.Surjective f := by
    intro X
    rcases C X with ⟨b,E⟩|⟨a,E⟩
    · exact ⟨.inl b,E.symm⟩
    · exact ⟨.inr ⟨a,⟨X,E⟩⟩,rfl⟩
  have K := Nat.card_le_card_of_surjective f S
  rw [Nat.card_fun,Nat.card_sum,Nat.card_sigma,show Nat.card Bool=2 by simp] at K
  simpa only [nonuniform_kernel_count] using K

theorem saturated_uniform_capacity [Fintype Q] [Fintype A] (D : Machine Q A)
    (H : Accessible D) (E : Nat.card (Residual D)=2^Nat.card Q)
    (t : Nat) (rank : ImageRankBound D t) :
    2^Nat.card Q≤2+Fintype.card A*(2^t-2) := by
  classical
  apply (saturated_alphabet_capacity D H E).trans
  have S : (∑ a : A, (2^Nat.card (Img D a)-2))≤∑ _ : A, (2^t-2) :=
    Finset.sum_le_sum (fun a _ =>
      Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (rank a)) _)
  simpa [nsmul_eq_mul] using Nat.add_le_add_left S 2

theorem saturated_compression_lower [Fintype Q] [Fintype A] (D : Machine Q A)
    (H : Accessible D) (J : Separates D) (R : Nat.card Q=2^Nat.card (Residual D))
    (B : ImageRankBound D 4) :
    2^(Nat.card (Residual D)-1)-1≤Fintype.card A := by
  classical
  letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Mask Q // Hit D X})
  let M := Nat.card (Residual D)
  have E : Nat.card {X // Hit D X}=M := Nat.card_congr (residualEquiv D H)
  have FF : Nat.card Q=2^Nat.card {X // Hit D X} := by rwa [E]
  let D' := reversedMachine D
  have C : ImageRankBound D' 2 := by
    intro a
    have V := B a
    rw [saturated_rank_identity D J FF a] at V
    change 2^Nat.card (Img D' a)≤4 at V
    by_cases P : 2<Nat.card (Img D' a)
    · have L : 2^3≤2^Nat.card (Img D' a) := Nat.pow_le_pow_right (by decide) P
      change 8≤_ at L
      omega
    · exact Nat.le_of_not_gt P
  have S : Nat.card (Residual D')=2^Nat.card {X // Hit D X} := by
    exact (Nat.card_congr (doubleReverseResidual D)).trans
      ((Nat.card_congr (sourceResidualEquiv D H J)).symm.trans FF)
  have X := saturated_uniform_capacity D' (reversedMachine_accessible D) S 2 C
  rw [E] at X
  change 2^M≤2+Fintype.card A*(2^2-2) at X
  by_cases m : M=0
  · change 2^(M-1)-1≤_
    simp [m]
  · have K : M=M-1+1 := by omega
    have B : 2^M=2^(M-1)*2 := by
      conv_lhs => rw [K,pow_succ]
    rw [B] at X
    change 2^(M-1)-1≤_
    omega

/-- Saturation over two letters forces a genuinely bijective letter. -/
theorem binary_expansion_has_full_rank [Fintype Q] (D : Machine Q Bool)
    (H : Accessible D) (N : 2≤Nat.card Q) (E : Nat.card (Residual D)=2^Nat.card Q) :
    ∃ a, Nat.card (Img D a)=Nat.card Q := by
  classical
  let n := Nat.card Q
  by_contra! K
  have RK : ImageRankBound D (n-1) := by
    intro a
    have U := Nat.card_le_card_of_injective (Subtype.val : Img D a → Q) Subtype.val_injective
    change Nat.card (Img D a)≤n at U
    have W := K a
    change Nat.card (Img D a)≠n at W
    change Nat.card (Img D a)≤n-1
    change 2≤n at N
    omega
  have Z := saturated_uniform_capacity D H E (n-1) RK
  rw [Fintype.card_bool] at Z
  change 2^n≤2+2*(2^(n-1)-2) at Z
  have V : 2^n=2^(n-1)*2 := by
    have J : n=(n-1)+1 := by change 2≤n at N; omega
    conv_lhs => rw [J,pow_succ]
  rw [V] at Z
  have S : 2^1≤2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  change 2≤2^(n-1) at S
  omega

theorem binary_compression_has_full_rank [Fintype Q] (D : Machine Q Bool)
    (H : Accessible D) (J : Separates D) (N : 2≤Nat.card (Residual D))
    (E : Nat.card Q=2^Nat.card (Residual D)) :
    ∃ a, Nat.card (Img D a)=Nat.card Q := by
  classical
  letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Mask Q // Hit D X})
  let D' := reversedMachine D
  have Hcard : Nat.card {X // Hit D X}=Nat.card (Residual D) :=
    Nat.card_congr (residualEquiv D H)
  have Hfull : Nat.card Q=2^Nat.card {X // Hit D X} := by rwa [Hcard]
  have R : Nat.card (Residual D')=2^Nat.card {X // Hit D X} :=
    (Nat.card_congr (doubleReverseResidual D)).trans
      ((Nat.card_congr (sourceResidualEquiv D H J)).symm.trans Hfull)
  obtain ⟨a,A⟩ := binary_expansion_has_full_rank D' (reversedMachine_accessible D) (Hcard.symm ▸ N) R
  refine ⟨a,?_⟩
  rw [saturated_rank_identity D J Hfull a]
  change 2^Nat.card (Img D' a)=_
  rw [A,←Hfull]

end ReversalFormal.AlphabetReversal
