import ReversalFormal.SpectrumRankBound
import ReversalFormal.SingularCatalogue

namespace ReversalFormal.AlphabetReversal

variable {Q A : Type*}

def rowEvaluation (D : Machine Q A) (q : Q) : Mask {X // Hit D X} :=
  fun X => X.val q

theorem rowEvaluation_inj (D : Machine Q A) (H : Separates D) :
    Function.Injective (rowEvaluation D) := by
  intro q r E
  apply H q r
  intro w
  exact congrFun E ⟨applyWord D w D.final,⟨w,rfl⟩⟩

theorem rowEvaluation_surj [Fintype Q] (D : Machine Q A) (H : Separates D)
    (full : Nat.card Q=2^Nat.card {X // Hit D X}) :
    Function.Surjective (rowEvaluation D) := by
  classical
  letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Mask Q // Hit D X})
  have K : Nat.card (Mask {X // Hit D X})=Nat.card Q := by
    rw [Nat.card_fun,show Nat.card Bool=2 by simp,←full]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at K
  exact ((Fintype.bijective_iff_injective_and_card (rowEvaluation D)).mpr
    ⟨rowEvaluation_inj D H,K.symm⟩).2

theorem rowEvaluation_intertwines (D : Machine Q A) (a : A) (q : Q)
    (X : {X // Hit D X}) :
    rowEvaluation D (D.step q a) X =
       rowEvaluation D q ((reversedMachine D).step X a) := rfl

/-- At the upper boundary for double reversal, ranks on one side of the
duality are exactly powers of two in the ranks on the other side. -/
theorem saturated_rank_identity [Fintype Q] (D : Machine Q A) (H : Separates D)
    (full : Nat.card Q=2^Nat.card {X // Hit D X}) (a : A) :
    Nat.card (Set.range (fun q => D.step q a)) =
      2^Nat.card (Set.range (fun X => (reversedMachine D).step X a)) := by
  let f := fun X => (reversedMachine D).step X a
  let g (x : Set.range (fun q => D.step q a)) :
      {Y : Mask {X // Hit D X} // PullbackCompatible f Y} := by
    refine ⟨rowEvaluation D x.val,?_⟩
    obtain ⟨q,E⟩ := x.prop
    rw [←E]
    exact fun X Y K => congrArg (rowEvaluation D q) K
  have I : Function.Injective g := fun _ _ E =>
    Subtype.ext (rowEvaluation_inj D H (congrArg Subtype.val E))
  have S : Function.Surjective g := by
    intro Y
    obtain ⟨Z,ZP⟩ := (pullback_exists_iff f Y.val).mpr Y.prop
    obtain ⟨q,Q⟩ := rowEvaluation_surj D H full Z
    refine ⟨⟨D.step q a,⟨q,rfl⟩⟩,Subtype.ext (funext (fun x => ?_))⟩
    change rowEvaluation D (D.step q a) x = _
    rw [rowEvaluation_intertwines,Q]
    exact ZP x
  rw [Nat.card_congr (Equiv.ofBijective g ⟨I,S⟩),kernelMask_count]

theorem constant_letters_reverse_bound [Fintype Q] (D : Machine Q A) (H : Accessible D)
    (C : ∀ a, ∃ q, ∀ x, D.step x a=q) :
    Nat.card (Residual D)≤3 := by
  classical
  let P (X : Mask Q) := X=D.final ∨ X=(fun _ => false) ∨ X=(fun _ => true)
  have V (X : {X // Hit D X}) : P X.val := by
    obtain ⟨w,W⟩ := X.prop
    cases w with
    | nil => exact Or.inl W.symm
    | cons a v =>
      obtain ⟨q,Q⟩ := C a
      have E : X.val=(fun _ => D.final (run D q v)) := by
        funext x
        rw [←W]
        change D.final (run D (D.step x a) v)=_
        rw [Q]
      cases K : D.final (run D q v)
      · exact Or.inr (Or.inl (by simpa [K] using E))
      · exact Or.inr (Or.inr (by simpa [K] using E))
  let f : {X // Hit D X} → {X // P X} := fun x => ⟨x.val,V x⟩
  have fi : Function.Injective f := by
    intro x y J
    apply Subtype.ext
    exact congrArg (fun z : {X // P X} => z.val) J
  have A := Nat.card_le_card_of_injective f fi
  let g : Fin 3 → {X // P X} := fun i =>
    if i=0 then ⟨D.final,Or.inl rfl⟩ else
      if i=1 then ⟨fun _ => false,Or.inr (Or.inl rfl)⟩ else ⟨fun _ => true,Or.inr (Or.inr rfl)⟩
  have B : Function.Surjective g := by
    rintro ⟨X,E⟩
    rcases E with W|W|W
    · exact ⟨0,by simp [g,W]⟩
    · exact ⟨1,by simp [g,W]⟩
    · exact ⟨2,by simp [g,W]⟩
  have U := Nat.card_le_card_of_surjective g B
  rw [←Nat.card_congr (residualEquiv D H)]
  exact A.trans (by simpa using U)

/-- The uniform four-image restriction is optimal: on the lower
exponential boundary, rank at most three is never sufficient. -/
theorem rank_four_is_necessary (r : Nat) (R : 2≤r) :
    ¬HasBoundedRankPair (2^r) r 3 := by
  classical
  rintro ⟨Q,A,F,_,D,H,J,N,M,B⟩
  letI : Fintype Q := F
  letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Mask Q // Hit D X})
  have E : Nat.card {X // Hit D X}=r := (Nat.card_congr (residualEquiv D H)).trans M
  have FULL : Nat.card Q=2^Nat.card {X // Hit D X} := by rwa [E]
  let rev := reversedMachine D
  have C (a : A) : ∃ q, ∀ x, rev.step x a=q := by
    have rank := saturated_rank_identity D J FULL a
    have le := B a
    rw [rank] at le
    change 2^Nat.card (Set.range (fun X => rev.step X a))≤3 at le
    have one : Nat.card (Set.range (fun X => rev.step X a))≤1 := by
      by_contra! K
      have v : 2^2≤2^Nat.card (Set.range (fun X => rev.step X a)) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      change 4≤_ at v
      exact (by omega : False)
    letI : Fintype (Set.range (fun X => rev.step X a)) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card] at one
    refine ⟨rev.step rev.start a,fun x => ?_⟩
    exact congrArg Subtype.val
      ((Fintype.card_le_one_iff.mp one) ⟨rev.step x a,⟨x,rfl⟩⟩
        ⟨rev.step rev.start a,⟨rev.start,rfl⟩⟩)
  have U := constant_letters_reverse_bound rev (reversedMachine_accessible D) C
  rw [Nat.card_congr (doubleReverseResidual D),←Nat.card_congr (sourceResidualEquiv D H J),N] at U
  have L : 2^2≤2^r := Nat.pow_le_pow_right (by decide) R
  change 4≤2^r at L
  omega

end ReversalFormal.AlphabetReversal
