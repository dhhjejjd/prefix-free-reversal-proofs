import ReversalFormal.UnrestrictedSpectrum

namespace ReversalFormal.AlphabetReversal

def ImageRankBound {Q A : Type*} (D : Machine Q A) (b : Nat) : Prop :=
  ∀ a, Nat.card (Set.range (fun q => D.step q a)) ≤ b

def HasBoundedRankPair (n r b : Nat) : Prop :=
  ∃ (Q A : Type) (_ : Fintype Q) (_ : Fintype A) (D : Machine Q A),
    Accessible D ∧ Separates D ∧ Nat.card Q=n ∧ Nat.card (Residual D)=r ∧ ImageRankBound D b

theorem ImageRankBound.of_two {Q A : Type*} (D : Machine Q A) (H : AtMostTwoImages D) :
    ImageRankBound D 2 := by
  classical
  intro a
  obtain ⟨p,q,B⟩ := H a
  let f : Set.range (fun x => D.step x a) → Bool := fun x => decide (x.val=p)
  have I : Function.Injective f := by
    intro x y E
    have K (u : Set.range (fun x => D.step x a)) : u.val=p ∨ u.val=q := by
      obtain ⟨z,Z⟩ := u.prop
      exact Z ▸ B z
    have rel : x.val=p ↔ y.val=p := by
      have W := Bool.eq_iff_iff.mp E
      simpa [f] using W
    apply Subtype.ext
    by_cases e : x.val=p
    · have F : y.val=p := rel.mp e
      exact e.trans F.symm
    · have F : y.val≠p := fun h => e (rel.mpr h)
      exact ((K x).resolve_left e).trans ((K y).resolve_left F).symm
  simpa using Nat.card_le_card_of_injective f I

/-- The reverse of an image-size-two letter depends on only two input
bits, even after restricting to genuinely reached residuals. -/
theorem reversed_rank_four {Q A : Type*} (D : Machine Q A) (H : AtMostTwoImages D) :
    ImageRankBound (reversedMachine D) 4 := by
  classical
  intro a
  obtain ⟨p,q,B⟩ := H a
  let g (X : {X // Hit D X}) := (reversedMachine D).step X a
  let f : Set.range g → Bool × Bool := fun x =>
    ((Classical.choose x.prop).val p,(Classical.choose x.prop).val q)
  have I : Function.Injective f := by
    intro x y E
    let X := Classical.choose x.prop
    let Y := Classical.choose y.prop
    have WX : g X=x.val := Classical.choose_spec x.prop
    have WY : g Y=y.val := Classical.choose_spec y.prop
    apply Subtype.ext
    rw [←WX,←WY]
    apply Subtype.ext
    funext z
    change X.val (D.step z a)=Y.val (D.step z a)
    rcases B z with K|K
    · rw [K]
      exact congrArg Prod.fst E
    · rw [K]
      exact congrArg Prod.snd E
  have K := Nat.card_le_card_of_injective f I
  simpa [Nat.card_prod,g] using K

theorem rank_two_pair_to_four {n r : Nat} (R : HasRankTwoPair n r) :
    HasBoundedRankPair n r 4 ∧ HasBoundedRankPair r n 4 := by
  classical
  obtain ⟨Q,A,u,v,D,H,J,N,M,B⟩ := R
  letI : Fintype Q := u
  letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Q → Bool // Hit D X})
  exact ⟨⟨Q,A,u,v,D,H,J,N,M,fun a => (ImageRankBound.of_two D B a).trans (by decide)⟩,
    ⟨_,A,inferInstance,v,reversedMachine D,reversedMachine_accessible D,
      reversedMachine_separates D H,(Nat.card_congr (residualEquiv D H)).trans M,
      (Nat.card_congr (doubleReverseResidual D)).trans ((Nat.card_congr (sourceResidualEquiv D H J)).symm.trans N),
      reversed_rank_four D B⟩⟩

theorem rank_four_full_spectrum (n r : Nat) :
    HasBoundedRankPair n r 4 ↔ HasSpectrumPair n r := by
  constructor
  · rintro ⟨Q,A,p,q,D,H,J,N,R,_⟩
    exact ⟨Q,A,p,q,D,H,J,N,R⟩
  · intro P
    rcases (unrestricted_reversal_spectrum n r).mp P with ⟨rfl,rfl⟩|⟨N,R,L,U⟩
    · let D : Machine Unit Unit := ⟨(),fun _ _ => (),fun _ => false⟩
      have H : Accessible D := fun ⟨⟩ => ⟨[],rfl⟩
      have J : Separates D := fun ⟨⟩ ⟨⟩ _ => rfl
      have C : Nat.card (Residual D) = 1 :=
        spectrumPair_one ⟨Unit,Unit,inferInstance,inferInstance,D,H,J,by simp,rfl⟩
      exact ⟨Unit,Unit,inferInstance,inferInstance,D,H,J,by simp,C,
        fun a => (ImageRankBound.of_two D (fun _ => ⟨(),(),fun _ => Or.inl rfl⟩) a).trans (by decide)⟩
    · by_cases A : n≤r
      · exact (rank_two_pair_to_four (spectrum_up N A U)).1
      · exact (rank_two_pair_to_four (spectrum_up R (by omega) L)).2

end ReversalFormal.AlphabetReversal
