import ReversalFormal.RankMiddleWitness
import ReversalFormal.SpectrumAlphabetPruning

namespace ReversalFormal.AlphabetReversal

variable {Q A : Type*}

theorem HasBoundedRankPair.forget {n r k : Nat} (P : HasBoundedRankPair n r k) : HasSpectrumPair n r := by
  obtain ⟨Q,A,F,G,D,H,J,N,R,_⟩ := P
  exact ⟨Q,A,F,G,D,H,J,N,R⟩

theorem HasBoundedRankPair.weaken {n r u v : Nat} (P : HasBoundedRankPair n r u) (L : u≤v) :
    HasBoundedRankPair n r v := by
  obtain ⟨Q,A,F,G,D,H,J,N,R,B⟩ := P
  exact ⟨Q,A,F,G,D,H,J,N,R,fun a => (B a).trans L⟩

theorem HasRankTwoPair.toBounded {n r : Nat} (P : HasRankTwoPair n r) : HasBoundedRankPair n r 2 := by
  obtain ⟨Q,A,F,G,D,H,J,N,R,B⟩ := P
  exact ⟨Q,A,F,G,D,H,J,N,R,ImageRankBound.of_two D B⟩

theorem rank_zero_states {n r : Nat} (P : HasBoundedRankPair n r 0) : n=1 := by
  classical
  obtain ⟨Q,A,F,G,D,H,_,N,_,K⟩ := P
  letI : Fintype Q := F
  have no (a : A) : False := by
    letI : Nonempty (Img D a) := ⟨⟨D.step D.start a,⟨D.start,rfl⟩⟩⟩
    letI : Fintype (Img D a) := Fintype.ofFinite _
    have B := K a
    rw [Nat.card_eq_fintype_card] at B
    have C : 0<Fintype.card (Img D a) := Fintype.card_pos
    exact (Nat.not_lt_of_ge B) C
  let e : Q ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => D.start
    left_inv := fun q => by
      obtain ⟨w,W⟩ := H q
      cases w with
      | nil => exact W
      | cons a _ => exact (no a).elim
    right_inv := fun _ => rfl }
  simpa using N.symm.trans (Nat.card_congr e)

theorem rank_one_constants [Fintype Q] (D : Machine Q A) (K : ImageRankBound D 1) :
    ∀ a, ∃ q, ∀ x, D.step x a=q := by
  intro a
  have H := K a
  letI : Fintype (Img D a) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at H
  refine ⟨D.step D.start a,fun x => ?_⟩
  exact congrArg Subtype.val
    (Fintype.card_le_one_iff.mp H ⟨D.step x a,⟨x,rfl⟩⟩ ⟨_,⟨D.start,rfl⟩⟩)

theorem rank_one_bounds {n r : Nat} (P : HasBoundedRankPair n r 1) :
    n≤2 ∧ r≤3 := by
  classical
  obtain ⟨Q,A,F,_,D,H,J,N,R,K⟩ := P
  letI : Fintype Q := F
  have C := rank_one_constants D K
  have I : Function.Injective D.final := by
    intro x y E
    apply J
    intro w
    cases w with
    | nil => exact E
    | cons a w =>
      obtain ⟨z,Z⟩ := C a
      change D.final (run D (D.step x a) w)=D.final (run D (D.step y a) w)
      rw [Z,Z]
  have M := Nat.card_le_card_of_injective D.final I
  rw [N,show Nat.card Bool=2 by simp] at M
  exact ⟨M,R ▸ constant_letters_reverse_bound D H C⟩

theorem constant_arrows_rank [Fintype Q] (D : Machine Q A) (C : ∀ a, ∃ q, ∀ x, D.step x a=q) :
    ImageRankBound D 1 := by
  intro a
  obtain ⟨q,H⟩ := C a
  let f : Unit → Img D a := fun _ => ⟨q,⟨D.start,H D.start⟩⟩
  have E : Function.Surjective f := by
    rintro ⟨y,z,Z⟩
    exact ⟨(),Subtype.ext ((H z).symm.trans Z)⟩
  simpa using Nat.card_le_card_of_surjective f E

theorem constant_reversed_up_two [Fintype Q] (D : Machine Q A)
    (C : ∀ a, ∃ q, ∀ x, D.step x a=q) :
    ImageRankBound (reversedMachine D) 2 := by
  classical
  intro a
  obtain ⟨q,J⟩ := C a
  let f (x : {X // Hit D X}) := (reversedMachine D).step x a
  let h (x : Set.range f) : Bool := x.val.val D.start
  have I : Function.Injective h := by
    intro x y E
    obtain ⟨X,U⟩ := x.prop
    obtain ⟨Y,V⟩ := y.prop
    apply Subtype.ext
    rw [←U,←V]
    apply Subtype.ext
    funext z
    change X.val (D.step z a)=Y.val (D.step z a)
    rw [J]
    have A := congrArg (fun x : {X // Hit D X} => x.val D.start) U
    have B := congrArg (fun x : {X // Hit D X} => x.val D.start) V
    change X.val (D.step D.start a)=x.val.val D.start at A
    change Y.val (D.step D.start a)=y.val.val D.start at B
    rw [J] at A B
    exact A.trans (E.trans B.symm)
  simpa [f] using Nat.card_le_card_of_injective h I

def constantBool (both : Bool) : Machine Bool (if both then Bool else Unit) := by
  cases both
  · exact ⟨false,fun _ _ => true,id⟩
  · exact ⟨false,fun _ b => b,id⟩

theorem constantBool_accessible (b : Bool) : Accessible (constantBool b) := by
  intro q
  cases q
  · cases b <;> exact ⟨[],rfl⟩
  · cases b
    · exact ⟨[()],rfl⟩
    · exact ⟨[true],rfl⟩

theorem constantBool_separates (b : Bool) : Separates (constantBool b) := by
  intro x y E
  cases b <;> exact E []

theorem constantBool_constants (b : Bool) :
    ∀ a, ∃ q, ∀ x, (constantBool b).step x a=q := by
  cases b
  · exact fun _ => ⟨true,fun _ => rfl⟩
  · exact fun a => ⟨a,fun _ => rfl⟩

theorem constantBool_count (b : Bool) :
    Nat.card (Residual (constantBool b))=if b then 3 else 2 := by
  classical
  let D := constantBool b
  let P (X : Mask Bool) := X=id ∨ X=oneBits ∨ (b=true ∧ X=zeroBits)
  have test (X : Mask Bool) : Hit D X ↔ P X := by
    constructor
    · rintro ⟨w,rfl⟩
      cases w with
      | nil => cases b <;> exact Or.inl rfl
      | cons a w =>
        cases b with
        | false =>
          have always : run D true w=true := by
            induction w with
            | nil => rfl
            | cons a w ih => exact ih
          exact Or.inr (Or.inl (funext (fun _ => always)))
        | true =>
          cases E : run D a w
          · exact Or.inr (Or.inr ⟨rfl,funext (fun _ => E)⟩)
          · exact Or.inr (Or.inl (funext (fun _ => E)))
    · rintro (rfl|rfl|⟨B,rfl⟩)
      · cases b <;> exact ⟨[],rfl⟩
      · cases b
        · exact ⟨[()],rfl⟩
        · exact ⟨[true],rfl⟩
      · subst b
        exact ⟨[false],rfl⟩
  rw [←Nat.card_congr (residualEquiv D (constantBool_accessible b)),
    Nat.card_congr (Equiv.subtypeEquivRight test)]
  cases b <;> rw [Nat.card_eq_fintype_card] <;> decide

theorem two_two_rank_one : HasBoundedRankPair 2 2 1 :=
  ⟨Bool,Unit,inferInstance,inferInstance,constantBool false,constantBool_accessible _,
    constantBool_separates _,by simp,constantBool_count false,
    constant_arrows_rank _ (constantBool_constants false)⟩

theorem two_three_rank_one : HasBoundedRankPair 2 3 1 :=
  ⟨Bool,Bool,inferInstance,inferInstance,constantBool true,constantBool_accessible _,
    constantBool_separates _,by simp,constantBool_count true,
    constant_arrows_rank _ (constantBool_constants true)⟩

theorem three_two_rank_two : HasBoundedRankPair 3 2 2 :=
  reverse_bounded_witness (A:=Bool) (constantBool true) (constantBool_accessible _) (constantBool_separates _)
    2 3 2 (by simp) (constantBool_count true)
    (constant_reversed_up_two _ (constantBool_constants true))

theorem one_rank_zero : HasBoundedRankPair 1 1 0 := by
  let D : Machine Unit Empty := ⟨(),(fun _ a => nomatch a),fun _ => false⟩
  have H : Accessible D := fun ⟨⟩ => ⟨[],rfl⟩
  have J : Separates D := fun ⟨⟩ ⟨⟩ _ => rfl
  have R := spectrumPair_one
    (r:=Nat.card (Residual D)) ⟨Unit,Empty,inferInstance,inferInstance,D,H,J,by simp,rfl⟩
  exact ⟨Unit,Empty,inferInstance,inferInstance,D,H,J,by simp,R,fun a => nomatch a⟩

def minimumLetterRank (n r : Nat) : Nat :=
  if n=1 then 0 else
  if n=2 ∧ r≤3 then 1 else
  if n≤3 ∨ n≤2^(r-1) then 2 else
  if n≤3*2^(r-2) then 3 else 4

private theorem double_half (r : Nat) (R : 2≤r) : 2*2^(r-2)=2^(r-1) := by
  rw [show r-1=(r-2)+1 by omega,pow_succ,Nat.mul_comm 2]

private theorem r_le_half_pow (r : Nat) (R : 2≤r) : r≤2^(r-1) := by
  have H (k : Nat) : k+1≤2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  have L := H (r-1)
  omega

theorem minimum_rank_witness {n r : Nat} (P : HasSpectrumPair n r) :
    HasBoundedRankPair n r (minimumLetterRank n r) := by
  rcases (unrestricted_reversal_spectrum n r).mp P with ⟨rfl,rfl⟩|⟨N,R,L,U⟩
  · exact one_rank_zero
  · unfold minimumLetterRank
    rw [if_neg (show n≠1 by omega)]
    by_cases B : n=2 ∧ r≤3
    · rw [if_pos B]
      obtain ⟨rfl,B⟩ := B
      have C : r=2 ∨ r=3 := by omega
      rcases C with rfl|rfl
      · exact two_two_rank_one
      · exact two_three_rank_one
    · rw [if_neg B]
      by_cases C : n≤3 ∨ n≤2^(r-1)
      · rw [if_pos C]
        by_cases D : n≤r
        · exact (spectrum_up N D U).toBounded
        · rcases C with E|E
          · have F : n=3 ∧ r=2 := by omega
            rcases F with ⟨rfl,rfl⟩
            exact three_two_rank_two
          · have W := low_bidirectional (r-1) n (by omega) (by omega) E
            simpa only [show r-1+1=r by omega] using W
      · rw [if_neg C]
        by_cases D : n≤3*2^(r-2)
        · rw [if_pos D]
          have V := r_le_half_pow r R
          have K := ordered_middle_witness (r-2) n (by omega) D
          simpa only [show r-2+2=r by omega] using K
        · rw [if_neg D]
          exact (rank_four_full_spectrum n r).mpr P

theorem minimum_rank_lower {n r k : Nat} (P : HasBoundedRankPair n r k) :
    minimumLetterRank n r≤k := by
  have N := spectrumPair_pos P.forget
  have R := spectrumPair_pos (spectrumPair_swap P.forget)
  unfold minimumLetterRank
  by_cases H : n=1
  · simp [H]
  rw [if_neg H]
  have K : 1≤k := by
    by_contra! L
    have B : k=0 := by omega
    exact H (rank_zero_states (B ▸ P))
  by_cases B : n=2 ∧ r≤3
  · simpa [B] using K
  rw [if_neg B]
  have K2 : 2≤k := by
    by_contra! L
    have W := rank_one_bounds (P.weaken (by omega : k≤1))
    exact B ⟨by omega,W.2⟩
  by_cases C : n≤3 ∨ n≤2^(r-1)
  · simpa [C] using K2
  rw [if_neg C]
  have RR : 2≤r := by
    by_contra! L
    have W : r=1 := by omega
    exact H (spectrumPair_one (W ▸ spectrumPair_swap P.forget))
  have NX : 4≤n := by omega
  have K3 : 3≤k := by
    by_contra! L
    have D := density_rank_bound (P.weaken (by omega : k≤2)) NX
    rw [double_half r RR] at D
    exact C (Or.inr D)
  by_cases E : n≤3*2^(r-2)
  · simpa [E] using K3
  rw [if_neg E]
  by_contra! L
  exact E (density_rank_bound (P.weaken (by omega : k≤3)) NX)

theorem exact_letter_rank (n r k : Nat) :
    HasBoundedRankPair n r k ↔ HasSpectrumPair n r ∧ minimumLetterRank n r≤k :=
  ⟨fun H => ⟨H.forget,minimum_rank_lower H⟩,
    fun ⟨F,L⟩ => (minimum_rank_witness F).weaken L⟩

/-- The optimal rank can always be attained with at most n+r−2 letters
(and the rank/size lower bounds apply simultaneously). -/
theorem compact_optimal_rank {n r : Nat} (P : HasSpectrumPair n r) :
    ∃ (Q A : Type) (_ : Fintype Q) (a : Fintype A) (D : Machine Q A),
       Accessible D ∧ Separates D ∧ Nat.card Q=n ∧ Nat.card (Residual D)=r ∧
       ImageRankBound D (minimumLetterRank n r) ∧ @Fintype.card A a≤(n-1)+(r-1) :=
  compact_rank_witness (minimum_rank_witness P)

end ReversalFormal.AlphabetReversal
