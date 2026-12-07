import ReversalFormal.RankTradeoff

namespace ReversalFormal.AlphabetReversal

variable {Q A : Type*}

theorem card_range_le_finset [DecidableEq Q] (f : A → Q) (F : Finset Q)
    (H : ∀ a, f a∈F) :
    Nat.card (Set.range f)≤F.card := by
  let z (x : Set.range f) : ↥F := ⟨x.val,by
    obtain ⟨a,E⟩ := x.prop
    exact E ▸ H a⟩
  have K := Nat.card_le_card_of_injective z (fun _ _ e =>
    Subtype.ext (congrArg (fun t : ↥F => t.val) e))
  rwa [Nat.card_eq_fintype_card (α:= ↥F),Fintype.card_coe] at K

theorem reverse_bounded_witness {Q A : Type} [Fintype Q] [Fintype A]
    (D : Machine Q A) (acc : Accessible D) (sep : Separates D)
    (n r k : Nat) (N : Nat.card Q=n) (R : Nat.card (Residual D)=r)
    (rank : ImageRankBound (reversedMachine D) k) :
    HasBoundedRankPair r n k := by
  classical
  letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Mask Q // Hit D X})
  exact ⟨_,A,inferInstance,inferInstance,reversedMachine D,reversedMachine_accessible D,
    reversedMachine_separates D acc,(Nat.card_congr (residualEquiv D acc)).trans R,
    (Nat.card_congr (doubleReverseResidual D)).trans ((Nat.card_congr (sourceResidualEquiv D acc sep)).symm.trans N),rank⟩

theorem low_reverse_at_most_two {I : Type} [Fintype I] [DecidableEq I]
    (S : Finset (Mask I)) (a : I) (Z : zeroBits∈S) (A : singletonBits a∈S) :
    ImageRankBound (reversedMachine (lowDFA S a)) 2 := by
  classical
  let D := lowDFA S a
  rintro ⟨Y,i⟩
  let f (X : {X // Hit D X}) := (reversedMachine D).step X (Y,i)
  let g : Set.range f → Mask (Option I) := fun x => x.val.val
  have Ig : Function.Injective g := fun _ _ E => Subtype.ext (Subtype.ext E)
  let F : Finset (Mask (Option I)) := {zeroBits,polarBits false Y.val}
  let h (x : Set.range f) : ↥F := ⟨g x,by
    obtain ⟨X,E⟩ := x.prop
    change x.val.val∈F
    rw [←E]
    obtain ⟨U,W⟩ := (low_hit_iff S a Z A X.val).mp X.prop
    have X0 : X.val none=false := congrFun W none
    have rule : (f X).val=(if X.val (some i) then polarBits false Y.val else zeroBits) := by
      funext q
      change X.val (if polarBits false Y.val q then some i else none)=_
      cases K : X.val (some i) <;> cases P : polarBits false Y.val q <;> simp [K,P,X0,zeroBits]
    change (f X).val∈F
    rw [rule]
    split <;> simp [F]⟩
  have L := Nat.card_le_card_of_injective h (fun u v E => Ig (congrArg (fun z : ↥F => z.val) E))
  rw [Nat.card_eq_fintype_card (α:= ↥F),Fintype.card_coe] at L
  exact L.trans (Finset.card_insert_le _ _ |>.trans (by simp))

/-- The original low-half witness and its reversal have rank at most two.
The source proof is written with the exact original witness, since an
existence theorem asserting only one-sided rank would not suffice. -/
theorem low_bidirectional (k r : Nat) (K : 1≤k) (N : k+1≤r) (U : r≤2^k) :
    HasBoundedRankPair r (k+1) 2 := by
  classical
  let a : Fin k := ⟨0,by omega⟩
  obtain ⟨S,C,Z,All⟩ := representatives_all (I:=Fin k) r
    (by simpa using N) (by simpa using U)
  let D := lowDFA S a
  have acc : Accessible D := by
    intro q
    cases q with
    | none => exact ⟨[(⟨zeroBits,Z⟩,a)],rfl⟩
    | some i =>
      refine ⟨[(⟨singletonBits a,All a⟩,i)],?_⟩
      change (if decide (a=a) then some i else none)=some i
      simp
  have sep : Separates D := by
    apply separated_by_hit
    intro q r E
    have h (i : Fin k) : Hit D (polarBits false (singletonBits i)) :=
      (low_hit_iff S a Z (All a) _).mpr ⟨⟨_,All i⟩,rfl⟩
    cases q with
    | none =>
      cases r with
      | none => rfl
      | some i =>
        have N := E _ (h i)
        simp [polarBits,singletonBits] at N
    | some i =>
      have N := E _ (h i)
      cases r <;> simp_all [polarBits,singletonBits,eq_comm]
  let e : ↥S ≃ {X // Hit D X} := Equiv.ofBijective
    (fun Y => ⟨polarBits false Y.val,(low_hit_iff S a Z (All a) _).mpr ⟨Y,rfl⟩⟩) (by
    constructor
    · intro X Y E
      have K := @polar_injective (Fin k) _ (false,X.val) (false,Y.val) (congrArg Subtype.val E)
      exact Subtype.ext (congrArg Prod.snd K)
    · intro X
      obtain ⟨Y,H⟩ := (low_hit_iff S a Z (All a) X.val).mp X.prop
      exact ⟨Y,Subtype.ext H.symm⟩)
  apply reverse_bounded_witness D acc sep (k+1) r 2
  · rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]
  · rw [←Nat.card_congr (residualEquiv D acc),←Nat.card_congr e,Nat.card_eq_fintype_card,
      Fintype.card_coe,C]
  · exact low_reverse_at_most_two S a Z (All a)

section Ordered

abbrev OrderedState (k : Nat) := Bool ⊕ Fin k

def orderOK (X : Mask (OrderedState k)) : Prop :=
  X (.inl false)=true → X (.inl true)=true

abbrev OrderedMask (k : Nat) := {X : Mask (OrderedState k) // orderOK X}

abbrev OrderedBits := {p : Bool × Bool // p.2=true → p.1=true}

theorem ordered_bits_card : Nat.card OrderedBits=3 := by
  rw [Nat.card_eq_fintype_card]
  decide

def ordered_mask_equiv (k : Nat) : OrderedMask k ≃ OrderedBits × Mask (Fin k) where
  toFun X := (⟨(X.val (.inl true),X.val (.inl false)),X.prop⟩,fun i => X.val (.inr i))
  invFun s :=
    ⟨Sum.elim (fun b => if b then s.1.val.1 else s.1.val.2) s.2,s.1.prop⟩
  left_inv X := Subtype.ext (by funext r; rcases r with b|x; cases b <;> rfl; rfl)
  right_inv := by rintro ⟨⟨⟨b,c⟩,h⟩,w⟩; rfl

theorem ordered_card (k : Nat) : Nat.card (OrderedMask k)=3*2^k := by
  rw [Nat.card_congr (ordered_mask_equiv k),Nat.card_prod,ordered_bits_card,Nat.card_fun,Nat.card_fin]
  simp

def orderedDFA (S : Finset (Mask (OrderedState k))) :
    Machine (OrderedState k) (↥S ⊕ OrderedState k) where
  start := .inl false
  final := singletonBits (.inl true)
  step x a := match a with
    | .inl Y => .inl (Y.val x)
    | .inr q => q

theorem ordered_hit_iff (S : Finset (Mask (OrderedState k)))
    (Z : zeroBits∈S) (O : oneBits∈S)
    (H : singletonBits (.inl true)∈S) (good : ∀ X∈S, orderOK X)
    (X : Mask (OrderedState k)) :
    Hit (orderedDFA S) X ↔ X∈S := by
  let D := orderedDFA S
  refine hit_by_closed D (· ∈ S) H ?_ ?_ X
  · intro X a W
    rcases a with Y|q
    · have I := good X W
      cases L : X (.inl false) <;> cases R : X (.inl true)
      · have E : pre D (.inl Y) X=zeroBits := by
          funext q
          change X (.inl (Y.val q))=false
          cases Y.val q <;> assumption
        rwa [E]
      · have E : pre D (.inl Y) X=Y.val := by
          funext q
          change X (.inl (Y.val q))=Y.val q
          cases Y.val q <;> assumption
        rw [E]
        exact Y.prop
      · exact (Bool.false_ne_true (R.symm.trans (I L))).elim
      · have E : pre D (.inl Y) X=oneBits := by
          funext q
          change X (.inl (Y.val q))=true
          cases Y.val q <;> assumption
        rwa [E]
    · cases K : X q
      · have E : pre D (.inr q) X=zeroBits := funext (fun _ => K)
        rwa [E]
      · have E : pre D (.inr q) X=oneBits := funext (fun _ => K)
        rwa [E]
  · intro X J
    refine ⟨[.inl ⟨X,J⟩],?_⟩
    funext q
    change singletonBits (Sum.inl true) (.inl (X q))=X q
    cases X q <;> rfl

theorem ordered_reverse_at_most_three (S : Finset (Mask (OrderedState k)))
    (Z : zeroBits∈S) (O : oneBits∈S)
    (H : singletonBits (.inl true)∈S) (good : ∀ X∈S, orderOK X) :
    ImageRankBound (reversedMachine (orderedDFA S)) 3 := by
  classical
  intro a
  let D := orderedDFA S
  let f (X : {X // Hit D X}) := (reversedMachine D).step X a
  let F : Finset (Mask (OrderedState k)) :=
    match a with
    | .inl V => {zeroBits, oneBits, V.val}
    | .inr _ => {zeroBits, oneBits}
  let h (x : Set.range f) : ↥F := ⟨x.val.val,by
    obtain ⟨X,E⟩ := x.prop
    rw [←E]
    have I := good X.val ((ordered_hit_iff S Z O H good X.val).mp X.prop)
    rcases a with Y|q
    · change pre D (.inl Y) X.val ∈ ({zeroBits,oneBits,Y.val} : Finset (Mask (OrderedState k)))
      cases L : X.val (.inl false) <;> cases R : X.val (.inl true)
      · have W : pre D (.inl Y) X.val=zeroBits := by
          funext q
          change X.val (.inl (Y.val q))=false
          cases Y.val q <;> assumption
        simp [W]
      · have W : pre D (.inl Y) X.val=Y.val := by
          funext q
          change X.val (.inl (Y.val q))=Y.val q
          cases Y.val q <;> assumption
        simp [W]
      · exact (Bool.false_ne_true (R.symm.trans (I L))).elim
      · have W : pre D (.inl Y) X.val=oneBits := by
          funext q
          change X.val (.inl (Y.val q))=true
          cases Y.val q <;> assumption
        simp [W]
    · change pre D (.inr q) X.val ∈ ({zeroBits,oneBits} : Finset (Mask (OrderedState k)))
      cases E : X.val q
      · simp [show pre D (.inr q) X.val=zeroBits from funext (fun _ => E)]
      · simp [show pre D (.inr q) X.val=oneBits from funext (fun _ => E)]⟩
  have K := Nat.card_le_card_of_injective h (fun _ _ E =>
    Subtype.ext (Subtype.ext (congrArg (fun z : ↥F => z.val) E)))
  rw [Nat.card_eq_fintype_card (α:= ↥F),Fintype.card_coe] at K
  have B : F.card≤3 := by
    cases a with
    | inl V =>
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)
    | inr q => exact (Finset.card_insert_le _ _).trans (by simp)
  exact K.trans B

theorem ordered_reps (k n : Nat) (L : k+3≤n) (U : n≤3*2^k) :
    ∃ S : Finset (Mask (OrderedState k)), S.card=n ∧ zeroBits∈S ∧ oneBits∈S ∧
      (∀ i : OrderedState k, i≠.inl false → singletonBits i∈S) ∧ ∀ X∈S, orderOK X := by
  classical
  let R := (Finset.univ : Finset (OrderedState k)).erase (.inl false)
  let Ls := insert zeroBits (insert oneBits (R.image singletonBits))
  let Us := (Finset.univ : Finset (Mask (OrderedState k))).filter orderOK
  have Lcard : Ls.card≤n := by
    have H : R.card=k+1 := by
      unfold R
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,
        Fintype.card_sum,Fintype.card_bool,Fintype.card_fin]
      omega
    have Z := (Finset.card_insert_le zeroBits (insert oneBits (R.image singletonBits))).trans
      (Nat.add_le_add_right (Finset.card_insert_le oneBits _) 1)
    change Ls.card≤(R.image singletonBits).card+2 at Z
    have K := Finset.card_image_le (s:=R) (f:=singletonBits)
    omega
  have Ucard : n≤Us.card := by
    let e : ↥Us ≃ OrderedMask k := Equiv.subtypeEquivRight (by simp [Us])
    rw [←Fintype.card_coe,←Nat.card_eq_fintype_card,Nat.card_congr e,ordered_card]
    exact U
  have sub : Ls⊆Us := by
    intro X H
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    simp only [Ls,Finset.mem_insert] at H
    rcases H with rfl|rfl|H
    · simp [orderOK,zeroBits]
    · simp [orderOK,oneBits]
    · obtain ⟨i,I,rfl⟩ := Finset.mem_image.mp H
      have N := (Finset.mem_erase.mp I).1
      simp [orderOK,singletonBits,Ne.symm N]
  obtain ⟨S,SL,SU,C⟩ := Finset.exists_subsuperset_card_eq sub Lcard Ucard
  exact ⟨S,C,SL (Finset.mem_insert_self _ _),SL (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    fun i N => SL (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨N,Finset.mem_univ _⟩)))),
    fun X H => (Finset.mem_filter.mp (SU H)).2⟩

theorem ordered_middle_witness (k n : Nat) (L : k+3≤n) (U : n≤3*2^k) :
    HasBoundedRankPair n (k+2) 3 := by
  classical
  obtain ⟨S,C,Z,O,All,good⟩ := ordered_reps k n L U
  let D := orderedDFA S
  have hh : singletonBits (.inl true)∈S := All _ (fun e => by have H := Sum.inl.inj e; contradiction)
  have acc : Accessible D := fun q => ⟨[.inr q],rfl⟩
  have sep : Separates D := by
    apply separated_by_hit
    intro q r E
    by_cases h : q=.inl false
    · by_cases hr : r=.inl false
      · exact h.trans hr.symm
      · have J := E _ ((ordered_hit_iff S Z O hh good _).mpr (All r hr))
        simp [singletonBits,show q≠r from fun e => hr (e.symm.trans h)] at J
    · have J := E _ ((ordered_hit_iff S Z O hh good _).mpr (All q h))
      simpa [singletonBits,eq_comm] using J
  have eq : {X // Hit D X} ≃ ↥S := Equiv.subtypeEquivRight (ordered_hit_iff S Z O hh good)
  apply reverse_bounded_witness D acc sep (k+2) n 3
  · rw [Nat.card_sum,Nat.card_fin,show Nat.card Bool=2 by simp,Nat.add_comm]
  · rw [←Nat.card_congr (residualEquiv D acc),Nat.card_congr eq,
      Nat.card_eq_fintype_card,Fintype.card_coe,C]
  · exact ordered_reverse_at_most_three S Z O hh good

end Ordered
end ReversalFormal.AlphabetReversal
