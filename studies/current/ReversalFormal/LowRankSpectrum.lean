import ReversalFormal.SpectrumDuality

namespace ReversalFormal.AlphabetReversal

variable {I : Type} [DecidableEq I]

def zeroBits : Mask I := fun _ => false
def oneBits : Mask I := fun _ => true
def singletonBits (i : I) : Mask I := fun j => decide (j=i)
def complementBits (x : Mask I) : Mask I := fun i => !(x i)

/-- Flag false keeps the mask supported off the extra point; flag true
complements it on every point, including the extra point. -/
def polarBits (b : Bool) (X : Mask I) : Mask (Option I)
  | none => b
  | some i => if b then !(X i) else X i

@[simp] theorem polar_none (b : Bool) (X : Mask I) : polarBits b X none=b := rfl

theorem polar_injective : Function.Injective (fun a : Bool × Mask I => polarBits a.1 a.2) := by
  rintro ⟨b,X⟩ ⟨c,Y⟩ E
  have eq : b=c := congrFun E none
  subst c
  congr 1
  funext i
  have K := congrFun E (some i)
  cases b <;> simpa [polarBits] using K

@[simp] theorem polar_complement (b : Bool) (X : Mask I) :
    complementBits (polarBits b X)=polarBits (!b) X := by
  funext i
  cases i <;> cases b <;> simp [complementBits,polarBits]

@[simp] theorem polar_zero : polarBits false (zeroBits : Mask I)=zeroBits := by
  funext i
  cases i <;> rfl

@[simp] theorem polar_ones : polarBits true (zeroBits : Mask I)=oneBits := by
  funext i
  cases i <;> rfl

theorem separated_by_hit {Q A : Type*} (D : Machine Q A)
    (H : ∀ q r, (∀ X : Mask Q, Hit D X → X q=X r) → q=r) :
    Separates D := by
  intro q r E
  apply H
  intro X HX
  obtain ⟨w,W⟩ := HX
  rw [←W]
  exact E w

theorem hit_by_closed {Q A : Type*} (D : Machine Q A) (P : Mask Q → Prop)
    (seed : P D.final) (closed : ∀ X a, P X → P (pre D a X))
    (obtained : ∀ X, P X → Hit D X) (X : Mask Q) :
    Hit D X ↔ P X := by
  constructor
  · rintro ⟨w,rfl⟩
    induction w with
    | nil => exact seed
    | cons a w ih => exact closed _ a ih
  · exact obtained X

/-- The image of each letter has at most two elements. -/
def AtMostTwoImages {Q A : Type*} (D : Machine Q A) : Prop :=
  ∀ a, ∃ p q, ∀ x, D.step x a=p ∨ D.step x a=q

def HasRankTwoPair (n r : Nat) : Prop :=
  ∃ (Q A : Type) (_ : Fintype Q) (_ : Fintype A) (D : Machine Q A),
    Accessible D ∧ Separates D ∧ Nat.card Q=n ∧ Nat.card (Residual D)=r ∧
      AtMostTwoImages D

theorem HasRankTwoPair.forget {n r : Nat} (H : HasRankTwoPair n r) :
    HasSpectrumPair n r := by
  obtain ⟨Q,A,U,V,D,W,X,Y,Z,_⟩ := H
  exact ⟨Q,A,U,V,D,W,X,Y,Z⟩

section Lower

variable [Fintype I]
variable (S : Finset (Mask I)) (a : I)

def lowDFA : Machine (Option I) (S × I) where
  start := some a
  final := polarBits false (singletonBits a)
  step q z := if polarBits false z.1.val q then some z.2 else none

theorem low_hit_iff (Z : zeroBits ∈ S) (A : singletonBits a ∈ S) (X : Mask (Option I)) :
    Hit (lowDFA S a) X ↔ ∃ Y : S, X=polarBits false Y.val := by
  let D := lowDFA S a
  refine hit_by_closed D (fun Z => ∃ Y : S, Z=polarBits false Y.val) ⟨⟨singletonBits a,A⟩,rfl⟩ ?_ ?_ X
  · rintro X ⟨V,i⟩ ⟨Y,rfl⟩
    change ∃ T : S, (fun q => polarBits false Y.val
      (if polarBits false V.val q then some i else none))=polarBits false T.val
    cases K : Y.val i
    · refine ⟨⟨zeroBits,Z⟩,funext (fun q => ?_)⟩
      rw [polar_zero]
      cases E : polarBits false V.val q <;> simp [E,polarBits,K,zeroBits]
    · refine ⟨V,funext (fun q => ?_)⟩
      cases E : polarBits false V.val q <;> simp [E,polarBits,K]
  · rintro _ ⟨Y,rfl⟩
    refine ⟨[(Y,a)],funext (fun q => ?_)⟩
    change D.final (if polarBits false Y.val q then some a else none)=polarBits false Y.val q
    cases K : polarBits false Y.val q <;> simp [K,D,lowDFA,polarBits,singletonBits]

theorem low_spectrum (a : I) (Z : zeroBits ∈ S) (all : ∀ i : I, singletonBits i ∈ S) :
    HasRankTwoPair (Fintype.card I+1) S.card := by
  classical
  let D := lowDFA S a
  have acc : Accessible D := by
    intro q
    cases q with
    | none => exact ⟨[(⟨zeroBits,Z⟩,a)],rfl⟩
    | some i =>
      refine ⟨[(⟨singletonBits a,all a⟩,i)],?_⟩
      change (if decide (a=a) then some i else none)=some i
      simp
  have sep : Separates D := by
    apply separated_by_hit
    intro q r E
    have h (i : I) : Hit D (polarBits false (singletonBits i)) :=
      (low_hit_iff S a Z (all a) _).mpr ⟨⟨_,all i⟩,rfl⟩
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
    (fun Y => ⟨polarBits false Y.val,(low_hit_iff S a Z (all a) _).mpr ⟨Y,rfl⟩⟩) (by
    constructor
    · intro X Y E
      have K := @polar_injective I _ (false,X.val) (false,Y.val) (congrArg Subtype.val E)
      exact Subtype.ext (congrArg Prod.snd K)
    · intro X
      obtain ⟨Y,H⟩ := (low_hit_iff S a Z (all a) X.val).mp X.prop
      exact ⟨Y,Subtype.ext H.symm⟩)
  refine ⟨_,_,inferInstance,inferInstance,D,acc,sep,?_,?_,?_⟩
  · rw [Nat.card_eq_fintype_card,Fintype.card_option]
  · rw [←Nat.card_congr (residualEquiv D acc),←Nat.card_congr e,Nat.card_eq_fintype_card,
      Fintype.card_coe]
  · rintro ⟨Y,i⟩
    refine ⟨some i,none,fun x => ?_⟩
    change (if polarBits false Y.val x then some i else none)=some i ∨
      (if polarBits false Y.val x then some i else none)=none
    split <;> simp

end Lower

section Upper
variable [Fintype I]

abbrev PolarLetters (S : Finset (Mask I)) :=
  (Bool × ↥S) ⊕ Option I

def twoDFA (S : Finset (Mask I)) (seed : Mask (Option I)) (hi lo : Option I) :
    Machine (Option I) (PolarLetters S) where
  start := none
  final := seed
  step q c := match c with
    | .inl (b,X) => if polarBits b X.val q then hi else lo
    | .inr x => x

def Polar (S : Finset (Mask I)) (X : Mask (Option I)) : Prop :=
  ∃ (b : Bool) (Y : ↥S), X=polarBits b Y.val

theorem two_hit_iff (S : Finset (Mask I)) (seed : Mask (Option I)) (hi lo : Option I)
    (Z : zeroBits∈S) (H : seed hi=true) (L : seed lo=false) (X : Mask (Option I)) :
    Hit (twoDFA S seed hi lo) X ↔ X=seed ∨ Polar S X := by
  let D := twoDFA S seed hi lo
  have zeros : Polar S (zeroBits : Mask (Option I)) := ⟨false,⟨_,Z⟩,polar_zero.symm⟩
  have ones : Polar S (oneBits : Mask (Option I)) := ⟨true,⟨_,Z⟩,polar_ones.symm⟩
  refine hit_by_closed D (fun X => X=seed ∨ Polar S X) (Or.inl rfl) ?_ ?_ X
  · intro X c _
    right
    rcases c with ⟨b,Y⟩|q
    · cases H1 : X hi <;> cases H0 : X lo
      · have eq : pre D (.inl (b,Y)) X=zeroBits := by
          funext q
          change X (if polarBits b Y.val q then hi else lo)=false
          split <;> assumption
        rwa [eq]
      · refine ⟨!b,Y,?_⟩
        rw [←polar_complement]
        funext q
        change X (if polarBits b Y.val q then hi else lo)=!(polarBits b Y.val q)
        cases K : polarBits b Y.val q <;> simp [K,H1,H0]
      · refine ⟨b,Y,?_⟩
        funext q
        change X (if polarBits b Y.val q then hi else lo)=polarBits b Y.val q
        cases K : polarBits b Y.val q <;> simp [K,H1,H0]
      · have eq : pre D (.inl (b,Y)) X=oneBits := by
          funext q
          change X (if polarBits b Y.val q then hi else lo)=true
          split <;> assumption
        rwa [eq]
    · cases K : X q
      · exact (show pre D (.inr q) X=zeroBits from funext (fun _ => K))  |>.symm ▸ zeros
      · exact (show pre D (.inr q) X=oneBits from funext (fun _ => K))  |>.symm ▸ ones
  · rintro X (rfl|⟨b,Y,rfl⟩)
    · exact ⟨[],rfl⟩
    · refine ⟨[.inl (b,Y)],funext (fun q => ?_)⟩
      change seed (if polarBits b Y.val q then hi else lo)=polarBits b Y.val q
      cases K : polarBits b Y.val q <;> simp [K,H,L]

theorem two_spectrum (S : Finset (Mask I)) (seed : Mask (Option I)) (hi lo : Option I)
    (Z : zeroBits∈S) (H : seed hi=true) (L : seed lo=false)
    (sep : ∀ q r : Option I, (∀ X, (X=seed ∨ Polar S X) → X q=X r) → q=r)
    (extra : Nat) (ex : (extra=0 ∧ Polar S seed) ∨ (extra=1 ∧ ¬Polar S seed)) :
    HasRankTwoPair (Fintype.card I+1) (2*S.card+extra) := by
  classical
  let D := twoDFA S seed hi lo
  have E (X) := two_hit_iff S seed hi lo Z H L X
  have acc : Accessible D := fun q => ⟨[.inr q],rfl⟩
  have sepa : Separates D :=
    separated_by_hit D (fun q r h => sep q r (fun X hx => h X ((E X).mpr hx)))
  let f (x : Bool × ↥S) : {X // Hit D X} :=
    ⟨polarBits x.1 x.2.val,(E _).mpr (Or.inr ⟨x.1,x.2,rfl⟩)⟩
  have FI : Function.Injective f := by
    intro x y J
    have eq := @polar_injective I _ (x.1,x.2.val) (y.1,y.2.val) (congrArg Subtype.val J)
    exact Prod.ext (congrArg (fun z : Bool × Mask I => z.1) eq) (Subtype.ext (congrArg (fun z : Bool × Mask I => z.2) eq))
  refine ⟨_,_,inferInstance,inferInstance,D,acc,sepa,by rw [Nat.card_eq_fintype_card,
    Fintype.card_option],?_,?_⟩
  swap
  · rintro (⟨b,Y⟩|q)
    · refine ⟨hi,lo,fun x => ?_⟩
      change (if polarBits b Y.val x then hi else lo)=hi ∨
        (if polarBits b Y.val x then hi else lo)=lo
      split <;> simp
    · exact ⟨q,q,fun _ => Or.inl rfl⟩
  rw [←Nat.card_congr (residualEquiv D acc)]
  rcases ex with ⟨rfl,A⟩|⟨rfl,N⟩
  · have V : Function.Surjective f := by
      intro X
      have C : Polar S X.val := ((E X.val).mp X.prop).elim (fun Q => Q.symm ▸ A) id
      obtain ⟨b,Y,W⟩ := C
      exact ⟨(b,Y),Subtype.ext W.symm⟩
    rw [←Nat.card_congr (Equiv.ofBijective f ⟨FI,V⟩),Nat.card_prod,Nat.card_eq_fintype_card (α:= ↥S),
      Fintype.card_coe]
    simp
  · let g : (Bool × ↥S) ⊕ Unit → {X // Hit D X} := Sum.elim f (fun _ => ⟨seed,⟨[],rfl⟩⟩)
    have B : Function.Bijective g := by
      constructor
      · rintro (u|⟨⟩) (v|⟨⟩) W
        · exact congrArg Sum.inl (FI W)
        · exact (N ⟨u.1,u.2,(congrArg Subtype.val W).symm⟩).elim
        · exact (N ⟨v.1,v.2,congrArg Subtype.val W⟩).elim
        · rfl
      · intro X
        rcases (E X.val).mp X.prop with W|⟨b,Y,W⟩
        · exact ⟨.inr (),Subtype.ext W.symm⟩
        · exact ⟨.inl (b,Y),Subtype.ext W.symm⟩
    rw [←Nat.card_congr (Equiv.ofBijective g B),Nat.card_sum,Nat.card_prod,
      Nat.card_eq_fintype_card (α:= ↥S),Fintype.card_coe]
    simp

end Upper
end ReversalFormal.AlphabetReversal
