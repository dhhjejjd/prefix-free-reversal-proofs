import ReversalFormal.AlphabetReversal

namespace ReversalFormal.AlphabetReversal

variable {Q A : Type*}

def Separates (D : Machine Q A) : Prop :=
  ∀ q r, (∀ w, D.final (run D q w)=D.final (run D r w)) → q=r

def SourceResidual (D : Machine Q A) :=
  {X : List A → Bool // ∃ w : List A, (fun v => D.final (run D D.start (w++v)))=X}

noncomputable def sourceResidualEquiv (D : Machine Q A) (H : Accessible D) (J : Separates D) :
    Q ≃ SourceResidual D :=
  Equiv.ofBijective (fun q => ⟨fun w => D.final (run D q w),by
    obtain ⟨w,W⟩ := H q
    exact ⟨w,funext (fun v => by rw [run_append,W])⟩⟩) (by
    constructor
    · exact fun q r E => J q r (congrFun (congrArg Subtype.val E))
    · rintro ⟨Y,w,W⟩
      exact ⟨run D D.start w,Subtype.ext (funext (fun v => by
        change D.final (run D (run D D.start w) v)=Y v
        rw [←run_append,congrFun W v]))⟩)

def reversedMachine (D : Machine Q A) : Machine {X // Hit D X} A where
  start := ⟨D.final,⟨[],rfl⟩⟩
  step X a := ⟨pre D a X.val,X.prop.word [a]⟩
  final X := X.val D.start

theorem reversedMachine_run (D : Machine Q A) (X : {X // Hit D X}) (w : List A) :
    (run (reversedMachine D) X w).val=applyWord D w.reverse X.val := by
  induction w generalizing X with
  | nil => rfl
  | cons a w ih =>
    change (run (reversedMachine D) ((reversedMachine D).step X a) w).val=_
    rw [ih,List.reverse_cons,applyWord_append]
    rfl

theorem reversedMachine_accessible (D : Machine Q A) : Accessible (reversedMachine D) := by
  rintro ⟨X,w,W⟩
  exact ⟨w.reverse,Subtype.ext (by rw [reversedMachine_run,List.reverse_reverse]; exact W)⟩

theorem reversedMachine_separates (D : Machine Q A) (H : Accessible D) :
    Separates (reversedMachine D) := by
  intro X Y E
  apply Subtype.ext
  apply view_inj D H
  funext w
  have W := E w
  change (run (reversedMachine D) X w).val D.start =
      (run (reversedMachine D) Y w).val D.start at W
  rw [reversedMachine_run,reversedMachine_run] at W
  exact W

theorem doubleReverseLanguage (D : Machine Q A) (w : List A) :
    reverseLanguage (reversedMachine D) w=D.final (run D D.start w) := by
  change (run (reversedMachine D) (reversedMachine D).start w.reverse).val D.start = _
  rw [reversedMachine_run,List.reverse_reverse]
  rfl

def doubleReverseResidual (D : Machine Q A) : Residual (reversedMachine D) ≃ SourceResidual D := by
  unfold Residual SourceResidual
  exact Equiv.subtypeEquivRight (by intro L; simp only [doubleReverseLanguage])

def HasSpectrumPair (n r : Nat) : Prop :=
  ∃ (Q A : Type) (_ : Fintype Q) (_ : Fintype A) (D : Machine Q A),
    Accessible D ∧ Separates D ∧ Nat.card Q=n ∧ Nat.card (Residual D)=r

theorem spectrumPair_swap {n r : Nat} (P : HasSpectrumPair n r) : HasSpectrumPair r n := by
  classical
  obtain ⟨Q,A,fQ,fA,D,H,J,N,R⟩ := P
  letI : Fintype Q := fQ
  letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Q → Bool // Hit D X})
  exact ⟨_,A,inferInstance,fA,reversedMachine D,reversedMachine_accessible D,
    reversedMachine_separates D H,(Nat.card_congr (residualEquiv D H)).trans R,
    (Nat.card_congr (doubleReverseResidual D)).trans ((Nat.card_congr (sourceResidualEquiv D H J)).symm.trans N)⟩

theorem spectrumPair_upper {n r : Nat} (P : HasSpectrumPair n r) : r≤2^n := by
  obtain ⟨Q,A,fQ,_,D,H,_,N,R⟩ := P
  letI : Fintype Q := fQ
  rw [←R,←N,←Nat.card_congr (residualEquiv D H)]
  have T := Nat.card_le_card_of_injective (Subtype.val : {X // Hit D X} → Mask Q) Subtype.val_injective
  rwa [Nat.card_fun,show Nat.card Bool=2 by simp] at T

theorem spectrumPair_pos {n r : Nat} (P : HasSpectrumPair n r) : 0<n := by
  obtain ⟨Q,A,fQ,_,D,_,_,N,_⟩ := P
  letI : Fintype Q := fQ
  letI : Nonempty Q := ⟨D.start⟩
  rw [←N,Nat.card_eq_fintype_card]
  exact Fintype.card_pos

theorem spectrumPair_one {r : Nat} (P : HasSpectrumPair 1 r) : r=1 := by
  classical
  obtain ⟨Q,A,fQ,_,D,H,_,N,R⟩ := P
  letI : Fintype Q := fQ
  have nc : Fintype.card Q=1 := by simpa only [Nat.card_eq_fintype_card] using N
  have S : ∀ q r : Q, q=r := (Fintype.card_le_one_iff.mp nc.le)
  have J (X : {X // Hit D X}) : X.val=D.final := by
    obtain ⟨w,W⟩ := X.prop
    funext q
    rw [←W]
    exact congrArg D.final (S _ _)
  have E : {X // Hit D X} ≃ Unit :=
    ⟨fun _ => (),fun _ => ⟨D.final,⟨[],rfl⟩⟩,fun X => Subtype.ext (J X).symm,fun _ => rfl⟩
  rw [←R,←Nat.card_congr (residualEquiv D H),Nat.card_congr E]
  simp

theorem one_pair : HasSpectrumPair 1 1 := by
  let D : Machine Unit Unit := ⟨(),fun _ _ => (),fun _ => false⟩
  have H : Accessible D := fun ⟨⟩ => ⟨[],rfl⟩
  have J : Separates D := fun ⟨⟩ ⟨⟩ _ => rfl
  have L : {X // Hit D X} ≃ Unit :=
    ⟨fun _ => (),fun _ => ⟨D.final,⟨[],rfl⟩⟩,by
      rintro ⟨X,w,W⟩
      apply Subtype.ext
      funext q
      change false=X q
      exact (congrFun W q),fun _ => rfl⟩
  exact ⟨Unit,Unit,inferInstance,inferInstance,D,H,J,by simp,
    by rw [←Nat.card_congr (residualEquiv D H),Nat.card_congr L]; simp⟩

end ReversalFormal.AlphabetReversal
