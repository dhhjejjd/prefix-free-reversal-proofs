import ReversalFormal.ExactReach
import Mathlib.SetTheory.Cardinal.Finite

namespace ReversalFormal.CoprimeThree
open ReversalFormal

def posEquiv (m : Nat) : Pos m ≃ (Long m ⊕ (Short ⊕ (Unit ⊕ Unit))) where
  toFun
    | .long x => .inl x
    | .short x => .inr (.inl x)
    | .finish => .inr (.inr (.inl ()))
    | .dead => .inr (.inr (.inr ()))
  invFun
    | .inl x => .long x
    | .inr (.inl x) => .short x
    | .inr (.inr (.inl _)) => .finish
    | .inr (.inr (.inr _)) => .dead
  left_inv := by intro q; cases q <;> rfl
  right_inv := by rintro (x|x|x|x) <;> rfl

noncomputable instance fintypePos (m : Nat) : Fintype (Pos m) :=
  Fintype.ofEquiv _ (posEquiv m).symm

theorem source_card (P : Spec m) :
    Nat.card (Residuals (accepts (machine P))) = m+6 := by
  rw [←Nat.card_congr (eOfIso (sourceMinimal P)), Nat.card_congr (posEquiv m)]
  simp [Nat.card_sum, Nat.add_assoc]

def GoodLong (P : Spec m) := { L : LongMask m // Good P (Tape.asMask ⟨L,fun _=>false⟩) }

theorem good_independent (P : Spec m) (T : Tape m) :
    Good P T.asMask ↔ Good P (Tape.asMask ⟨T.long,fun _=>false⟩) := by
  rfl

def fromMask (X : Mask (Pos m)) : Tape m :=
  ⟨fun x=>X (.long x),fun j=>X (.short j)⟩

theorem fromMask_eq {X : Mask (Pos m)} (core : CoreOnly X) : (fromMask X).asMask=X := by
  funext x
  cases x with
  | long x => rfl
  | short x => rfl
  | finish => exact core.1.symm
  | dead => exact core.2.symm

def goodCoreEquiv (P : Spec m) : GoodCore P ≃ (GoodLong P × (Short→Bool)) where
  toFun X :=
    ⟨⟨(fromMask X.1).long, (good_independent P (fromMask X.1)).1
      ((fromMask_eq X.2.1).symm ▸ X.2.2)⟩,(fromMask X.1).short⟩
  invFun Y :=
    ⟨(Tape.mk Y.1.1 Y.2).asMask,
      tape_core _, (good_independent P _).2 Y.1.2⟩
  left_inv X := Subtype.ext (fromMask_eq X.2.1)
  right_inv X := rfl

theorem forgetUpper_injective (P : Spec m) :
    Function.Injective (forgetUpper P) := by
  intro X Y h
  cases X with
  | inl x => cases Y with
    | inl y => cases x; cases y; rfl
    | inr y => contradiction
  | inr x => cases Y with
    | inl y => contradiction
    | inr y =>
      have v : some x.val=some y.val := h
      exact congrArg (fun z : GoodCore P => Sum.inr (α:=Unit) z)
        (Subtype.ext (Option.some.inj v))

theorem liftUpper_surj (P : Spec m) (hc : (m+1)%3≠0) :
    Function.Surjective (liftUpper P) := by
  intro s
  cases s with
  | inl u =>
    let q : Reached (machine P) := ⟨isFinal,⟨[],rfl⟩⟩
    refine ⟨q, ?_⟩
    apply forgetUpper_injective P
    rw [forget_lift]
    simp [rawUpper,q,forgetUpper]
  | inr X =>
    have ne : X.val≠isFinal := by
      intro eq
      have f := X.2.1.1
      rw [eq] at f
      contradiction
    have gd : Good P (fromMask X.val).asMask := by
      rw [fromMask_eq X.2.1]
      exact X.2.2
    obtain ⟨w,hw⟩ := good_reachable P hc (fromMask X.val) gd
    have wr : play (machine P) (machine P).final w=X.val :=
      hw.trans (fromMask_eq X.2.1)
    let q : Reached (machine P) := ⟨X.val,⟨w,wr⟩⟩
    refine ⟨q, ?_⟩
    have hq : q.val≠isFinal := ne
    apply forgetUpper_injective P
    rw [forget_lift]
    simp [rawUpper,q,forgetUpper,ne]

noncomputable def modelOfReverse (P : Spec m) (hc : (m+1)%3≠0) :
    Residuals (reverseLang (accepts (machine P))) ≃ ResidualUpper P :=
  (eOfIso (reversedResiduals P)).symm.trans
    (Equiv.ofBijective _ ⟨liftUpper_inj P, liftUpper_surj P hc⟩)

noncomputable instance goodCoreFinite (P : Spec m) : Fintype (GoodCore P) := by
  classical
  unfold GoodCore
  infer_instance

noncomputable instance goodLongFinite (P : Spec m) : Fintype (GoodLong P) := by
  classical
  unfold GoodLong
  infer_instance

/-- End-to-end state count for the actual arbitrary-permutation
coprime three-ring DFA (no chain). The long side is precisely the type of
masks avoiding the concrete traps, not a reachability oracle. -/
theorem reverse_card (P : Spec m) (hc : (m+1)%3≠0) :
    Nat.card (Residuals (reverseLang (accepts (machine P)))) =
      1+8*Nat.card (GoodLong P) := by
  rw [Nat.card_congr (modelOfReverse P hc)]
  unfold ResidualUpper
  rw [Nat.card_sum,Nat.card_congr (goodCoreEquiv P),Nat.card_prod,Nat.card_fun]
  simp [Nat.mul_comm]

#print axioms source_card
#print axioms modelOfReverse
#print axioms reverse_card

end ReversalFormal.CoprimeThree
