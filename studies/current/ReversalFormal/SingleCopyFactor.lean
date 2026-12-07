import ReversalFormal.SpectrumDuality
import Mathlib.GroupTheory.OrderOfElement

namespace ReversalFormal.AlphabetReversal

variable {Q : Type*} [DecidableEq Q]

def copyMove (jump : Q → Q) (i : Q) (X : Mask Q) : Mask Q :=
  fun q => if q=i then X (jump q) else X q

def spinMask (P : Equiv.Perm Q) (k : Nat) (X : Mask Q) : Mask Q :=
  fun q => X ((P^k) q)

def copyMachine (P : Equiv.Perm Q) (jump : Q → Q) (anchor : Q) (F : Mask Q) :
    Machine Q Bool :=
  ⟨anchor,fun q b => if b then P q else if q=anchor then jump q else q,F⟩

def CopyStep (jump : Q → Q) (X Y : Mask Q) : Prop := ∃ i, copyMove jump i X=Y

abbrev CopyReach (jump : Q → Q) := Relation.ReflTransGen (CopyStep jump)

theorem spinMask_zero (P : Equiv.Perm Q) (X : Mask Q) : spinMask P 0 X=X := by
  funext q
  simp [spinMask,Equiv.Perm.one_apply]

theorem spinMask_add (P : Equiv.Perm Q) (i j : Nat) (X : Mask Q) :
    spinMask P i (spinMask P j X)=spinMask P (j+i) X := by
  funext q
  simp [spinMask,pow_add,Equiv.Perm.mul_apply]

theorem pow_jump_comm (P : Equiv.Perm Q) (jump : Q → Q)
    (H : ∀ x, P (jump x)=jump (P x)) (k : Nat) (x : Q) :
    (P^k) (jump x)=jump ((P^k) x) := by
  induction k with
  | zero => simp [Equiv.Perm.one_apply]
  | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,ih,H]

theorem spin_copy_comm (P : Equiv.Perm Q) (jump : Q → Q)
    (H : ∀ x, P (jump x)=jump (P x)) (k : Nat) (i : Q) (X : Mask Q) :
    spinMask P k (copyMove jump i X)=copyMove jump ((P^k).symm i) (spinMask P k X) := by
  funext q
  have E : (P^k) q=i ↔ q=(P^k).symm i :=
    ⟨fun e => (P^k).injective (e.trans ((P^k).apply_symm_apply _).symm),
      fun e => e.symm ▸ (P^k).apply_symm_apply _⟩
  change (if (P^k) q=i then X (jump ((P^k) q)) else X ((P^k) q)) =
    if q=(P^k).symm i then X ((P^k) (jump q)) else X ((P^k) q)
  rw [pow_jump_comm P jump H]
  by_cases C : q=(P^k).symm i <;> simp [E.mpr,E,C]

theorem spin_copy_path (P : Equiv.Perm Q) (jump : Q → Q)
    (H : ∀ x, P (jump x)=jump (P x)) (k : Nat) {X Y : Mask Q}
    (C : CopyReach jump X Y) :
    CopyReach jump (spinMask P k X) (spinMask P k Y) := by
  induction C with
  | refl => exact .refl
  | tail _ e ih =>
    obtain ⟨i,rfl⟩ := e
    exact ih.tail ⟨(P^k).symm i,(spin_copy_comm P jump H k i _).symm⟩

theorem copyMachine_ticks_run (P : Equiv.Perm Q) (jump : Q → Q) (anchor : Q)
    (F : Mask Q) (k : Nat) (q : Q) :
    run (copyMachine P jump anchor F) q (List.replicate k true)=(P^k) q := by
  induction k generalizing q with
  | zero => simp [run,Equiv.Perm.one_apply]
  | succ k ih =>
    rw [List.replicate_succ]
    change run (copyMachine P jump anchor F) (P q) (List.replicate k true)=_
    rw [ih,pow_succ,Equiv.Perm.mul_apply]

theorem copyMachine_real_spin (P : Equiv.Perm Q) (jump : Q → Q) (anchor : Q)
    (F X : Mask Q) (k : Nat) :
    applyWord (copyMachine P jump anchor F) (List.replicate k true) X=spinMask P k X := by
  funext q
  exact congrArg X (copyMachine_ticks_run P jump anchor F k q)

theorem copyMachine_one_copy (P : Equiv.Perm Q) (jump : Q → Q) (anchor : Q)
    (F X : Mask Q) : pre (copyMachine P jump anchor F) false X=copyMove jump anchor X := by
  funext q
  by_cases H : q=anchor <;> simp [pre,applyWord,run,copyMachine,copyMove,H]

theorem copyMachine_actual_at [Fintype Q] (P : Equiv.Perm Q) (jump : Q → Q)
    (anchor : Q) (F : Mask Q) (H : ∀ x, P (jump x)=jump (P x))
    (all : ∀ x, ∃ k : Nat, (P^k) anchor=x) (X : Mask Q) (i : Q)
    (R : Hit (copyMachine P jump anchor F) X) : Hit (copyMachine P jump anchor F) (copyMove jump i X) := by
  let D := copyMachine P jump anchor F
  obtain ⟨j,J⟩ := all i
  let u := j%orderOf P
  let k := orderOf P-u
  have Pos := orderOf_pos P
  have wk : k+u=orderOf P := Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ Pos))
  have sp : spinMask P u (spinMask P k X)=X := by
    rw [spinMask_add,wk]
    funext q
    simp [spinMask,pow_orderOf_eq_one,Equiv.Perm.one_apply]
  have pu : (P^u) anchor=i := by change (P^(j%orderOf P)) anchor=i; rw [pow_mod_orderOf P j]; exact J
  have pk : (P^k).symm anchor=i := by
    apply (P^k).injective
    rw [Equiv.apply_symm_apply,←pu,←Equiv.Perm.mul_apply,←pow_add,wk,pow_orderOf_eq_one]
    rfl
  have s : Hit D (spinMask P k X) :=
    (copyMachine_real_spin P jump anchor F X k) ▸ R.word (List.replicate k true)
  have r : Hit D (copyMove jump anchor (spinMask P u X)) := by
    have z : Hit D (spinMask P u X) :=
      (copyMachine_real_spin P jump anchor F X u) ▸ R.word (List.replicate u true)
    have h : Hit D (pre D false (spinMask P u X)) := z.word [false]
    exact (copyMachine_one_copy P jump anchor F _) ▸ h
  have qr : Hit D (spinMask P k (copyMove jump anchor (spinMask P u X))) :=
    (copyMachine_real_spin P jump anchor F _ k) ▸ r.word (List.replicate k true)
  rw [spin_copy_comm P jump H,pk,spinMask_add,show u+k=orderOf P by omega] at qr
  have E : spinMask P (orderOf P) X=X := by
    funext q
    simp [spinMask,pow_orderOf_eq_one,Equiv.Perm.one_apply]
  rwa [E] at qr

theorem copyMachine_factor [Fintype Q] (P : Equiv.Perm Q) (jump : Q → Q)
    (anchor : Q) (F : Mask Q) (H : ∀ x, P (jump x)=jump (P x))
    (all : ∀ x, ∃ k : Nat, (P^k) anchor=x) (X : Mask Q) :
    Hit (copyMachine P jump anchor F) X ↔ ∃ k, CopyReach jump (spinMask P k F) X := by
  let D := copyMachine P jump anchor F
  constructor
  · rintro ⟨w,rfl⟩
    induction w with
    | nil => exact ⟨0,(spinMask_zero P F).symm ▸ Relation.ReflTransGen.refl⟩
    | cons a w ih =>
      obtain ⟨k,K⟩ := ih
      cases a
      · exact ⟨k,K.tail ⟨anchor,(copyMachine_one_copy P jump anchor F _).symm⟩⟩
      · have T := spin_copy_path P jump H 1 K
        rw [spinMask_add] at T
        refine ⟨k+1,?_⟩
        exact (show spinMask P 1 (applyWord D w F)=applyWord D (true::w) F by
          funext q
          simp [spinMask,applyWord,run,copyMachine,D,pow_one]) ▸ T
  · rintro ⟨k,K⟩
    induction K with
    | refl => exact ⟨List.replicate k true,copyMachine_real_spin P jump anchor F F k⟩
    | tail _ e ih =>
      obtain ⟨i,rfl⟩ := e
      exact copyMachine_actual_at P jump anchor F H all _ _ ih

theorem copyMachine_accessible (P : Equiv.Perm Q) (jump : Q → Q)
    (anchor : Q) (F : Mask Q) (all : ∀ x, ∃ k : Nat, (P^k) anchor=x) :
    Accessible (copyMachine P jump anchor F) := by
  intro q
  obtain ⟨k,K⟩ := all q
  exact ⟨List.replicate k true,(copyMachine_ticks_run P jump anchor F k anchor).trans K⟩

end ReversalFormal.AlphabetReversal
