import ReversalFormal.Anchors
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ReversalFormal.CoprimeThree
open ReversalFormal
open scoped BigOperators

def eOfIso (P : ProofIso A B) : A ≃ B :=
  ⟨P.toFun,P.invFun,P.left_inv,P.right_inv⟩

def turnEquiv (x : Nat) {k : Nat} (hk : k≤3*(x+1)) : Equiv.Perm (Long x) where
  toFun l := turn l k
  invFun l := turn l (3*(x+1)-k)
  left_inv l := back_front_long l hk
  right_inv l := by
    apply turn_inj (3*(x+1)-k)
    rw [back_front_long _ hk]

def localizedPerm (P : Spec m) {k : Nat} (hk : k≤3*(m+1)) :
    Equiv.Perm (Long m) :=
  ((turnEquiv m hk).symm.trans (eOfIso P.perm)).trans (turnEquiv m hk)

@[simp] theorem localizedPerm_value (P : Spec m) {k : Nat} (hk : k≤3*(m+1)) (x : Long m) :
    localizedPerm P hk x=relabelLong P k x := rfl

theorem localized_fixes (P : Spec m) {k : Nat} (hk : k≤3*(m+1)) :
    localizedPerm P hk (turn 0 k) = turn 0 k := by
  rw [localizedPerm_value]
  unfold relabelLong
  rw [back_front_long 0 hk,P.fixes_zero]

theorem localized_pivot (P : Spec m) {k : Nat} (hk : k≤3*(m+1)) :
    localizedPerm P hk (turn P.pivot k) = turn (P.perm.toFun P.pivot) k := by
  rw [localizedPerm_value]
  unfold relabelLong
  rw [back_front_long _ hk]

def onBit (b : Bool) : Nat := if b=true then 1 else 0
def longWeight (T : Tape m) : Nat := ∑ x, onBit (T.long x)
def shortWeight (T : Tape m) : Nat := ∑ x, onBit (T.short x)
def weight (T : Tape m) : Nat := longWeight T+shortWeight T

theorem sum_simple_update {A : Type} [Fintype A] [DecidableEq A] (f : A→Bool) (a : A) (b : Bool) :
    (∑ x, onBit (Function.update f a b x)) + onBit (f a) =
    (∑ x, onBit (f x)) + onBit b := by
  have old := Finset.sum_erase_add (Finset.univ : Finset A) (fun x => onBit (f x))
    (a:=a) (Finset.mem_univ a)
  have new := Finset.sum_erase_add (Finset.univ : Finset A)
    (fun x => onBit (Function.update f a b x)) (a:=a) (Finset.mem_univ a)
  have same :
    (∑ x ∈ (Finset.univ : Finset A).erase a, onBit (Function.update f a b x)) =
      ∑ x ∈ (Finset.univ : Finset A).erase a, onBit (f x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Function.update_of_ne ((Finset.mem_erase.mp hx).1)]
  rw [Function.update_self,same] at new
  omega

def inverseTape (T : Tape m) (e : Equiv.Perm (Long m)) (y : Long m) (j j' : Short) : Tape m :=
  ⟨Function.update (fun x => T.long (e.symm x)) (e y) (T.short j),
   Function.update (Function.update T.short j (T.long y)) j' false⟩

theorem inverseWeight (T : Tape m) (e : Equiv.Perm (Long m)) (y : Long m) (j j' : Short)
    (diff : j'≠j) (same : T.short j=T.short j') :
    weight (inverseTape T e y j j') + onBit (T.short j) = weight T ∧
    longWeight (inverseTape T e y j j') + onBit (T.long y) =
      longWeight T + onBit (T.short j) := by
  have hl := sum_simple_update (fun x => T.long (e.symm x)) (e y) (T.short j)
  have lu : (∑ x, onBit (T.long (e.symm x))) = longWeight T :=
    e.symm.sum_comp (fun x => onBit (T.long x))
  rw [Equiv.symm_apply_apply,lu] at hl
  have hs1 := sum_simple_update T.short j (T.long y)
  have hs2 := sum_simple_update (Function.update T.short j (T.long y)) j' false
  rw [Function.update_of_ne diff] at hs2
  have hz : onBit false = 0 := rfl
  rw [hz,←same] at hs2
  change longWeight (inverseTape T e y j j') + _ = _ at hl
  change shortWeight (inverseTape T e y j j') + _ = _ at hs2
  change (∑ x, onBit (Function.update T.short j (T.long y) x)) + _ = shortWeight T + _ at hs1
  unfold weight
  constructor <;> omega

theorem localGate_inverse (P : Spec m) {k : Nat} (hk : k≤3*(m+1)) (T : Tape m)
    (hole : T.long (turn 0 k)=false)
    (same : T.short (turn 0 k)=T.short (turn 1 k)) :
    localGate P k (inverseTape T (localizedPerm P hk) (turn P.pivot k) (turn 0 k) (turn 1 k)) = T := by
  let e := localizedPerm P hk
  let y := turn P.pivot k
  let j : Short := turn 0 k
  let j' : Short := turn 1 k
  have diff : j'≠j := fun eq => by have h := turn_inj k eq; contradiction
  apply Tape.asMask_inj
  funext pos
  cases pos with
  | long x =>
    change (localGate P k (inverseTape T e y j j')).long x = T.long x
    rw [localGate_long P hk]
    change (if x=turn 0 k then false else if x=y then (inverseTape T e y j j').short j
      else (inverseTape T e y j j').long (e x)) = _
    by_cases h1 : x=turn 0 k
    · simp [h1,hole]
    · by_cases h2 : x=y
      · subst x
        simp [h1,inverseTape,Function.update_of_ne (Ne.symm diff)]
      · simp [h1,h2,inverseTape]
  | short x =>
    change (localGate P k (inverseTape T e y j j')).short x = T.short x
    rw [localGate_short P hk,←localized_pivot P hk]
    change (if x=j∨x=j' then (inverseTape T e y j j').long (e y)
       else (inverseTape T e y j j').short x)=_
    by_cases h : x=j
    · subst x; simp [inverseTape]
    · by_cases h' : x=j'
      · subst x; simpa [inverseTape] using same
      · simp [h,h',inverseTape]
  | finish => rfl
  | dead => rfl

theorem inverse_hole (P : Spec m) {k : Nat} (hk : k≤3*(m+1)) (T : Tape m)
    (hole : T.long (turn 0 k)=false) :
    (inverseTape T (localizedPerm P hk) (turn P.pivot k) (turn 0 k) (turn 1 k)).long
      (turn 0 k)=false := by
  let e := localizedPerm P hk
  have fix : e (turn 0 k)=turn 0 k := localized_fixes P hk
  have yn : turn 0 k ≠ e (turn P.pivot k) := by
    intro eq
    have hh := turn_inj k (e.injective (fix.trans eq))
    exact P.pivot_ne_zero hh.symm
  have inv : e.symm (turn 0 k)=turn 0 k := by
    exact (congrArg e.symm fix.symm).trans (Equiv.symm_apply_apply e _)
  change Function.update (fun x => T.long (e.symm x)) (e (turn P.pivot k)) (T.short (turn 0 k)) (turn 0 k)=false
  rw [Function.update_of_ne yn, inv, hole]

#print axioms inverseWeight
#print axioms localGate_inverse
#print axioms inverse_hole
end ReversalFormal.CoprimeThree
