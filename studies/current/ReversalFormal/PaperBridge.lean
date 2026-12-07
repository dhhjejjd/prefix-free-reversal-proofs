import ReversalFormal.Count

namespace ReversalFormal.CoprimeThree
open ReversalFormal

/-- The block through x is its orbit under addition of the pivot.
In the cyclic chart this is exactly x + ⟨a⟩. -/
def UnionOfPivotOrbits (P : Spec m) (U : Region m) : Prop :=
  ∀ x, U x → ∀ n : Nat, U (turn x (n*P.pivot.val))

theorem pivot_closed_iff (P : Spec m) (U : Region m) :
    (∀ x, U x → U (turn x P.pivot.val)) ↔ UnionOfPivotOrbits P U := by
  constructor
  · intro c x hx n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Nat.succ_mul,←turn_add]
      exact c _ ih
  · intro c x hx
    simpa using c x hx 1

theorem trap_local_forward (P : Spec m) {F : Region m→Prop} (tr : ActualTrap P F)
    {U : Region m} (hu : F U) {k : Nat} (hk : k≤3*(m+1)) (zero : U (turn 0 k)) :
    F (push (localizedPerm P hk) U) := by
  let t := turnEquiv m hk
  let e := eOfIso P.perm
  have hp : F (push t.symm U) := trap_turnEquiv_inverse P tr hu hk
  have hz : push t.symm U 0 := zero
  have mid : F (push e (push t.symm U)) := by
    rw [push_eq_image]
    exact tr.zeroAnchor _ hp hz
  exact trap_turnEquiv P tr mid hk

/-- This is the paper's family with all rotations and every anchored
permutation and inverse. k gives the translated anchor turn 0 k.
The range 0..3ℓ includes a representative of every long coordinate. -/
structure PaperTrap (P : Spec m) (F : Region m→Prop) : Prop where
  proper : ∀ U, F U → ∃ x, ¬ U x
  unions : ∀ U, F U → UnionOfPivotOrbits P U
  allRotations : ∀ U, F U → ∀ k, F (image (fun x=>turn x k) U)
  allAnchors : ∀ U, F U → ∀ k (hk : k≤3*(m+1)), U (turn 0 k) →
     F (push (localizedPerm P hk) U) ∧ F (push (localizedPerm P hk).symm U)

theorem localized_zero (P : Spec m) :
    localizedPerm P (k:=0) (by omega) = eOfIso P.perm := by
  ext x
  rw [localizedPerm_value]
  unfold relabelLong
  have back := back_front_long x (k:=0) (by omega)
  simp only [turn_zero, Nat.sub_zero] at back
  rw [Nat.sub_zero, back,turn_zero]
  rfl

theorem actualTrap_iff_paperTrap (P : Spec m) (F : Region m→Prop) :
    ActualTrap P F ↔ PaperTrap P F := by
  constructor
  · intro h
    refine ⟨h.proper, fun U hu => (pivot_closed_iff P U).1 (h.closed U hu),
      fun _ hu k => trap_on_turn P h hu k, ?_⟩
    intro U hu k hk zero
    exact ⟨trap_local_forward P h hu hk zero,trap_local_inverse P h hu hk zero⟩
  · intro h
    refine ⟨h.proper, fun U hu => (pivot_closed_iff P U).2 (h.unions U hu),
      fun U hu => h.allRotations U hu 1, ?_⟩
    intro U hu zero
    have e := (h.allAnchors U hu 0 (by omega) (by simpa using zero)).1
    rw [localized_zero P,push_eq_image] at e
    exact e

def PaperGoodLong (P : Spec m) := {L : LongMask m //
  ¬ ∃ F : Region m→Prop, PaperTrap P F ∧ ∃ U, F U ∧ ∀ x, L x=false → U x}

theorem goodLong_paper (P : Spec m) (L : LongMask m) :
    Good P (Tape.asMask ⟨L,fun _=>false⟩) ↔
      ¬ ∃ F : Region m→Prop, PaperTrap P F ∧ ∃ U, F U ∧ ∀ x, L x=false → U x := by
  unfold Good
  simp_rw [actualTrap_iff_paperTrap]
  rfl

def goodLongPaperEquiv (P : Spec m) : GoodLong P ≃ PaperGoodLong P where
  toFun L := ⟨L.val,(goodLong_paper P L.val).1 L.property⟩
  invFun L := ⟨L.val,(goodLong_paper P L.val).2 L.property⟩
  left_inv L := rfl
  right_inv L := rfl

/-- Final end-to-end version: the analytic condition is the paper's
obstruction family itself, not a postulated gate or subset oracle. -/
theorem reverse_card_paper (P : Spec m) (hc : (m+1)%3≠0) :
     Nat.card (Residuals (reverseLang (accepts (machine P)))) =
       1+8*Nat.card (PaperGoodLong P) := by
  rw [reverse_card P hc,Nat.card_congr (goodLongPaperEquiv P)]

#print axioms actualTrap_iff_paperTrap
#print axioms reverse_card_paper
end ReversalFormal.CoprimeThree
