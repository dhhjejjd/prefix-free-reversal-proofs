import ReversalFormal.PaperBridge

namespace ReversalFormal.CoprimeThree
open ReversalFormal

def allLong : LongMask m := fun _=>true

theorem unitPivot_no_nonempty_trap (P : Spec m) (one : P.pivot.val=1)
    {F : Region m→Prop} (tr : ActualTrap P F) {U : Region m} (hu : F U) :
    ∀ x, ¬ U x := by
  intro x hx
  obtain ⟨y,ny⟩ := tr.proper U hu
  let r := (m+1)-x.val
  let n := r+y.val
  have turnHit : turn x n=y := by
    dsimp [n]
    rw [←turn_add,show turn x r=0 from turn_to_zero x,turn_start]
  have allTurns := (pivot_closed_iff P U).1 (tr.closed U hu) x hx n
  rw [one,Nat.mul_one,turnHit] at allTurns
  exact ny allTurns

theorem unitPivot_good_iff (P : Spec m) (one : P.pivot.val=1) (L : LongMask m) :
    Good P (Tape.asMask ⟨L,fun _=>false⟩) ↔ L≠allLong := by
  constructor
  · intro good eq
    obtain ⟨x,hole⟩:=good_has_hole P _ good
    have e : L x=false := hole
    rw [eq] at e
    contradiction
  · intro ne
    have hole : ∃ x,L x=false := by
      classical
      by_contra no
      apply ne
      funext q
      cases v : L q
      · exact False.elim (no ⟨q,v⟩)
      · rfl
    obtain ⟨x,hx⟩:=hole
    rintro ⟨F,tr,U,hu,cov⟩
    exact unitPivot_no_nonempty_trap P one tr hu x (cov x hx)

def goodLongUnitEquiv (P : Spec m) (one : P.pivot.val=1) :
    GoodLong P ≃ {L : LongMask m // L≠allLong} where
  toFun L := ⟨L.val,(unitPivot_good_iff P one L.val).1 L.property⟩
  invFun L := ⟨L.val,(unitPivot_good_iff P one L.val).2 L.property⟩
  left_inv L := rfl
  right_inv L := rfl

theorem card_not_full (m : Nat) :
    Nat.card {L : LongMask m // L≠allLong} = 2^(m+1)-1 := by
  classical
  let p : LongMask m → Prop := fun L => L = allLong
  letI : Unique {L : LongMask m // p L} :=
    ⟨⟨⟨allLong,rfl⟩⟩,fun ⟨x,h⟩ => Subtype.ext h⟩
  have sum := Nat.card_congr (Equiv.sumCompl p)
  rw [Nat.card_sum,Nat.card_unique] at sum
  have cardLong : Nat.card (LongMask m) = 2^(m+1) := by
    unfold LongMask Long
    rw [Nat.card_fun,Nat.card_fin]
    have h : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; simp
    rw [h]
  rw [cardLong] at sum
  change 1+Nat.card {L : LongMask m // L≠allLong}=2^(m+1) at sum
  omega

/-- Explicit closed numerical form, for every long rearrangement fixing
zero and the unit pivot. It is derived from the actual transition table,
not from a finite-enumeration certificate or an abstract reach assumption. -/
theorem unitPivot_reverse_card (P : Spec m) (hc : (m+1)%3≠0) (one : P.pivot.val=1) :
    Nat.card (Residuals (reverseLang (accepts (machine P)))) =
         1+8*(2^(m+1)-1) := by
  rw [reverse_card P hc,Nat.card_congr (goodLongUnitEquiv P one),card_not_full]

#print axioms unitPivot_reverse_card
end ReversalFormal.CoprimeThree
