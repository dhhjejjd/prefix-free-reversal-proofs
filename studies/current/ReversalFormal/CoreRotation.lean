import ReversalFormal.UniversalDeficit
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Algebra.Group.Action.End

namespace ReversalFormal
variable {Q : Type u} (D : DFA Q) (F : PrefixNormalForm D)

theorem run_core_pow (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (n : Nat) (x : F.CoreState D) :
    run D x.val (List.replicate n a) = ((p^n) x).val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,run_cons,←hp x,ih,pow_succ]
    rfl

theorem coreHit_pow (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (j : Nat)
    (X : Mask (F.CoreState D)) (hx : F.CoreHit D X) :
    F.CoreHit D (fun x => X ((p^j) x)) := by
  obtain ⟨w,hw,hX⟩ := hx
  refine ⟨w++List.replicate j a,by simp [hw],?_⟩
  funext x
  change play D D.final (w++List.replicate j a) x.val = _
  rw [play_append,play_spec,List.reverse_replicate,run_core_pow D F a p hp]
  exact congrFun hX ((p^j) x)

theorem coreHit_pow_iff [Fintype Q] (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (j : Nat) (X : Mask (F.CoreState D)) :
    F.CoreHit D (fun x => X ((p^j) x)) ↔ F.CoreHit D X := by
  constructor
  · intro h
    let r := j*(orderOf p-1)
    have hn := (isOfFinOrder_of_finite p).orderOf_pos
    have e : j+r=j*orderOf p := by
      unfold r
      rw [Nat.add_comm,←Nat.mul_succ]
      change j*(orderOf p-1+1)=_
      rw [Nat.sub_add_cancel (by omega)]
    have hpw : p^j * p^r = 1 := by
      rw [←pow_add,e,Nat.mul_comm,pow_mul,pow_orderOf_eq_one,one_pow]
    have H := coreHit_pow D F a p hp r _ h
    have He : (fun x => X ((p^j) ((p^r) x))) = X := by
      funext x
      change X ((p^j * p^r) x) = X x
      rw [hpw]
      rfl
    rwa [He] at H
  · exact coreHit_pow D F a p hp j X

theorem coreMissing_pow_iff [Fintype Q] (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a) (j : Nat) (X : Mask (F.CoreState D)) :
    (¬ F.CoreHit D (fun x => X ((p^j) x))) ↔ ¬ F.CoreHit D X :=
  not_congr (coreHit_pow_iff D F a p hp j X)


section Coordinates
variable {A : Type u} (p : Equiv.Perm A) (h : A)

abbrev Cycle := MulAction.orbit (Subgroup.zpowers p) h
noncomputable abbrev cyclePeriod := Function.minimalPeriod (p • ·) h

noncomputable def cycleCoordinates :
    Cycle p h ≃ ZMod (cyclePeriod p h) := MulAction.orbitZPowersEquiv p h

theorem cycle_period_card [Fintype (Cycle p h)] :
    cyclePeriod p h = Fintype.card (Cycle p h) :=
  MulAction.minimalPeriod_eq_card p h

theorem cycle_period_pos [Finite A] : 0 < cyclePeriod p h := by
  classical
  letI : Fintype (Cycle p h) := Fintype.ofFinite _
  have hne : Nonempty (Cycle p h) := ⟨⟨h,MulAction.mem_orbit_self h⟩⟩
  rw [cycle_period_card]
  exact Fintype.card_pos_iff.mpr hne

theorem cycle_increment (z : ZMod (cyclePeriod p h)) :
    ((cycleCoordinates p h).symm (z+1)).val = p ((cycleCoordinates p h).symm z).val := by
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective z
  rw [add_comm,←Int.cast_one,←Int.cast_add]
  unfold cycleCoordinates
  rw [MulAction.orbitZPowersEquiv_symm_apply',MulAction.orbitZPowersEquiv_symm_apply']
  change (p^(1+j)) • h = p ((p^j) • h)
  rw [zpow_add,zpow_one,mul_smul]
  rfl

theorem cycle_increment_pow (n : Nat) (z : ZMod (cyclePeriod p h)) :
    ((cycleCoordinates p h).symm (z+(n : ZMod (cyclePeriod p h)))).val =
      (p^n) ((cycleCoordinates p h).symm z).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc,cycle_increment,ih,pow_succ']
    rfl


/-- A single nonnegative power realizes independently chosen shifts
on coprime actual cycles of the same core permutation. -/
theorem simultaneous_cycle_powers (g : A)
    [NeZero (cyclePeriod p h)] [NeZero (cyclePeriod p g)]
    (hc : (cyclePeriod p h).Coprime (cyclePeriod p g))
    (u : ZMod (cyclePeriod p h)) (v : ZMod (cyclePeriod p g)) :
    ∃ n : Nat,
      (∀ x, ((cycleCoordinates p h).symm (x+u)).val =
        (p^n) ((cycleCoordinates p h).symm x).val) ∧
      (∀ y, ((cycleCoordinates p g).symm (y+v)).val =
        (p^n) ((cycleCoordinates p g).symm y).val) := by
  let n := Nat.chineseRemainder hc u.val v.val
  have e1 : (n.val : ZMod (cyclePeriod p h)) = u := by
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).2 n.prop.1
    rwa [ZMod.natCast_zmod_val] at e
  have e2 : (n.val : ZMod (cyclePeriod p g)) = v := by
    have e := (ZMod.natCast_eq_natCast_iff _ _ _).2 n.prop.2
    rwa [ZMod.natCast_zmod_val] at e
  refine ⟨n.val,?_,?_⟩
  · intro x
    exact (congrArg (fun z => ((cycleCoordinates p h).symm (x+z)).val) e1.symm).trans
      (cycle_increment_pow p h n.val x)
  · intro y
    exact (congrArg (fun z => ((cycleCoordinates p g).symm (y+z)).val) e2.symm).trans
      (cycle_increment_pow p g n.val y)

end Coordinates

end ReversalFormal
