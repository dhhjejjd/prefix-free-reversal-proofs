import ReversalFormal.Repair

namespace ReversalFormal.CoprimeThree
open ReversalFormal

def push (e : Equiv.Perm (Long m)) (U : Region m) : Region m :=
  fun x => U (e.symm x)

theorem push_eq_image (e : Equiv.Perm (Long m)) (U : Region m) :
    push e U=image e U := by
  funext x
  apply propext
  constructor
  · intro h
    exact ⟨e.symm x,h,e.apply_symm_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    simpa [push] using hy

theorem push_mul (e f : Equiv.Perm (Long m)) (U : Region m) :
    push (e*f) U=push e (push f U) := rfl

theorem push_fixed {e : Equiv.Perm (Long m)} {x : Long m} (fix : e x=x) (U : Region m) :
    push e U x ↔ U x := by
  have inv : e.symm x=x := (congrArg e.symm fix.symm).trans (e.symm_apply_apply x)
  simp [push,inv]

theorem trap_on_turn (P : Spec m) {F : Region m→Prop} (tr : ActualTrap P F)
    {U : Region m} (hu : F U) (k : Nat) :
    F (image (fun x => turn x k) U) := by
  induction k with
  | zero =>
    have hs : image (fun x => turn x 0) U = U := by
      funext x
      apply propext
      simp [image]
    rwa [hs]
  | succ k ih =>
    have eq : image (fun x => turn x 1) (image (fun x => turn x k) U) =
        image (fun x => turn x (k+1)) U := by
      funext x
      apply propext
      constructor
      · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
        exact ⟨y,hy,(turn_add y k 1).symm⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨turn y k,⟨y,hy,rfl⟩,turn_add y k 1⟩
    rw [←eq]
    exact tr.spin _ ih

theorem trap_turnEquiv (P : Spec m) {F : Region m→Prop} (tr : ActualTrap P F)
    {U : Region m} (hu : F U) {k : Nat} (hk : k≤3*(m+1)) :
    F (push (turnEquiv m hk) U) := by
  rw [push_eq_image]
  exact trap_on_turn P tr hu k

theorem trap_turnEquiv_inverse (P : Spec m) {F : Region m→Prop} (tr : ActualTrap P F)
    {U : Region m} (hu : F U) {k : Nat} (hk : k≤3*(m+1)) :
    F (push (turnEquiv m hk).symm U) := by
  rw [push_eq_image]
  exact trap_on_turn P tr hu (3*(m+1)-k)

theorem pow_pred_eq_inv {G : Type} [Group G] [Finite G] (g : G) :
    g^(orderOf g-1)=g⁻¹ := by
  apply mul_right_cancel (b:=g)
  rw [←pow_succ,Nat.sub_add_cancel (orderOf_pos g),pow_orderOf_eq_one,inv_mul_cancel]

theorem trap_perm_inverse (P : Spec m) {F : Region m→Prop} (tr : ActualTrap P F)
    {U : Region m} (hu : F U) (uz : U 0) :
    F (push (eOfIso P.perm).symm U) := by
  let e : Equiv.Perm (Long m) := eOfIso P.perm
  have ez : e 0=0 := P.fixes_zero
  have hs (i : Nat) : F (push (e^i) U) ∧ push (e^i) U 0 := by
    induction i with
    | zero =>
      change F (push (e^0) U) ∧ push (e^0) U 0
      rw [pow_zero]
      exact ⟨hu,uz⟩
    | succ i ih =>
      rw [pow_succ',push_mul]
      refine ⟨?_, (push_fixed ez _).2 ih.2⟩
      rw [push_eq_image]
      exact tr.zeroAnchor _ ih.1 ih.2
  have res := (hs (orderOf e-1)).1
  rw [pow_pred_eq_inv e] at res
  exact res

theorem trap_local_inverse (P : Spec m) {F : Region m→Prop} (tr : ActualTrap P F)
    {U : Region m} (hu : F U) {k : Nat} (hk : k≤3*(m+1)) (zero : U (turn 0 k)) :
    F (push (localizedPerm P hk).symm U) := by
  let t := turnEquiv m hk
  let e := eOfIso P.perm
  have hp : F (push t.symm U) := trap_turnEquiv_inverse P tr hu hk
  have hz : push t.symm U 0 := zero
  have hπ : F (push e.symm (push t.symm U)) := trap_perm_inverse P tr hp hz
  exact trap_turnEquiv P tr hπ hk

/-- The concrete inverse, with its unread long bit explicitly set to zero,
preserves qualification. The inverse closure used here is derived from
positive spin words and finite permutation order, not added as an axiom. -/
theorem inverse_good (P : Spec m) {k : Nat} (hk : k≤3*(m+1)) (T : Tape m)
    (hole : T.long (turn 0 k)=false)
    (g : Good P T.asMask) :
    Good P (inverseTape T (localizedPerm P hk) (turn P.pivot k) (turn 0 k) (turn 1 k)).asMask := by
  rintro ⟨F,tr,U,hu,cov⟩
  let e := localizedPerm P hk
  let y := turn P.pivot k
  let X := inverseTape T e y (turn 0 k) (turn 1 k)
  have uh : U (turn 0 k) := cov _ (inverse_hole P hk T hole)
  have affected : ∀ x, U x → U (turn x P.pivot.val) := tr.closed U hu
  have uy : U y := by
    have eq : turn (turn (0:Long m) k) P.pivot.val=y := by
      dsimp [y]
      rw [turn_add, Nat.add_comm k P.pivot.val, ←turn_add,turn_start]
    rw [←eq]
    exact affected _ uh
  apply g
  refine ⟨F,tr,push e.symm U,trap_local_inverse P tr hu hk uh,?_⟩
  intro x hx
  change U (e x)
  by_cases he : x=y
  · subst x
    -- e maps the anchor to itself; to control the pivot in the target,
    -- use the pulled-back obstruction (not U at e(y)).
    have back := trap_local_inverse P tr hu hk uh
    have ha : push e.symm U (turn 0 k) := by
      change U (e (turn 0 k))
      rwa [localized_fixes P hk]
    have hey := tr.closed _ back (turn 0 k) ha
    have te : turn (turn (0:Long m) k) P.pivot.val=y := by
      dsimp [y]
      rw [turn_add, Nat.add_comm k P.pivot.val, ←turn_add,turn_start]
    rwa [te] at hey
  · apply cov
    change X.long (e x)=false
    have hn : e x ≠ e y := fun q => he (e.injective q)
    change Function.update (fun z => T.long (e.symm z)) (e y) (T.short (turn 0 k)) (e x)=false
    rw [Function.update_of_ne hn,Equiv.symm_apply_apply]
    exact hx

#print axioms trap_local_inverse
#print axioms inverse_good
end ReversalFormal.CoprimeThree
