import ReversalFormal.TrapAlgebra

namespace ReversalFormal.CoprimeThree
open ReversalFormal

abbrev LongMask (m : Nat) := Long m→Bool

def zeroes (L : LongMask m) : Region m := fun x=>L x=false

def moveLong (e : Equiv.Perm (Long m)) (L : LongMask m) : LongMask m :=
  fun y => L (e.symm y)

def spinEquiv (m : Nat) : Equiv.Perm (Long m) := turnEquiv m (k:=1) (by omega)

theorem moveLong_zeros (e : Equiv.Perm (Long m)) (L : LongMask m) :
    zeroes (moveLong e L)=image e (zeroes L) :=
  push_eq_image e (zeroes L)

inductive LongStep (P : Spec m) : LongMask m → LongMask m → Prop where
  | spin (L : LongMask m) : LongStep P L (moveLong (spinEquiv m) L)
  | atZero {L : LongMask m} : L 0=false → LongStep P L (moveLong (eOfIso P.perm) L)

inductive LongPath (P : Spec m) (L : LongMask m) : LongMask m→Prop where
  | here : LongPath P L L
  | step {M N : LongMask m} : LongPath P L M → LongStep P M N → LongPath P L N

def boundary (P : Spec m) (L : LongMask m) : Prop :=
  ∃ x, L x=false ∧ L (turn x P.pivot.val)=true

theorem moveLong_live (e : Equiv.Perm (Long m)) {L : LongMask m} (some : ∃ x, L x=true) :
    ∃ x, moveLong e L x=true := by
  obtain ⟨x,hx⟩ := some
  exact ⟨e x, by simpa [moveLong] using hx⟩

theorem path_preserves_live (P : Spec m) {L M : LongMask m}
    (some : ∃ x, L x=true) (path : LongPath P L M) : ∃ x, M x=true := by
  induction path with
  | here => exact some
  | step _ move ih =>
    cases move with
    | spin => exact moveLong_live (spinEquiv m) ih
    | atZero => exact moveLong_live (eOfIso P.perm) ih

/-- The orbit itself would be an ActualTrap if no boundary ever appeared.
Only two forward generators are needed for that obstruction argument. -/
theorem concrete_escape (P : Spec m) (T : Tape m) (good : Good P T.asMask)
    (live : ∃ x, T.long x=true) :
    ∃ L, LongPath P T.long L ∧ boundary P L := by
  classical
  by_contra no
  let F : Region m→Prop := fun U => ∃ L, LongPath P T.long L ∧ U=zeroes L
  have tr : ActualTrap P F := by
    constructor
    · intro U hu
      obtain ⟨L,path,rfl⟩:=hu
      obtain ⟨x,hx⟩:=path_preserves_live P live path
      exact ⟨x,by simp [zeroes,hx]⟩
    · intro U hu x hx
      obtain ⟨L,path,rfl⟩:=hu
      change L x=false at hx
      change L (turn x P.pivot.val)=false
      cases e : L (turn x P.pivot.val)
      · rfl
      · exact False.elim (no ⟨L,path,x,hx,e⟩)
    · intro U hu
      obtain ⟨L,path,rfl⟩:=hu
      exact ⟨_, LongPath.step path (LongStep.spin L), (moveLong_zeros (spinEquiv m) L).symm⟩
    · intro U hu hz
      obtain ⟨L,path,rfl⟩:=hu
      exact ⟨_, LongPath.step path (LongStep.atZero hz), (moveLong_zeros (eOfIso P.perm) L).symm⟩
  exact good ⟨F,tr,zeroes T.long,⟨T.long,.here,rfl⟩,fun _ x=>x⟩

theorem good_has_hole (P : Spec m) (T : Tape m) (g : Good P T.asMask) :
    ∃ h, T.long h=false := by
  classical
  by_contra no
  let F : Region m→Prop := fun U => ∀ x, ¬ U x
  have tr : ActualTrap P F := by
    constructor
    · intro U hu
      exact ⟨0,hu 0⟩
    · intro U hu x hx
      exact False.elim (hu x hx)
    · intro U hu x hx
      obtain ⟨r,hr,_⟩ := hx
      exact hu r hr
    · intro U hu hz
      exact False.elim (hu 0 hz)
  have cov (x : Long m) : holes T.asMask x → (fun _ : Long m => False) x :=
    fun hx => no ⟨x,hx⟩
  exact g ⟨F,tr,fun _=>False,fun _ h=>h,cov⟩

#print axioms concrete_escape
#print axioms good_has_hole
end ReversalFormal.CoprimeThree
