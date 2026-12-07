import ReversalFormal.TopBandPower

namespace ReversalFormal.ExitObstructions

theorem orbit_same_from_member {A : Type*} (p : Equiv.Perm A) (x y : A)
    (hy : y∈PairOrbits.Points p x) : PairOrbits.Points p y=PairOrbits.Points p x := by
  obtain ⟨j,rfl⟩ := hy
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨i+j,?_⟩
    change (p^(i+j)) x=(p^i) ((p^j) x)
    rw [zpow_add]
    rfl
  · rintro ⟨i,rfl⟩
    refine ⟨i-j,?_⟩
    change (p^(i-j)*p^j) x=(p^i) x
    rw [←zpow_add,sub_add_cancel]

theorem phase_period_eq_of_commute {A : Type*} (g f : Equiv.Perm A) (x : A) (j : ℤ)
    (c : Commute g f) : cyclePeriod g ((f^j) x)=cyclePeriod g x := by
  have t (n : ℤ) : (g^n) ((f^j) x)= (f^j) ((g^n) x) :=
    congrArg (fun z : Equiv.Perm A => z x) ((c.zpow_zpow n j).eq)
  apply Nat.dvd_antisymm
  · have a : (g^(cyclePeriod g x : ℤ)) x=x := (fixed_phase_iff_dvd g x _).2 (dvd_refl _)
    have b := ((fixed_phase_iff_dvd g ((f^j) x) (cyclePeriod g x : ℤ)).1
      ((t _).trans (congrArg (f^j) a)))
    exact_mod_cast b
  · have a : (g^(cyclePeriod g ((f^j) x) : ℤ)) ((f^j) x)=(f^j) x :=
      (fixed_phase_iff_dvd g ((f^j) x) _).2 (dvd_refl _)
    have b := (fixed_phase_iff_dvd g x (cyclePeriod g ((f^j) x) : ℤ)).1
      ((f^j).injective ((t _).symm.trans a))
    exact_mod_cast b

/-- Choose one starting point per actual orbit. Parity of a point's exponent
from that starting point is well-defined on an even orbit. -/
theorem even_phase_toggle {A : Type*} (g : Equiv.Perm A) :
    ∃ C : A→Bool, ∀ x : A, Even (cyclePeriod g x) → C (g x)≠C x := by
  classical
  let S (x : A) := PairOrbits.Points g x
  let rep (V : Set A) (H : V.Nonempty) : A := Classical.choose H
  have ne (x : A) : (S x).Nonempty := ⟨x,0,by simp⟩
  let a (x : A) := rep (S x) (ne x)
  have ax (x : A) : a x ∈ S x := Classical.choose_spec (ne x)
  have start (x : A) : a (g x)=a x := by
    have E : S (g x)=S x := orbit_same_from_member g x (g x) ⟨1,by simp⟩
    have J : (⟨S (g x),ne (g x)⟩ : {V : Set A // V.Nonempty})=⟨S x,ne x⟩ := Subtype.ext E
    exact congrArg (fun U : {V : Set A // V.Nonempty} => rep U.val U.prop) J
  have repx (x : A) : ∃ j : ℤ, (g^j) (a x)=x := by
    obtain ⟨i,I⟩ := ax x
    change (g^i) x=a x at I
    refine ⟨-i,?_⟩
    rw [←I]
    change (g^(-i)*g^i) x=x
    rw [←zpow_add,neg_add_cancel,zpow_zero]
    rfl
  let n (x : A) := Classical.choose (repx x)
  have nx (x : A) : (g^(n x)) (a x)=x := Classical.choose_spec (repx x)
  let C (x : A) : Bool := decide (n x%2=0)
  refine ⟨C,?_⟩
  intro x ev
  have AN : (g^(n (g x))) (a x)=g x := by rw [←start x,nx]
  have step : (g^(1+n x)) (a x)=g x := by
    rw [zpow_add,zpow_one]
    change g ((g^(n x)) (a x))=g x
    rw [nx]
  have K : (g^(n (g x)-(1+n x))) (a x)=a x := by
    apply (g^(1+n x)).injective
    change (g^(1+n x)*g^(n (g x)-(1+n x))) (a x)=_
    rw [←zpow_add,show 1+n x+(n (g x)-(1+n x))=n (g x) by omega,AN,step]
  have per : cyclePeriod g (a x)=cyclePeriod g x := by
    obtain ⟨i,I⟩ := ax x
    rw [←I]
    exact phase_period_eq_of_commute g g x i (Commute.refl _)
  obtain ⟨u,U⟩ := (fixed_phase_iff_dvd g (a x) _).1 K
  rw [per] at U
  obtain ⟨q,Q⟩ := ev
  have qi : (cyclePeriod g x : ℤ)=2*(q:ℤ) := by exact_mod_cast (by omega : cyclePeriod g x=2*q)
  rw [qi] at U
  have P : n (g x)-(1+n x)=2*((q:ℤ)*u) := by rw [U,mul_assoc]
  unfold C
  intro E
  have parity : (n (g x)%2=0) ↔ (n x%2=0) := by
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.1 E
  omega

end ReversalFormal.ExitObstructions
