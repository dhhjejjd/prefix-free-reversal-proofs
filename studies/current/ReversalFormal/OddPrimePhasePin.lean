import ReversalFormal.DisjointThreePhase
import Mathlib.Algebra.Field.ZMod

namespace ReversalFormal.ExitObstructions

private theorem odd_val_parity_wrap {q : ℕ} (q2 : 2<q) (odd : Odd q)
    (x : ZMod q) :
    ((x.val%2=0) ↔ ((x+1).val%2=0)) ↔ x=-1 := by
  letI : NeZero q := ⟨by omega⟩
  letI : Fact (1 < q) := ⟨by omega⟩
  have lt := ZMod.val_lt x
  obtain ⟨j,J⟩ := odd
  have add : (x+1).val=(x.val+1)%q := by
    rw [ZMod.val_add,ZMod.val_one]
  have neg : (-1:ZMod q).val=q-1 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q≠0)
    rw [ZMod.val_neg_one]
    omega
  have negeq : x=-1 ↔ x.val=q-1 := by
    rw [←neg]
    constructor
    · exact congrArg ZMod.val
    · intro E
      exact (ZMod.natCast_zmod_val x).symm.trans
        ((congrArg (fun n : Nat => (n:ZMod q)) E).trans (ZMod.natCast_zmod_val _))
  rw [negeq,add]
  by_cases L : x.val+1<q
  · rw [Nat.mod_eq_of_lt L]
    omega
  · have E : x.val+1=q := by omega
    rw [E,Nat.mod_self]
    omega

/-- A coloring of a prime quotient can pin the equal phase of any two
distinct endpoint residues to a prescribed phase. -/
theorem prime_phase_pin {q : ℕ} (prime : q.Prime) (odd : q≠2)
    (a b t : ZMod q) (ne : a≠b) :
    ∃ C : ZMod q→Bool, ∀ j : ZMod q, (C (a+j)=C (b+j)) ↔ j=t := by
  classical
  letI : Fact q.Prime := ⟨prime⟩
  have q2 : 2<q := by have := prime.two_le; omega
  let e := b-a
  have ep : e≠0 := sub_ne_zero.2 ne.symm
  let idx (z : ZMod q) := (z-(a+t))*e⁻¹-1
  let C (z : ZMod q) := decide ((idx z).val%2=0)
  have shift (j : ZMod q) : idx (b+j)=idx (a+j)+1 := by
    have ev : b+j-(a+t)=(a+j-(a+t))+e := by dsimp [e]; ring
    unfold idx
    rw [ev,add_mul,mul_inv_cancel₀ ep]
    ring
  have ident (j : ZMod q) : idx (a+j)=-1 ↔ j=t := by
    unfold idx
    have ev : a+j-(a+t)=j-t := by ring
    rw [ev]
    constructor
    · intro E
      have Z : (j-t)*e⁻¹=0 := by
        have K := congrArg (fun x : ZMod q => x+1) E
        simpa using K
      have R : j-t=0 := (mul_eq_zero.1 Z).resolve_right (inv_ne_zero ep)
      exact sub_eq_zero.1 R
    · rintro rfl
      simp
  refine ⟨C,fun j => ?_⟩
  unfold C
  rw [shift]
  have J : (decide ((idx (a+j)).val%2=0)=decide (((idx (a+j))+1).val%2=0)) ↔
      (((idx (a+j)).val%2=0) ↔ (((idx (a+j))+1).val%2=0)) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq]
  exact J.trans ((odd_val_parity_wrap q2 (prime.odd_of_ne_two odd) _).trans (ident j))


noncomputable def orbitReduce {A : Type u} (f : Equiv.Perm A) (x : A) (q : ℕ)
    (divides : q∣cyclePeriod f x) (z : PairOrbits.Points f x) : ZMod q :=
  ZMod.castHom divides (ZMod q) (PairOrbits.pointCoordinates f x z)

theorem orbitReduce_shift {A : Type u} (f : Equiv.Perm A) (x : A) (q : ℕ)
    (divides : q∣cyclePeriod f x) (z : PairOrbits.Points f x) (j : ℤ) :
    orbitReduce f x q divides ⟨(f^j) z.val,(PairOrbits.points_shift_iff f x z.val j).2 z.prop⟩ =
      orbitReduce f x q divides z+(j:ZMod q) := by
  unfold orbitReduce
  rw [orbit_shift_coordinates,map_add,map_intCast]

/-- Distinct phase orbits with two nontrivial projected merger distances
can be pinned to incompatible phases of a shared odd prime quotient. -/
theorem disjoint_prime_phase_obstruction {A : Type u} (f : Equiv.Perm A) (x y u v : A)
    (yp : y∈PairOrbits.Points f x) (vp : v∈PairOrbits.Points f u)
    (up : u∉PairOrbits.Points f x) (q : ℕ) (prime : q.Prime) (odd : q≠2)
    (qx : q∣cyclePeriod f x) (qu : q∣cyclePeriod f u)
    (xn : orbitReduce f x q qx ⟨x,0,by simp⟩≠orbitReduce f x q qx ⟨y,yp⟩)
    (un : orbitReduce f u q qu ⟨u,0,by simp⟩≠orbitReduce f u q qu ⟨v,vp⟩) :
    ∃ C : A→Bool, ∀ j : ℤ,
      C ((f^j) x)≠C ((f^j) y) ∨ C ((f^j) u)≠C ((f^j) v) := by
  classical
  let X := PairOrbits.Points f x
  let U := PairOrbits.Points f u
  let e := orbitReduce f x q qx
  let d := orbitReduce f u q qu
  let x' : X := ⟨x,0,by simp⟩
  let y' : X := ⟨y,yp⟩
  let u' : U := ⟨u,0,by simp⟩
  let v' : U := ⟨v,vp⟩
  obtain ⟨B,b⟩ := prime_phase_pin prime odd (e x') (e y') 0 xn
  obtain ⟨C,c⟩ := prime_phase_pin prime odd (d u') (d v') 1 un
  let col (z : A) := if hx : z∈X then B (e ⟨z,hx⟩) else
    if hu : z∈U then C (d ⟨z,hu⟩) else false
  have D : Disjoint X U := PairOrbits.points_disjoint f x u up
  have onX (z : X) (j : ℤ) : col ((f^j) z.val)=B (e z+(j:ZMod q)) := by
    have M : (f^j) z.val∈X := (PairOrbits.points_shift_iff f x z.val j).2 z.prop
    unfold col
    rw [dif_pos M]
    exact congrArg B (orbitReduce_shift f x q qx z j)
  have onU (z : U) (j : ℤ) : col ((f^j) z.val)=C (d z+(j:ZMod q)) := by
    have M : (f^j) z.val∈U := (PairOrbits.points_shift_iff f u z.val j).2 z.prop
    have N : (f^j) z.val∉X := fun H => (Set.disjoint_left.1 D H M)
    unfold col
    rw [dif_neg N,dif_pos M]
    exact congrArg C (orbitReduce_shift f u q qu z j)
  refine ⟨col,?_⟩
  intro j
  by_contra! E
  have V : col ((f^j) x'.val)=col ((f^j) y'.val) := E.1
  rw [onX,onX] at V
  have W : col ((f^j) u'.val)=col ((f^j) v'.val) := E.2
  rw [onU,onU] at W
  haveI : Fact q.Prime := ⟨prime⟩
  exact zero_ne_one (((b _).1 V).symm.trans ((c _).1 W))


section DFA
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)

theorem disjoint_prime_merger_budget (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y u v : F.CoreState D)
    (he : exits D F (!a)={h})
    (hx : x∉PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h)
    (hu : u∉PairOrbits.Points p h) (hv : v∉PairOrbits.Points p h)
    (m1 : D.step x.val (!a)=D.step y.val (!a))
    (m2 : D.step u.val (!a)=D.step v.val (!a))
    (hl : 3≤Nat.card (PairOrbits.Points p h)) (q : ℕ) (prime : q.Prime) (odd : q≠2)
    (yp : y∈PairOrbits.Points (p^cyclePeriod p h) x)
    (vp : v∈PairOrbits.Points (p^cyclePeriod p h) u)
    (up : u∉PairOrbits.Points (p^cyclePeriod p h) x)
    (qx : q∣cyclePeriod (p^cyclePeriod p h) x)
    (qu : q∣cyclePeriod (p^cyclePeriod p h) u)
    (xn : orbitReduce (p^cyclePeriod p h) x q qx ⟨x,0,by simp⟩≠
      orbitReduce (p^cyclePeriod p h) x q qx ⟨y,yp⟩)
    (un : orbitReduce (p^cyclePeriod p h) u q qu ⟨u,0,by simp⟩≠
      orbitReduce (p^cyclePeriod p h) u q qu ⟨v,vp⟩) :
    2*Nat.card (PairOrbits.Points p h)+2^Nat.card (Outside p h)≤F.deficit D := by
  obtain ⟨C,H⟩ := disjoint_prime_phase_obstruction (p^cyclePeriod p h) x y u v yp vp up q prime odd qx qu xn un
  have blocked (j : ℤ) (J : (p^j) h=h) :
      ∃ x y : F.CoreState D, x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h ∧
        D.step x.val (!a)=D.step y.val (!a) ∧ C ((p^j) x)≠C ((p^j) y) := by
    obtain ⟨k,K⟩ := (fixed_phase_iff_dvd p h j).1 J
    rw [K,zpow_mul,zpow_natCast]
    rcases H k with E|E
    · exact ⟨x,y,hx,hy,m1,E⟩
    · exact ⟨u,v,hu,hv,m2,E⟩
  exact one_hole_phase_budget D F a p hp h he hl C blocked


theorem disjoint_prime_mergers_excluded_top (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y u v : F.CoreState D)
    (he : exits D F (!a)={h})
    (m1 : D.step x.val (!a)=D.step y.val (!a))
    (m2 : D.step u.val (!a)=D.step v.val (!a))
    (hl : 13≤Nat.card (PairOrbits.Points p h)) (hk : 17≤Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    (q : ℕ) (prime : q.Prime) (odd : q≠2)
    (yp : y∈PairOrbits.Points (p^cyclePeriod p h) x)
    (vp : v∈PairOrbits.Points (p^cyclePeriod p h) u)
    (up : u∉PairOrbits.Points (p^cyclePeriod p h) x)
    (qx : q∣cyclePeriod (p^cyclePeriod p h) x)
    (qu : q∣cyclePeriod (p^cyclePeriod p h) u)
    (xn : orbitReduce (p^cyclePeriod p h) x q qx ⟨x,0,by simp⟩≠
      orbitReduce (p^cyclePeriod p h) x q qx ⟨y,yp⟩)
    (un : orbitReduce (p^cyclePeriod p h) u q qu ⟨u,0,by simp⟩≠
      orbitReduce (p^cyclePeriod p h) u q qu ⟨v,vp⟩) : False := by
  have xy : x≠y := fun E => xn (by cases E; rfl)
  have uv : u≠v := fun E => un (by cases E; rfl)
  obtain ⟨hx,hy⟩ := all_mergers_outside D F a p hp h x y he xy m1 hk hd
  obtain ⟨hu,hv⟩ := all_mergers_outside D F a p hp h u v he uv m2 hk hd
  have b := disjoint_prime_merger_budget D F a p hp h x y u v he hx hy hu hv m1 m2
    (by omega) q prime odd yp vp up qx qu xn un
  have M := (deficit_exact_power_of_two D F a p hp h x y he xy m1 hl hk hd).2
  rw [M] at b
  omega

end DFA
end ReversalFormal.ExitObstructions
