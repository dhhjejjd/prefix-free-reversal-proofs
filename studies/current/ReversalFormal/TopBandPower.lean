import ReversalFormal.GeneralDeficitGap

namespace ReversalFormal.ExitObstructions
open ReversalFormal.TopBand
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

theorem outside_at_least_three_of_merge (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hn : x≠y)
    (hm : D.step x.val (!a)=D.step y.val (!a))
    (hl : 13≤Nat.card (PairOrbits.Points p h))
    (hk : 17≤Nat.card (F.CoreState D)) (hd : F.deficit D≤Nat.card (F.CoreState D)+11) :
    3≤Nat.card (Outside p h) := by
  classical
  obtain ⟨hx,hy⟩ := all_mergers_outside D F a p hp h x y he hn hm hk hd
  let f : Bool → Outside p h := fun b => if b then ⟨x,hx⟩ else ⟨y,hy⟩
  have fi : Function.Injective f := by
    intro b c J
    have E := congrArg Subtype.val J
    cases b <;> cases c <;> simp [f,hn,Ne.symm hn] at E ⊢
  have k : 2≤Nat.card (Outside p h) := by simpa using Nat.card_le_card_of_injective f fi
  by_contra! t
  have K : Nat.card (Outside p h)=2 := by omega
  have b := two_outside_deficit D F a p hp h x y he hn hm hx hy (by omega) K
  have E := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
  rw [Nat.card_sum] at E
  change Nat.card (PairOrbits.Points p h)+Nat.card (Outside p h)=_ at E
  rw [K] at E
  omega

theorem deficit_exact_power_of_two (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hn : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hl : 13≤Nat.card (PairOrbits.Points p h))
    (hk : 17≤Nat.card (F.CoreState D)) (hd : F.deficit D≤Nat.card (F.CoreState D)+11) :
    3≤Nat.card (Outside p h) ∧ F.deficit D=2^Nat.card (Outside p h) := by
  classical
  let r := Nat.card (Outside p h)
  let L := Nat.card (PairOrbits.Points p h)
  have r3 : 3≤r := outside_at_least_three_of_merge D F a p hp h x y he hn hm hl hk hd
  refine ⟨r3,?_⟩
  by_cases R : r=3
  · have E := three_outside_deficit_exact D F a p hp h x y he hn hm hl R hk hd
    change F.deficit D=2^r
    rw [E,R]
    decide
  have lo : 2^r≤F.deficit D := full_cycle_budget D F a p hp h he (by omega)
  by_contra! neq
  change F.deficit D≠2^r at neq
  have extra : 2^r<F.deficit D := by omega
  have bound := extra_deficit_gap D F a p hp h he (by omega)
    (fun u v U V => all_mergers_outside D F a p hp h u v he U V hk hd) extra
  have A := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
  rw [Nat.card_sum] at A
  change L+r=_ at A
  have Z := extra_orbit_above_eleven (Nat.card (F.CoreState D)) r hk (by omega) (lo.trans hd)
  change L+2^r≤F.deficit D at bound
  omega

/-- Exact deficit leaves no room for a missing mask with an exit-cycle hole. -/
theorem every_long_hole_hit_of_exact (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 2≤Nat.card (PairOrbits.Points p h))
    (Dexact : F.deficit D=2^Nat.card (Outside p h))
    (X : Mask (F.CoreState D)) (hole : ∃ z : PairOrbits.Points p h, X z.val=false) :
    F.CoreHit D X := by
  classical
  by_contra miss
  let R := Outside p h
  letI : Fintype R := Fintype.ofFinite _
  let f : Unit → F.Missing D := fun _ => ⟨X,miss⟩
  let g : Mask R → F.Missing D := fun Y =>
    ⟨fillCycle D F p h Y,all_full_cycle_absent D F a p hp h he hl Y⟩
  have fi : Function.Injective f := fun _ _ _ => Subsingleton.elim _ _
  have gi : Function.Injective g := fun _ _ E =>
    fillCycle_injective D F p h (congrArg Subtype.val E)
  have dis (u : Unit) (Y : Mask R) : f u≠g Y := by
    intro E
    obtain ⟨z,Z⟩ := hole
    have K := congrFun (congrArg (fun w : F.Missing D => w.val) E) z.val
    change X z.val=fillCycle D F p h Y z.val at K
    rw [Z] at K
    simp [fillCycle,z.prop] at K
  have B := Nat.card_le_card_of_injective _ (fi.sumElim gi dis)
  rw [Nat.card_sum,Nat.card_fun] at B
  have one : Nat.card Unit=1 := by simp
  rw [one,show Nat.card Bool=2 by simp] at B
  change 1+2^Nat.card (Outside p h)≤F.deficit D at B
  rw [Dexact] at B
  omega

/-- The merge-pair distance graph at multiples of the long period cannot
be properly colored with two colors. -/
theorem every_coloring_has_merge_phase (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x∉PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h)
    (hl : 3≤Nat.card (PairOrbits.Points p h))
    (M : F.deficit D=2^Nat.card (Outside p h)) (C : Mask (F.CoreState D)) :
    ∃ j : ℤ, C ((p^((cyclePeriod p h : ℤ)*j)) x)=C ((p^((cyclePeriod p h : ℤ)*j)) y) := by
  classical
  by_contra! Df
  have phase (i : ℤ) (I : (p^i) h=h) :
      ∃ u v : F.CoreState D, u∉PairOrbits.Points p h ∧ v∉PairOrbits.Points p h ∧
        D.step u.val (!a)=D.step v.val (!a) ∧ C ((p^i) u)≠C ((p^i) v) := by
    obtain ⟨j,E⟩ := (fixed_phase_iff_dvd p h i).1 I
    exact ⟨x,y,hx,hy,hm,by rw [E]; exact Df j⟩
  have B := one_hole_phase_budget D F a p hp h he hl C phase
  change 2*Nat.card (PairOrbits.Points p h)+2^Nat.card (Outside p h)≤_ at B
  rw [M] at B
  omega

/-- Different short phase orbits are separated by the characteristic
color of the first orbit, so they cannot be the endpoints of a merger. -/
theorem merge_same_short_phase (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x∉PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h)
    (hl : 3≤Nat.card (PairOrbits.Points p h))
    (M : F.deficit D=2^Nat.card (Outside p h)) :
    y∈PairOrbits.Points (p^cyclePeriod p h) x := by
  classical
  let f := p^cyclePeriod p h
  let C (z : F.CoreState D) : Bool := decide (z∈PairOrbits.Points f x)
  obtain ⟨j,H⟩ := every_coloring_has_merge_phase D F a p hp h x y he hm hx hy hl M C
  change C ((p^((cyclePeriod p h : ℤ)*j)) x)=C ((p^((cyclePeriod p h : ℤ)*j)) y) at H
  rw [zpow_mul,zpow_natCast] at H
  change C ((f^j) x)=C ((f^j) y) at H
  have aX : (f^j) x∈PairOrbits.Points f x := ⟨j,rfl⟩
  have aY : (f^j) y∈PairOrbits.Points f x := by
    unfold C at H
    rw [decide_eq_true aX,eq_comm] at H
    exact of_decide_eq_true H
  exact (PairOrbits.points_shift_iff f x y j).1 aY

end ReversalFormal.ExitObstructions
