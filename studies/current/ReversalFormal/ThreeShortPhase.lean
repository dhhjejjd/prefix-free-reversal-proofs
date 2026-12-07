import ReversalFormal.OneHolePhases
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi

namespace ReversalFormal.ExitObstructions

/-- The six permutations of three points: besides the two three-cycles,
each allows a coloring separating any designated pair at both phases. -/
theorem fin_three_phase_cases :
    ∀ q : Equiv.Perm (Fin 3),
      (q^3=1 ∧ ∀ i, q i≠i) ∨
      (q^2=1 ∧ ∀ x y, x≠y → ∃ C : Fin 3 → Bool, C x≠C y ∧ C (q x)≠C (q y)) := by
  decide

theorem fin_three_transitive :
    ∀ q : Equiv.Perm (Fin 3), (∀ i, q i≠i) →
      ∀ x y, y=x ∨ y=q x ∨ y=(q^2) x := by
  decide

theorem fin_three_order_cases :
    ∀ q : Equiv.Perm (Fin 3), q^2=1 ∨ q^3=1 := by
  decide

theorem two_phase_color (q : Equiv.Perm (Fin 3)) (u v : Fin 3) (h : u≠v)
    (h2 : q^2=1) :
    ∃ C : Fin 3 → Bool, ∀ j : ℤ, C ((q^j) u)≠C ((q^j) v) := by
  have X : ∀ q : Equiv.Perm (Fin 3), q^2=1 → ∀ x y, x≠y →
      ∃ C : Fin 3 → Bool, C x≠C y ∧ C (q x)≠C (q y) := by decide
  obtain ⟨C,E,F⟩ := X q h2 u v h
  refine ⟨C,?_⟩
  intro j
  rw [zpow_eq_zpow_emod' j h2]
  have e : j%2=0 ∨ j%2=1 := by omega
  rcases e with e|e
  · simpa [e] using E
  · simpa [e] using F


abbrev Outside {A : Type*} (p : Equiv.Perm A) (h : A) :=
  {z // z∉PairOrbits.Points p h}

def outsidePerm {A : Type*} (p : Equiv.Perm A) (h : A) : Equiv.Perm (Outside p h) :=
  p.subtypePerm (fun z => not_congr (by simpa only [zpow_one] using PairOrbits.points_shift_iff p h z 1))

@[simp] theorem outsidePerm_zpow_val {A : Type*} (p : Equiv.Perm A) (h : A) (j : ℤ)
    (u : Outside p h) : ((outsidePerm p h ^ j) u).val=(p^j) u.val := by
  unfold outsidePerm
  rw [Equiv.Perm.subtypePerm_zpow]
  rfl

@[simp] theorem outsidePerm_pow_val {A : Type*} (p : Equiv.Perm A) (h : A) (j : ℕ)
    (u : Outside p h) : ((outsidePerm p h ^ j) u).val=(p^j) u.val := by
  simpa only [zpow_natCast] using outsidePerm_zpow_val p h (j : ℤ) u

section DFA
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

/-- With three outside states, the short phase must really rotate independently
of the exit cycle. In particular none of the outside states can be fixed. -/
theorem three_short_periods (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hn : x≠y)
    (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x∉PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h)
    (hl : 13≤Nat.card (PairOrbits.Points p h))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    (hr : Nat.card (Outside p h)=3) :
    (cyclePeriod p h).Coprime 3 ∧ ∀ z : Outside p h, cyclePeriod p z.val=3 := by
  classical
  let L := cyclePeriod p h
  let R := Outside p h
  let r := outsidePerm p h
  let e : R ≃ Fin 3 := Finite.equivFinOfCardEq hr
  let k := e.permCongrHom
  let q := k (r^L)
  let q0 := k r
  let x' : R := ⟨x,hx⟩
  let y' : R := ⟨y,hy⟩
  have Lc : L=Nat.card (PairOrbits.Points p h) := PairOrbits.point_period_card p h
  have card := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
  rw [Nat.card_sum] at card
  change Nat.card (PairOrbits.Points p h)+Nat.card R=_ at card
  have hR : Nat.card R=3 := hr
  have notTwo : q^2≠1 := by
    intro two
    have n : e x'≠e y' := fun E => hn (congrArg Subtype.val (e.injective E))
    obtain ⟨C,c⟩ := two_phase_color q (e x') (e y') n two
    let H (z : F.CoreState D) : Bool := if off : z∉PairOrbits.Points p h then C (e ⟨z,off⟩) else false
    have phase (j : ℤ) (hfix : (p^j) h=h) :
        ∃ x y : F.CoreState D, x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h ∧
          D.step x.val (!a)=D.step y.val (!a) ∧ H ((p^j) x)≠H ((p^j) y) := by
      obtain ⟨i,E⟩ := (fixed_phase_iff_dvd p h j).1 hfix
      have effect (u : R) : H ((p^j) u.val)=C ((q^i) (e u)) := by
        have o : (p^j) u.val∉PairOrbits.Points p h :=
          fun J => u.prop ((PairOrbits.points_shift_iff p h u.val j).1 J)
        have V : (r^j) u=⟨(p^j) u.val,o⟩ := Subtype.ext (outsidePerm_zpow_val p h j u)
        have K : (q^i) (e u)=e ((r^j) u) := by
          change (k (r^L)^i) (e u)=_
          rw [←map_zpow]
          have W : (r^L)^i=r^j := by
            rw [E,zpow_mul,zpow_natCast]
          rw [W]
          change e ((r^j) (e.symm (e u)))=_
          rw [e.symm_apply_apply]
        unfold H
        rw [dif_pos o,←V,←K]
      exact ⟨x,y,hx,hy,hm,by rw [←show x'.val=x from rfl,←show y'.val=y from rfl,effect,effect]; exact c i⟩
    have B := one_hole_phase_budget D F a p hp h he (by omega) H phase
    change 2*Nat.card (PairOrbits.Points p h)+2^Nat.card R≤_ at B
    rw [hR,show 2^3=8 by decide,←Lc] at B
    rw [←Lc,hR] at card
    omega
  obtain ⟨_,qNoFix⟩ := (fin_three_phase_cases q).resolve_right (fun E => notTwo E.1)
  have q0three : q0^3=1 := by
    apply (fin_three_order_cases q0).resolve_left
    intro E
    apply notTwo
    change (k (r^L))^2=1
    rw [map_pow]
    change (q0^L)^2=1
    rw [←pow_mul,Nat.mul_comm,pow_mul,E,one_pow]
  have r3 : r^3=1 := k.injective (by rw [map_pow,map_one]; exact q0three)
  have not3 : ¬3∣L := by
    rintro ⟨v,V⟩
    have I : q=1 := by
      change k (r^L)=1
      rw [V,pow_mul,r3,one_pow,map_one]
    exact qNoFix 0 (by simp [I])
  refine ⟨((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 not3).symm,?_⟩
  intro z
  have act : (p^(3:ℤ)) z.val=z.val := by
    rw [←outsidePerm_zpow_val p h 3 z]
    change ((r^(3:ℤ)) z).val=z.val
    rw [show (3 : ℤ)=(3 : Nat) by decide,zpow_natCast,r3]
    rfl
  have dd : cyclePeriod p z.val ∣ 3 := by
    exact_mod_cast (fixed_phase_iff_dvd p z.val 3).1 act
  rcases (Nat.dvd_prime Nat.prime_three).1 dd with E|E
  · have hz : p z.val=z.val := by
      have A := (fixed_phase_iff_dvd p z.val 1).2 (by rw [E]; simp)
      simpa using A
    have hy' : (r^L) z=z := Subtype.ext
      ((outsidePerm_pow_val p h L z).trans (Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hz L))
    have eZ : q (e z)=e z := by
      change e ((r^L) (e.symm (e z)))=e z
      rw [e.symm_apply_apply,hy']
    exact (qNoFix _ eZ).elim
  · exact E

end DFA

section Uniqueness
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

private theorem fin_three_exhaust :
    ∀ a b c : Fin 3, a≠b → a≠c → b≠c → ∀ z, z=a ∨ z=b ∨ z=c := by decide

/-- A merger involving a third outside state makes every outside output
read the same bit; that would allow a phase-independent obstruction. -/
theorem three_short_unique_merger (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hn : x≠y)
    (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x∉PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h)
    (hl : 13≤Nat.card (PairOrbits.Points p h))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    (hr : Nat.card (Outside p h)=3) :
    ∀ u v : Outside p h, u≠v → D.step u.val.val (!a)=D.step v.val.val (!a) →
      (u.val=x ∧ v.val=y) ∨ (u.val=y ∧ v.val=x) := by
  classical
  let R := Outside p h
  let e : R ≃ Fin 3 := Finite.equivFinOfCardEq hr
  let x' : R := ⟨x,hx⟩
  let y' : R := ⟨y,hy⟩
  let T (z : R) : Q := D.step z.val.val (!a)
  have xy : x'≠y' := fun E => hn (congrArg Subtype.val E)
  have txy : T x'=T y' := hm
  have forbidden : ¬(∀ z : R, T z=T x') := by
    intro eq
    let H (z : F.CoreState D) := decide (z=x)
    have block (j : ℤ) (_ : (p^j) h=h) :
        ∃ u v : F.CoreState D, u∉PairOrbits.Points p h ∧ v∉PairOrbits.Points p h ∧
          D.step u.val (!a)=D.step v.val (!a) ∧ H ((p^j) u)≠H ((p^j) v) := by
      let u := (outsidePerm p h ^ (-j)) x'
      let v := (outsidePerm p h ^ (-j)) y'
      have act (z : R) : (p^j) ((outsidePerm p h ^ (-j)) z).val=z.val := by
        rw [outsidePerm_zpow_val]
        change (p^j*p^(-j)) z.val=z.val
        rw [←zpow_add,add_neg_cancel,zpow_zero]
        rfl
      refine ⟨u.val,v.val,u.prop,v.prop,(eq u).trans (eq v).symm,?_⟩
      change H ((p^j) ((outsidePerm p h ^ (-j)) x').val)≠
        H ((p^j) ((outsidePerm p h ^ (-j)) y').val)
      rw [act,act]
      simp [H,x',y',hn.symm]
    have B := one_hole_phase_budget D F a p hp h he (by omega) H block
    change 2*Nat.card (PairOrbits.Points p h)+2^Nat.card R≤_ at B
    rw [show Nat.card R=3 from hr,show 2^3=8 by decide] at B
    have card := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
    rw [Nat.card_sum] at card
    change Nat.card (PairOrbits.Points p h)+Nat.card R=_ at card
    rw [show Nat.card R=3 from hr] at card
    omega
  have other (z : R) (zx : z≠x') (zy : z≠y') : T z≠T x' := by
    intro tz
    apply forbidden
    intro w
    have L (a b : R) (ne : a≠b) : e a≠e b := fun E => ne (e.injective E)
    rcases fin_three_exhaust (e x') (e y') (e z) (L _ _ xy)
      (L _ _ zx.symm) (L _ _ zy.symm) (e w) with W|W|W
    · rw [e.injective W]
    · rw [e.injective W,txy]
    · rw [e.injective W,tz]
  intro u v hnuv same
  change T u=T v at same
  have all (z w : R) (zn : z≠w) (tw : T z=T w) : z=x' ∨ z=y' := by
    by_contra! J
    have J' := other z J.1 J.2
    have L (a b : R) (ne : a≠b) : e a≠e b := fun E => ne (e.injective E)
    rcases fin_three_exhaust (e x') (e y') (e z) (L _ _ xy)
      (L _ _ J.1.symm) (L _ _ J.2.symm) (e w) with W|W|W
    · exact J' (tw.trans (congrArg T (e.injective W)))
    · exact J' (tw.trans ((congrArg T (e.injective W)).trans txy.symm))
    · exact zn (e.injective W).symm
  rcases all u v hnuv same with U|U <;> rcases all v u hnuv.symm same.symm with V|V
  · exact (hnuv (U.trans V.symm)).elim
  · exact Or.inl ⟨congrArg Subtype.val U,congrArg Subtype.val V⟩
  · exact Or.inr ⟨congrArg Subtype.val U,congrArg Subtype.val V⟩
  · exact (hnuv (U.trans V.symm)).elim

end Uniqueness
end ReversalFormal.ExitObstructions
