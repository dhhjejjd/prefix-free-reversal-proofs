import ReversalFormal.BadPhaseBudget

namespace ReversalFormal.ExitObstructions

private theorem zmod_three_pin :
    ∀ a b : ZMod 3, a≠b → ∀ t : ZMod 3, ∃ C : ZMod 3→Bool,
      ∀ j : ZMod 3, (C (a+j)=C (b+j)) ↔ j=t := by decide

theorem finite_three_pin {m : Nat} (M : m=3) (a b : ZMod m) (ne : a≠b) (t : ZMod m) :
    ∃ C : ZMod m→Bool, ∀ j : ZMod m, (C (a+j)=C (b+j)) ↔ j=t := by
  subst m
  exact zmod_three_pin a b ne t

theorem orbit_shift_coordinates {A : Type u} (f : Equiv.Perm A) (x : A)
    (z : PairOrbits.Points f x) (j : ℤ) :
    PairOrbits.pointCoordinates f x
      ⟨(f^j) z.val,(PairOrbits.points_shift_iff f x z.val j).2 z.prop⟩ =
      (PairOrbits.pointCoordinates f x) z+(j:ZMod (cyclePeriod f x)) := by
  let c := PairOrbits.pointCoordinates f x
  apply c.symm.injective
  apply Subtype.ext
  rw [c.symm_apply_apply]
  have E := PairOrbits.point_integer_shift f x (c z) j
  change (c.symm (c z+(j:ZMod (cyclePeriod f x)))).val=(f^j) (c.symm (c z)).val at E
  rwa [c.symm_apply_apply,eq_comm] at E

/-- A single merge on a period-3 phase orbit may be compatible, but two
independent period-3 orbits can force incompatible equal phases. -/
theorem disjoint_three_phase_no_coloring {A : Type u} (f : Equiv.Perm A) (x y u v : A)
    (xy : x≠y) (uv : u≠v) (yp : y∈PairOrbits.Points f x) (vp : v∈PairOrbits.Points f u)
    (up : u∉PairOrbits.Points f x)
    (px : cyclePeriod f x=3) (pu : cyclePeriod f u=3) :
    ∃ C : A→Bool, ∀ j : ℤ,
      C ((f^j) x)≠C ((f^j) y) ∨ C ((f^j) u)≠C ((f^j) v) := by
  classical
  let X := PairOrbits.Points f x
  let U := PairOrbits.Points f u
  let e := PairOrbits.pointCoordinates f x
  let d := PairOrbits.pointCoordinates f u
  let x' : X := ⟨x,0,by simp⟩
  let y' : X := ⟨y,yp⟩
  let u' : U := ⟨u,0,by simp⟩
  let v' : U := ⟨v,vp⟩
  have eN : e x'≠e y' := fun E => xy (congrArg Subtype.val (e.injective E))
  have dN : d u'≠d v' := fun E => uv (congrArg Subtype.val (d.injective E))
  obtain ⟨B,b⟩ := finite_three_pin px (e x') (e y') eN 0
  obtain ⟨C,c⟩ := finite_three_pin pu (d u') (d v') dN 1
  let col (z : A) := if hx : z∈X then B (e ⟨z,hx⟩) else
    if hu : z∈U then C (d ⟨z,hu⟩) else false
  have D : Disjoint X U := PairOrbits.points_disjoint f x u up
  have onX (z : X) (j : ℤ) : col ((f^j) z.val)=B (e z+(j:ZMod (cyclePeriod f x))) := by
    have M : (f^j) z.val∈X := (PairOrbits.points_shift_iff f x z.val j).2 z.prop
    unfold col
    rw [dif_pos M]
    exact congrArg B (orbit_shift_coordinates f x z j)
  have onU (z : U) (j : ℤ) : col ((f^j) z.val)=C (d z+(j:ZMod (cyclePeriod f u))) := by
    have M : (f^j) z.val∈U := (PairOrbits.points_shift_iff f u z.val j).2 z.prop
    have N : (f^j) z.val∉X := fun H => (Set.disjoint_left.1 D H M)
    unfold col
    rw [dif_neg N,dif_pos M]
    exact congrArg C (orbit_shift_coordinates f u z j)
  refine ⟨col,?_⟩
  intro j
  by_contra! E
  have V : col ((f^j) x'.val)=col ((f^j) y'.val) := E.1
  rw [onX,onX] at V
  have W : col ((f^j) u'.val)=col ((f^j) v'.val) := E.2
  rw [onU,onU] at W
  have V0 := (ZMod.intCast_zmod_eq_zero_iff_dvd j _).1 ((b _).1 V)
  have W1 : ((j-1:ℤ) : ZMod (cyclePeriod f u))=0 := by
    rw [Int.cast_sub,Int.cast_one,(c _).1 W,sub_self]
  have W0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (j-1) _).1 W1
  rw [px] at V0
  rw [pu] at W0
  have bad : (3:ℤ)∣1 := by
    have J := dvd_sub V0 W0
    simpa using J
  exact (by decide : ¬(3:ℤ)∣1) bad

section DFA
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
theorem disjoint_three_mergers_exceed_band (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y u v : F.CoreState D)
    (he : exits D F (!a)={h}) (xy : x≠y) (uv : u≠v)
    (m1 : D.step x.val (!a)=D.step y.val (!a))
    (m2 : D.step u.val (!a)=D.step v.val (!a))
    (hl : 13≤Nat.card (PairOrbits.Points p h)) (hk : 17≤Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    (yp : y∈PairOrbits.Points (p^cyclePeriod p h) x)
    (vp : v∈PairOrbits.Points (p^cyclePeriod p h) u)
    (up : u∉PairOrbits.Points (p^cyclePeriod p h) x)
    (px : cyclePeriod (p^cyclePeriod p h) x=3)
    (pu : cyclePeriod (p^cyclePeriod p h) u=3) : False := by
  classical
  obtain ⟨hx,hy⟩ := all_mergers_outside D F a p hp h x y he xy m1 hk hd
  obtain ⟨hu,hv⟩ := all_mergers_outside D F a p hp h u v he uv m2 hk hd
  obtain ⟨C,H⟩ := disjoint_three_phase_no_coloring (p^cyclePeriod p h) x y u v xy uv yp vp up px pu
  have blocked (j : ℤ) (J : (p^j) h=h) :
      ∃ x y : F.CoreState D, x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h ∧
        D.step x.val (!a)=D.step y.val (!a) ∧ C ((p^j) x)≠C ((p^j) y) := by
    obtain ⟨k,K⟩ := (fixed_phase_iff_dvd p h j).1 J
    rw [K,zpow_mul,zpow_natCast]
    rcases H k with E|E
    · exact ⟨x,y,hx,hy,m1,E⟩
    · exact ⟨u,v,hu,hv,m2,E⟩
  have B := one_hole_phase_budget D F a p hp h he (by omega) C blocked
  let r := Nat.card (Outside p h)
  have lo : 3≤r := outside_at_least_three_of_merge D F a p hp h x y he xy m1 hl hk hd
  have card := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
  rw [Nat.card_sum] at card
  change Nat.card (PairOrbits.Points p h)+r=_ at card
  change 2*Nat.card (PairOrbits.Points p h)+2^r≤_ at B
  have P : r≤2^r := by
    induction r with
    | zero => decide
    | succ r ih =>
      have b : 1≤2^r := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ]
      omega
  omega

end DFA
end ReversalFormal.ExitObstructions
