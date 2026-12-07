import ReversalFormal.OutsideTwo

namespace ReversalFormal

theorem perm_pow_rep_zpow {A : Type*} [Finite A] (p : Equiv.Perm A) (j : ℤ) :
    ∃ n : ℕ, p^n=p^j := by
  have hp := (isOfFinOrder_of_finite p).orderOf_pos
  have h : 0≤ j % (orderOf p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast (Nat.ne_of_gt hp))
  exact ⟨(j % (orderOf p : ℤ)).toNat, by rw [←zpow_natCast,Int.toNat_of_nonneg h,zpow_mod_orderOf]⟩

namespace ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

theorem fixed_phase_iff_dvd {A : Type*} (p : Equiv.Perm A) (h : A) (j : ℤ) :
    (p^j) h=h ↔ (cyclePeriod p h : ℤ)∣j := by
  let e := PairOrbits.pointCoordinates p h
  have sh := PairOrbits.point_integer_shift p h 0 j
  have eh := PairOrbits.point_origin p h
  change (e.symm (0+(j : ZMod (cyclePeriod p h)))).val=(p^j) (e.symm 0).val at sh
  rw [zero_add,eh] at sh
  rw [←ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro E
    have J : e.symm (j : ZMod (cyclePeriod p h))=e.symm 0 := Subtype.ext (sh.trans (E.trans eh.symm))
    exact e.symm.injective J
  · intro E
    rw [E,eh] at sh
    exact sh.symm

/-- From a single base coloring obstructed at every phase fixing the exit,
produce two masks per hole in addition to all full-exit-cycle masks. -/
theorem one_hole_phase_budget (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h})
    (hl : 3≤Nat.card (PairOrbits.Points p h))
    (C : F.CoreState D → Bool)
    (blocked : ∀ j : ℤ, (p^j) h=h →
      ∃ x y : F.CoreState D, x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h ∧
        D.step x.val (!a)=D.step y.val (!a) ∧ C ((p^j) x)≠C ((p^j) y)) :
    2*Nat.card (PairOrbits.Points p h)+2^Nat.card {z // z∉PairOrbits.Points p h} ≤ F.deficit D := by
  classical
  let L := PairOrbits.Points p h
  let R := {z // z∉L}
  have hL : h∈L := ⟨0,by simp⟩
  let Base (b : Bool) : Mask (F.CoreState D) :=
    fun z => if z∈L then decide (z≠h) else if b then !C z else C z
  have M (b : Bool) : ¬F.CoreHit D (Base b) := by
    intro hit
    have inc : (cycleSites D F p h).erase h ⊆ occupied (Base b) := by
      intro z hz
      obtain ⟨hn,hz⟩ := Finset.mem_erase.1 hz
      rw [mem_occupied]
      have J : z∈L := (mem_cycleSites D F p h z).1 hz
      simp [Base,J,hn]
    have card := Finset.card_le_card inc
    rw [Finset.card_erase_of_mem ((mem_cycleSites D F p h h).2 hL),cycleSites_card] at card
    obtain ⟨Y,j,hf,hz,E⟩ := ordinary_representation_for_heavy_hit D F a p hp h he hit (by omega)
    have hE : h∈exits D F (!a) := by simp [he]
    have hole := (ordinary_gate_exit_and_merge D F a p hE (x:=h) (y:=h) rfl j Y.val hf hz E).1
    have lat : (p^(-(j:ℤ))) h∈L := ⟨-(j:ℤ),rfl⟩
    have isH : (p^(-(j:ℤ))) h=h := by
      change (if (p^(-(j:ℤ))) h∈L then decide ((p^(-(j:ℤ))) h≠h) else _) = false at hole
      rw [if_pos lat] at hole
      simpa only [decide_eq_false_iff_not,not_not] using hole
    obtain ⟨x,y,hx,hy,hxy,Dif⟩ := blocked _ isH
    have J := (ordinary_gate_exit_and_merge D F a p hE hxy j Y.val hf hz E).2
    have xo : (p^(-(j:ℤ))) x∉L := fun H => hx ((PairOrbits.points_shift_iff p h x _).1 H)
    have yo : (p^(-(j:ℤ))) y∉L := fun H => hy ((PairOrbits.points_shift_iff p h y _).1 H)
    unfold Base at J
    rw [if_neg xo,if_neg yo] at J
    cases b <;> exact Dif (by simpa using J)
  have invp (j : ℤ) (z : F.CoreState D) : (p^j) ((p^(-j)) z)=z := by
    change (p^j*p^(-j)) z=z
    rw [←zpow_add,add_neg_cancel,zpow_zero]
    rfl
  have rep (i : L) : ∃ j : ℤ, (p^(-j)) h=i.val := by
    obtain ⟨j,J⟩ := i.prop
    exact ⟨-j,by simpa using J⟩
  let phase (i : L) := Classical.choose (rep i)
  have phase_eq (i : L) : (p^(-phase i)) h=i.val := Classical.choose_spec (rep i)
  let X (b : Bool) (i : L) : Mask (F.CoreState D) := fun z => Base b ((p^(phase i)) z)
  have on (b : Bool) (i : L) (z : F.CoreState D) (hz : z∈L) :
      X b i z=decide (z≠i.val) := by
    have H := (PairOrbits.points_shift_iff p h z (phase i)).2 hz
    have e : (p^(phase i)) i.val=h := by rw [←phase_eq,invp]
    have J : (p^(phase i)) z=h ↔ z=i.val := by rw [←e]; exact (p^(phase i)).injective.eq_iff
    change (if (p^(phase i)) z∈L then decide ((p^(phase i)) z≠h) else _) = _
    rw [if_pos H]
    simp only [ne_eq,J]
  let f : Bool × L → F.Missing D := fun u => ⟨X u.1 u.2,by
    obtain ⟨n,hn⟩ := perm_pow_rep_zpow p (phase u.2)
    change ¬F.CoreHit D (fun z => Base u.1 ((p^(phase u.2)) z))
    rw [←hn]
    exact (coreMissing_pow_iff D F a p hp n _).2 (M u.1)⟩
  let g : Mask R → F.Missing D :=
    fun Y => ⟨fillCycle D F p h Y,all_full_cycle_absent D F a p hp h he (by omega) Y⟩
  have fi : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ E
    have J : X b i=X c j := congrArg Subtype.val E
    have ij : i=j := by
      apply Subtype.ext
      by_contra U
      have Z := congrFun J i.val
      rw [on b i i.val i.prop,on c j i.val i.prop] at Z
      simp [U] at Z
    subst j
    obtain ⟨x,y,hx,hy,_,_⟩ := blocked 0 (by simp)
    have Z := congrFun J ((p^(-phase i)) x)
    change Base b ((p^(phase i)) ((p^(-phase i)) x))=
      Base c ((p^(phase i)) ((p^(-phase i)) x)) at Z
    rw [invp] at Z
    have Xo : x∉L := hx
    have B : b=c := by
      cases b <;> cases c <;> cases hxv : C x <;> simp [Base,Xo,hxv] at Z ⊢
    exact Prod.ext B rfl
  have gi : Function.Injective g := fun _ _ E =>
    fillCycle_injective D F p h (congrArg Subtype.val E)
  have di (u : Bool × L) (v : Mask R) : f u≠g v := by
    intro E
    have J := congrFun (congrArg (fun z : F.Missing D => z.val) E) u.2.val
    change X u.1 u.2 u.2.val=fillCycle D F p h v u.2.val at J
    rw [on u.1 u.2 u.2.val u.2.prop] at J
    simp [fillCycle,u.2.prop] at J
  letI : Fintype R := Fintype.ofFinite _
  have H := Nat.card_le_card_of_injective _ (fi.sumElim gi di)
  rw [Nat.card_sum,Nat.card_prod,Nat.card_fun] at H
  simpa [L,R,PrefixNormalForm.deficit] using H

end ExitObstructions
end ReversalFormal
