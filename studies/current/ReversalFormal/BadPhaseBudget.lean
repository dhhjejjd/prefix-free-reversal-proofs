import ReversalFormal.ActualPhaseColors

namespace ReversalFormal.ExitObstructions
open ReversalFormal.PhaseColorCount
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)

abbrev BadPhaseColors (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D) :=
  {C : Mask (Outside p h) // C∉phaseAdmissible D F a p h}

theorem phase_bad_count (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D) :
    Nat.card (BadPhaseColors D F a p h)+(phaseAdmissible D F a p h).card =
      2^Nat.card (Outside p h) := by
  classical
  let R := Outside p h
  letI : Fintype R := Fintype.ofFinite _
  have H := Nat.card_congr (Equiv.sumCompl
    (fun C : Mask R => C∈phaseAdmissible D F a p h))
  rw [Nat.card_sum,Nat.card_fun] at H
  have e : Nat.card ↥(phaseAdmissible D F a p h)=(phaseAdmissible D F a p h).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [e] at H
  simpa [Nat.add_comm,R] using H

theorem phase_bad_missing (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 3≤Nat.card (PairOrbits.Points p h))
    (off : ∀ x y : F.CoreState D, x≠y → D.step x.val (!a)=D.step y.val (!a) →
      x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h)
    (C : BadPhaseColors D F a p h) :
    ¬F.CoreHit D (phaseOneHole D F p h C.val) := by
  intro hit
  have hh : h∈PairOrbits.Points p h := ⟨0,by simp⟩
  have heavy := one_long_hole_heavy D F p h hl (phaseOneHole D F p h C.val)
    ⟨h,hh⟩ (phaseOneHole_on D F p h C.val)
  obtain ⟨j,P,_,E⟩ := rotated_gate_of_heavy_hit D F a p hp h he _ hit heavy
  exact C.prop ((phase_compatible_iff D F a p h he off C.val).2 ⟨j,P,E⟩)

/-- Each bad short coloring produces one distinct missing mask per long
hole, in addition to the masks with the entire exit cycle occupied. -/
theorem bad_phase_deficit_budget (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 3≤Nat.card (PairOrbits.Points p h))
    (off : ∀ x y : F.CoreState D, x≠y → D.step x.val (!a)=D.step y.val (!a) →
      x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h) :
    Nat.card (PairOrbits.Points p h) * Nat.card (BadPhaseColors D F a p h) +
      2^Nat.card (Outside p h) ≤ F.deficit D := by
  classical
  let A := BadPhaseColors D F a p h
  let L := PairOrbits.Points p h
  let R := Outside p h
  have rep (i : L) : ∃ j : ℕ, (p^(-(j:ℤ))) h=i.val := by
    obtain ⟨j,J⟩ := i.prop
    obtain ⟨n,N⟩ := perm_pow_rep_zpow p (-j)
    refine ⟨n,?_⟩
    rw [zpow_neg,zpow_natCast,N,←zpow_neg,neg_neg]
    exact J
  let t (i : L) := Classical.choose (rep i)
  have T (i : L) : (p^(-(t i:ℤ))) h=i.val := Classical.choose_spec (rep i)
  let W (i : L) (C : A) : Mask (F.CoreState D) :=
    fun z => phaseOneHole D F p h C.val ((p^(t i)) z)
  have on (i : L) (C : A) (z : F.CoreState D) (zl : z∈L) :
      W i C z=decide (z≠i.val) := by
    have e : (p^(t i)) i.val=h := by rw [←T,inverse_shift]
    have M : (p^(t i)) z∈L := by
      rw [←zpow_natCast]
      exact (PairOrbits.points_shift_iff p h z _).2 zl
    change phaseOneHole D F p h C.val ((p^(t i)) z)=_
    rw [phaseOneHole_on D F p h C.val _ M,←e]
    simp only [ne_eq,(p^(t i)).injective.eq_iff]
  let f : L × A → F.Missing D :=
    fun z => ⟨W z.1 z.2,(coreMissing_pow_iff D F a p hp _ _).2
      (phase_bad_missing D F a p hp h he hl off z.2)⟩
  have fi : Function.Injective f := by
    rintro ⟨i,A0⟩ ⟨j,B0⟩ E
    have H : W i A0=W j B0 := congrArg Subtype.val E
    have ij : i=j := by
      apply Subtype.ext
      by_contra N
      have K := congrFun H i.val
      rw [on i A0 i.val i.prop,on j B0 i.val i.prop] at K
      simp [N] at K
    subst j
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      funext z
      have K := congrFun H ((p^(-(t i:ℤ))) z.val)
      change phaseOneHole D F p h A0.val ((p^(t i)) ((p^(-(t i:ℤ))) z.val))=
        phaseOneHole D F p h B0.val ((p^(t i)) ((p^(-(t i:ℤ))) z.val)) at K
      rwa [inverse_shift,phaseOneHole_off D F p h A0.val z,phaseOneHole_off D F p h B0.val z] at K
  let g : Mask R → F.Missing D := fun Y =>
    ⟨fillCycle D F p h Y,all_full_cycle_absent D F a p hp h he (by omega) Y⟩
  have gi : Function.Injective g := fun _ _ H =>
    fillCycle_injective D F p h (congrArg Subtype.val H)
  have dis (z : L × A) (Y : Mask R) : f z≠g Y := by
    intro E
    have G := congrFun (congrArg (fun W : F.Missing D => W.val) E) z.1.val
    change W z.1 z.2 z.1.val=fillCycle D F p h Y z.1.val at G
    rw [on z.1 z.2 z.1.val z.1.prop] at G
    simp [fillCycle,z.1.prop] at G
  letI : Fintype R := Fintype.ofFinite _
  have H := Nat.card_le_card_of_injective _ (fi.sumElim gi dis)
  rw [Nat.card_sum,Nat.card_prod,Nat.card_fun] at H
  simpa [L,A,R,PrefixNormalForm.deficit] using H

theorem bad_phase_deficit_numeric (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 3≤Nat.card (PairOrbits.Points p h))
    (off : ∀ x y : F.CoreState D, x≠y → D.step x.val (!a)=D.step y.val (!a) →
      x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h) :
    Nat.card (PairOrbits.Points p h) *
      (2^Nat.card (Outside p h)-(phaseAdmissible D F a p h).card) +
      2^Nat.card (Outside p h) ≤ F.deficit D := by
  have H := phase_bad_count D F a p h
  have E : 2^Nat.card (Outside p h)-(phaseAdmissible D F a p h).card =
      Nat.card (BadPhaseColors D F a p h) := by omega
  rw [E]
  exact bad_phase_deficit_budget D F a p hp h he hl off

end ReversalFormal.ExitObstructions
