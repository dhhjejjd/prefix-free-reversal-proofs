import ReversalFormal.OddPivotNonempty

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn)
open ReversalFormal.TopBand (bitCount)

private theorem twolong_of_phase (h : L l) (ev : 2∣l+1) (LL : 4≤l+1) :
    ∃ z : L l, z≠h ∧ z.val%2=h.val%2 := by
  refine ⟨turn h 2,?_,same_step h ev⟩
  intro E
  have q : turn (turn (0:L l) 2) h.val=turn (0:L l) h.val := by
    rw [turn_plus_comm,CoprimeThree.turn_start,E]
  have v := congrArg Fin.val (CoprimeThree.turn_inj _ q)
  change (0+2)%(l+1)=0 at v
  rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)] at v
  omega

/-- At empty long, a short 11 is enough: its conservative capture creates
one long occupant, leaving a hole in the same phase as the resulting 00. -/
theorem parity_empty_long_eleven_unit_rise_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false) (j : S d)
    (j1 : row T j=true) (j2 : row T (turn j 2)=true) :
    ∃ X, BackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T ∧
      ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  let h : L l := ⟨j.val%2,by omega⟩
  have par : h.val%2=j.val%2 := Nat.mod_mod _ _
  have pa : h.val≡j.val [MOD q l d] := by rw [q2]; exact par
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 pa
  have K' : k≤Nat.lcm (l+1) (d+1) := by omega
  let Y := twistedInverse P T k h j false false
  obtain ⟨A,E⟩ := twistedInverse_actual P pivot1 q2 hd T C h j k K' lh sj (empty h)
    (j1.trans j2.symm) false false
  have EY : canonicalPotential Y=canonicalPotential T := by simpa [empty,bitCount] using E.symm
  let z := capturedLong P k
  have Zp : longPullEquiv P k z=turn h 1 := pull_at_capture P pivot1 h k K' lh
  have lone (x : L l) : Y (.long x)=true ↔ x=z := by
    change twistedInverse P T k h j false false (.long x)=true ↔ x=z
    rw [twisted_long_formula]
    have Z (e : longPullEquiv P k x=turn h 1) : x=z :=
      (longPullEquiv P k).injective (e.trans Zp.symm)
    by_cases u : longPullEquiv P k x=h
    · have n : x≠z := by
        intro v
        rw [v,show longPullEquiv P k z=turn h 1 from Zp] at u
        exact boundary_points_ne (by omega) h u
      simp [u,n]
    by_cases v : longPullEquiv P k x=turn h 1
    · rw [if_neg u,if_pos v,j1,Z v]
      simp
    · have n : x≠z := fun w => v (w.symm ▸ Zp)
      simp [u,v,n,empty]
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have zp : z.val%2=j.val%2 := (capturedLong_phase P odd q2 h k lh).trans par
  obtain ⟨x,xz,xp⟩ := twolong_of_phase z evL LL
  have x0 : Y (.long x)=false := Bool.eq_false_iff.2 (fun E => xz ((lone x).1 E))
  have jt : row Y j=row Y (turn j 2) := keep_active_tie T h j (empty _) D4
  have LY := short_tie_at Y q2 x j (xp.trans zp) x0 jt
  obtain ⟨X,XC,XL,W,B,F⟩ := odd_pivot_nonempty_descent P odd pivot1 q2 D4 hd m0
    Y ⟨rfl,rfl⟩ LY ⟨z,(lone z).2 rfl⟩
  exact ⟨X,BackStep.trans P A.1 B,XC,XL,W.trans EY,fun cap U R => A.2 cap (by omega) (F cap (by omega) R)⟩

/-- The only outstanding reduction is empty long with no short 11 edge. -/
def EmptyLongNoElevenSolver (P : Spec l d) (m : Nat) : Prop :=
  ∀ T : Mask (Pos l d m), CoreOnly T → HasLocalPhase T →
    (∀ x : L l, T (.long x)=false) →
    (∀ j : S d, row T j=true → row T (turn j 2)=false) →
    CappedCoreRun P m (canonicalPotential T+1) T ∨
      (∃ X, BackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
        canonicalPotential X+1=canonicalPotential T ∧
        ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T)

theorem emptyLongParitySolver_of_no_eleven (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1) (solve : EmptyLongNoElevenSolver P m) : EmptyLongParitySolver P m := by
  intro T C L empty
  by_cases E : ∃ j : S d, row T j=true ∧ row T (turn j 2)=true
  · obtain ⟨j,j1,j2⟩ := E
    exact Or.inr (parity_empty_long_eleven_unit_rise_descent P odd pivot1 q2 D4 hd m0 LL T C empty j j1 j2)
  · exact solve T C L empty (fun j J => Bool.eq_false_iff.2 (fun U => E ⟨j,J,U⟩))

end ReversalFormal.GeneralGates
