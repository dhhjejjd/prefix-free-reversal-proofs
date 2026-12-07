import ReversalFormal.ParityCrossingObstruction

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_inj)
open ReversalFormal.TopBand (bitCount)

private theorem long_pull_at (P : Spec l d) (h : L l) (k : Nat)
    (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (z : L l) :
    longPullEquiv P k (prevLong (turn (P.perm.toFun z) k))=turn z k := by
  rw [longPull_apply,prevLong_step,pullLong,
    (turn_anchor h (Nat.dvd_lcm_left (l+1) (d+1)) K lh).1,P.perm.left_inv]

private theorem phase_rotated (T : Mask (Pos l d m)) (localPhase : HasLocalPhase T) (k : Nat) :
    HasLocalPhase (rotated T k) := by
  induction k with
  | zero =>
    have E : rotated T 0=T := by
      funext x
      cases x <;> simp [rotated,coreTurn,CoprimeThree.turn_zero]
    rwa [E]
  | succ k ih =>
    obtain ⟨t,T'⟩ := ih
    have E := phase_shift_down (rotated T k) t T'
    rw [rotated_comp,show 1+k=k+1 by omega] at E
    exact ⟨_,E⟩

private theorem explicit_gate_supplies_local (P : Spec l d) {T Z : Mask (Pos l d m)} (k : Nat)
    (Zc : CoreOnly Z) (Zl : HasLocalPhase Z) (K : k≤Nat.lcm (l+1) (d+1))
    (E : rotated T k=back P (rotated Z (k+(Nat.lcm (l+1) (d+1)-1)))) :
    ∃ Y v, CoreOnly Y ∧ T=rotated (back P Y) v ∧ HasLocalPhase Y := by
  let N := Nat.lcm (l+1) (d+1)
  let Y := rotated Z (k+(N-1))
  refine ⟨Y,N-k,Zc,?_,phase_rotated Z Zl _⟩
  rw [show back P Y=rotated T k from E.symm,rotated_comp,show N-k+k=N by omega]
  exact (funext (fun z => congrArg T (coreTurn_period z))).symm

/-- The positive half is genuinely weaker than global reachability: no
parity preservation is assumed away from the pivot's image. -/
theorem odd_pivot_image_local_predecessor (P : Spec l d) (pivot : P.pivot=turn 0 1)
    (odd : (P.perm.toFun P.pivot).val%2=1)
    (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (localPhase : HasLocalPhase T) :
    ∃ Y v, CoreOnly Y ∧ T=rotated (back P Y) v ∧ HasLocalPhase Y := by
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right _ _
  have hl : 0<l := by obtain ⟨x,E⟩ := evL; omega
  obtain ⟨h,r,H,h0,R⟩ := find_tie_at T q2 localPhase
  by_cases Z : ∃ j : S d, Same j r ∧ row T j=false ∧ row T (turn j 2)=false
  · obtain ⟨j,J,j0,j2⟩ := Z
    have A : h.val≡j.val [MOD q l d] := by rw [q2]; exact H.trans J.symm
    obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 A
    have K' : k≤Nat.lcm (l+1) (d+1) := by omega
    let Y := twistedInverse P T k h j false (T (.long (turn h 1)))
    let x := prevLong (turn (P.perm.toFun P.pivot) k)
    have E : longPullEquiv P k x=turn h 1 := by
      dsimp only [x]
      rw [long_pull_at P h k K' lh,pivot,turn_plus_comm,lh]
    have Hx : Y (.long x)=false := by
      dsimp only [Y]
      rw [twisted_long_formula,E,if_neg (boundary_points_ne hl h),if_pos rfl,j0]
    have px : x.val%2=j.val%2 := by
      have U := mod_turn x 1 evL
      change (turn (prevLong (turn (P.perm.toFun P.pivot) k)) 1).val%2=_ at U
      rw [prevLong_step,mod_turn _ _ evL] at U
      have V := mod_turn (0:L l) k evL
      rw [lh,Fin.val_zero,Nat.zero_add] at V
      unfold Same at J
      omega
    have tie : row Y j=row Y (turn j 2) := by
      have ne : turn j 2≠j := fun F => alternating_tag D4 j (by rw [F])
      change (swapInverse T h j false (T (.long (turn h 1)))) (.short j)=
        (swapInverse T h j false (T (.long (turn h 1)))) (.short (turn j 2))
      simp [swapInverse,ne]
    exact explicit_gate_supplies_local P k ⟨rfl,rfl⟩ (short_tie_at Y q2 x j px Hx tie) K'
      (twistedInverse_actual_explicit P pivot q2 hd T C h j k K' lh sj h0 (j0.trans j2.symm)
        false (T (.long (turn h 1)))).1
  · have no (x : S d) (X : Same x r) (A : row T x=false) :
        row T (turn x 2)=true := Bool.eq_true_of_not_eq_false (fun B => Z ⟨x,X,A,B⟩)
    have R1 : row T r=true := Bool.eq_true_of_not_eq_false (fun U => Z ⟨r,rfl,U,R.symm.trans U⟩)
    obtain ⟨j,J,j0,j2,w,W,S⟩ := splice_retains_eq D4 (by omega) r (row T)
      (oppositeRow T) (tailBit T m0) no ⟨r,rfl,R1,R.symm.trans R1⟩
    have A : h.val≡j.val [MOD q l d] := by rw [q2]; exact H.trans J.symm
    obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 A
    have K' : k≤Nat.lcm (l+1) (d+1) := by omega
    let Y := twistedInverse P T k h j false false
    have E : longPullEquiv P k (prevLong h)=h := by
      simpa only [P.fixes_zero,lh] using long_pull_at P h k K' lh (0:L l)
    have Hx : Y (.long (prevLong h))=false := by
      dsimp only [Y]
      rw [twisted_long_formula,E,if_pos rfl]
    have tie : row Y (turn w 1)=row Y (turn (turn w 1) 2) :=
      splice_pair_actual T h j w evD m0 (W.trans J.symm) S
    exact explicit_gate_supplies_local P k ⟨rfl,rfl⟩ (short_tie_at Y q2 _ _
      (prevLong_parity h w j evL evD (H.trans J.symm) (W.trans J.symm)) Hx tie) K'
      (twistedInverse_actual_explicit P pivot q2 hd T C h j k K' lh sj h0 (j0.trans j2.symm) false false).1


/-- Complete dichotomy for universal survival of the two-step local test.
This theorem does not identify survival with global reachability. -/
theorem pivot_parity_two_step_dichotomy (P : Spec l d) (pivot : P.pivot=turn 0 1)
    (q2 : q l d=2) (D8 : 8∣d+1) (m0 : 0<m) :
    (∀ T : Mask (Pos l d m), CoreOnly T → HasLocalPhase T → twoStepCheck P T=true)
      ↔ (P.perm.toFun P.pivot).val%2=1 := by
  have DD : 8≤d+1 := Nat.le_of_dvd (by omega) D8
  have hd : 3*q l d≤d+1 := by omega
  constructor
  · intro H
    by_contra! even
    have cross : (P.perm.toFun P.pivot).val%2=0 := by omega
    let T := crossingMask (d:=d) (0:L l) (0:Fin 4) (fun _ : Fin (m-1) => false)
    obtain ⟨C,L,_,No⟩ := crossingMask_diagnostics P cross q2 D8 m0 (0:L l) 0 (fun _ => false)
    obtain ⟨Y,k,YC,E,YL⟩ := (twoStepCheck_iff P hd T C).1 (H T C L)
    exact No Y k YC E YL
  · intro odd T C L
    exact (twoStepCheck_iff P hd T C).2 (odd_pivot_image_local_predecessor P pivot odd q2
      ((show (4:Nat)∣8 by decide).trans D8) hd m0 T C L)


/-- Unanchored local history: every earlier node must be locally admissible,
but no seed is required at its left end. -/
def LocalHistory (P : Spec l d) (m : Nat) : Nat → Mask (Pos l d m) → Prop
  | 0,T => CoreOnly T ∧ HasLocalPhase T
  | n+1,T => (CoreOnly T ∧ HasLocalPhase T) ∧
    ∃ Y k, T=rotated (back P Y) k ∧ LocalHistory P m n Y

/-- For odd pivot images, any number of unanchored checks collapses back
to the first local invariant. This is not the seed-anchored gate depth. -/
theorem odd_pivot_image_unanchored_history (P : Spec l d) (pivot : P.pivot=turn 0 1)
    (odd : (P.perm.toFun P.pivot).val%2=1)
    (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (n : Nat) (T : Mask (Pos l d m)) :
    LocalHistory P m n T ↔ CoreOnly T ∧ HasLocalPhase T := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih =>
    constructor
    · exact And.left
    · rintro ⟨C,L⟩
      obtain ⟨Y,k,YC,E,YL⟩ := odd_pivot_image_local_predecessor P pivot odd q2 D4 hd m0 T C L
      exact ⟨⟨C,L⟩,Y,k,E,(ih Y).2 ⟨YC,YL⟩⟩

end ReversalFormal.GeneralGates
