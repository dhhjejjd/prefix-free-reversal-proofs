import ReversalFormal.ParitySwap

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_zero turn_start)
open ReversalFormal.TopBand (bitCount)

def OddPivotImage (P : Spec l d) : Prop := (P.perm.toFun P.pivot).val%2=1

theorem oddPivot_of_preserves (P : Spec l d) (pres : PreservesLongParity P)
    (pivot : P.pivot=turn 0 1) (q2 : q l d=2) : OddPivotImage P := by
  have ev : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  unfold OddPivotImage
  rw [pres,pivot,mod_turn _ _ ev]
  simp

theorem pull_at_long_predecessor (P : Spec l d) (h : L l) (k : Nat)
    (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (z : L l) :
    longPullEquiv P k (prevLong (turn (P.perm.toFun z) k))=turn z k := by
  rw [longPull_apply,prevLong_step,pullLong,
    (turn_anchor h (Nat.dvd_lcm_left (l+1) (d+1)) K lh).1,P.perm.left_inv]

theorem pull_at_free (P : Spec l d) (h : L l) (k : Nat)
    (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) :
    longPullEquiv P k (prevLong h)=h := by
  simpa only [P.fixes_zero,lh] using pull_at_long_predecessor P h k K lh 0

def capturedLong (P : Spec l d) (k : Nat) : L l :=
  prevLong (turn (P.perm.toFun P.pivot) k)

theorem pull_at_capture (P : Spec l d) (pivot : P.pivot=turn 0 1) (h : L l) (k : Nat)
    (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) :
    longPullEquiv P k (capturedLong P k)=turn h 1 := by
  unfold capturedLong
  rw [pull_at_long_predecessor P h k K lh,pivot,turn_plus_comm,lh]

theorem capturedLong_phase (P : Spec l d) (odd : OddPivotImage P)
    (q2 : q l d=2) (h : L l) (k : Nat) (lh : turn 0 k=h) :
    (capturedLong P k).val%2=h.val%2 := by
  have ev : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have U := mod_turn (capturedLong P k) 1 ev
  change (turn (prevLong (turn (P.perm.toFun P.pivot) k)) 1).val%2=_ at U
  rw [prevLong_step,mod_turn _ _ ev] at U
  have V := mod_turn (0:L l) k ev
  rw [lh,Fin.val_zero,Nat.zero_add] at V
  unfold OddPivotImage at odd
  omega

theorem twist_free_hole (P : Spec l d) (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (k : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (b : Bool) :
    twistedInverse P T k h j false b (.long (prevLong h))=false := by
  rw [twisted_long_formula,pull_at_free P h k K lh,if_pos rfl]

theorem twist_capture_bit (P : Spec l d) (pivot : P.pivot=turn 0 1)
    (T : Mask (Pos l d m)) (h : L l) (j : S d) (hl : 0<l)
    (k : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (b : Bool) :
    twistedInverse P T k h j false b (.long (capturedLong P k))=row T j := by
  rw [twisted_long_formula,pull_at_capture P pivot h k K lh,
    if_neg (boundary_points_ne hl h),if_pos rfl]

theorem twist_occupied_survives (P : Spec l d) (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (k : Nat) (b : Bool) (x : L l) (A : x≠h) (B : x≠turn h 1)
    (H : T (.long x)=true) :
    twistedInverse P T k h j false b (.long ((longPullEquiv P k).symm x))=true := by
  rw [twisted_long_formula,Equiv.apply_symm_apply,if_neg A,if_neg B,H]

theorem twist_preserves_some_occupied (P : Spec l d) (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (k : Nat) (b : Bool) (h0 : T (.long h)=false) (h1 : T (.long (turn h 1))=false)
    (H : ∃ x : L l, T (.long x)=true) :
    ∃ x : L l, twistedInverse P T k h j false b (.long x)=true := by
  obtain ⟨x,H⟩ := H
  exact ⟨_,twist_occupied_survives P T h j k b x (fun E => by rw [E,h0] at H; contradiction)
    (fun E => by rw [E,h1] at H; contradiction) H⟩

theorem twist_same_long (P : Spec l d) (T : Mask (Pos l d m)) (h : L l) (j z : S d)
    (k v : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (V : v≤Nat.lcm (l+1) (d+1))
    (lh : turn 0 k=h) (lv : turn 0 v=h) (tie : row T j=row T z) (b b' : Bool) (x : L l) :
    twistedInverse P T k h j false b (.long x)=twistedInverse P T v h z false b' (.long x) := by
  have E (u : L l) : turn u k=turn u v := by
    rw [←turn_start u,turn_plus_comm (0:L l) u.val k,turn_plus_comm (0:L l) u.val v,lh,lv]
  have S : Function.Surjective (fun y : L l => prevLong (turn (P.perm.toFun y) k)) := by
    apply Finite.surjective_of_injective
    intro a b H
    have G := congrArg (fun x : L l => turn x 1) H
    rw [prevLong_step,prevLong_step] at G
    exact iso_inj P.perm (turn_inj k G)
  obtain ⟨y,rfl⟩ := S x
  dsimp only
  rw [twisted_long_formula,twisted_long_formula,pull_at_long_predecessor P h k K lh]
  rw [E (P.perm.toFun y),pull_at_long_predecessor P h v V lv,E y,tie]

theorem odd_pivot_aligned_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1)
    (hd : 3*q l d≤d+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (H : AlignedLongBoundary T) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  obtain ⟨h,r,Q,h0,h1,tie⟩ := H
  have eL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have eD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  have hl : 0<l := by
    by_contra! F
    have z : l=0 := by omega
    subst l
    simp at eL
  have hg : 6≤d+1 := by omega
  have prepare (j : S d) (J : Same j r) (E : row T j=row T (turn j 2)) :
      ∃ k, k≤Nat.lcm (l+1) (d+1) ∧ (turn 0 k:L l)=h ∧ let X := twistedInverse P T k h j false false
      CappedBackStep P T X ∧ canonicalPotential X+1=canonicalPotential T := by
    have pa : h.val≡j.val [MOD q l d] := by rw [q2]; exact Q.trans J.symm
    obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 pa
    have B := twistedInverse_actual P pivot1 q2 hd T C h j k (by omega) lh sj h0 E false false
    have R := B.2
    simp [bitCount,h1] at R
    exact ⟨k,by omega,lh,B.1,R.symm⟩
  by_cases Z : ∃ j, Same j r ∧ row T j=false ∧ row T (turn j 2)=false
  · obtain ⟨j,J,A,B,w,W,F⟩ := choose_safe_zero eD hg r (row T) Z
    obtain ⟨k,K,lh,back,wp⟩ := prepare j J (A.trans B.symm)
    let Y := twistedInverse P T k h j false false
    let x := capturedLong P k
    have hole : Y (.long x)=false :=
      (twist_capture_bit P pivot1 T h j hl k K lh false).trans A
    have par : x.val%2=w.val%2 :=
      (capturedLong_phase P odd q2 h k lh).trans (Q.trans W.symm)
    have F' : row Y w=row Y (turn w 2) := by
      dsimp only [Y]
      rw [twisted_short_eq,twisted_short_eq,
        same_row_change _ _ _ eD B _ (W.trans J.symm),
        same_row_change _ _ _ eD B _ ((same_step w eD).trans (W.trans J.symm)),h1]
      exact F
    exact ⟨Y,back,⟨rfl,rfl⟩,short_tie_at Y q2 x w par hole F',wp⟩
  · have no00 (x : S d) (J : Same x r) (A : row T x=false) : row T (turn x 2)=true :=
      Bool.eq_true_of_not_eq_false (fun B => Z ⟨x,J,A,B⟩)
    have R1 : row T r=true := Bool.eq_true_of_not_eq_false (fun A => Z ⟨r,rfl,A,tie.symm.trans A⟩)
    obtain ⟨j,J,A,B,w,W,F⟩ := splice_retains_eq D4 hg r (row T) (oppositeRow T) (tailBit T m0)
      no00 ⟨r,rfl,R1,tie.symm.trans R1⟩
    obtain ⟨k,K,lh,back,wp⟩ := prepare j J (A.trans B.symm)
    let Y := twistedInverse P T k h j false false
    let x := prevLong h
    have hole : Y (.long x)=false := twist_free_hole P T h j k K lh false
    have par : x.val%2=(turn w 1).val%2 :=
      prevLong_parity h w j eL eD (Q.trans J.symm) (W.trans J.symm)
    have F' : row Y (turn w 1)=row Y (turn (turn w 1) 2) := by
      dsimp only [Y]
      rw [twisted_short_eq,twisted_short_eq]
      exact splice_pair_actual T h j w eD m0 (W.trans J.symm) F
    exact ⟨Y,back,⟨rfl,rfl⟩,short_tie_at Y q2 x (turn w 1) par hole F',wp⟩


end ReversalFormal.GeneralGates
