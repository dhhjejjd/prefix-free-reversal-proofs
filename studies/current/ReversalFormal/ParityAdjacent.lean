import ReversalFormal.ParitySwap

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_zero turn_start)
open ReversalFormal.TopBand (bitCount)

private theorem pull_at_predecessor (P : Spec l d) (h : L l) (k : Nat)
    (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (z : L l) :
    longPullEquiv P k (prevLong (turn (P.perm.toFun z) k))=turn z k := by
  rw [longPull_apply,prevLong_step,pullLong,
    (turn_anchor h (Nat.dvd_lcm_left (l+1) (d+1)) K lh).1,P.perm.left_inv]

/-- The two holes have explicit positions after the inverse gate, irrespective
of the free short bit. -/
theorem twisted_adjacent_holes (P : Spec l d) (T : Mask (Pos l d m)) (h : L l)
    (j : S d) (k : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h)
    (holes : ∀ x : L l, T (.long x)=false ↔ x=h ∨ x=turn h 1)
    (b : Bool) (x : L l) :
    twistedInverse P T k h j false b (.long x)=false ↔
      x=prevLong h ∨ (row T j=false ∧
        x=prevLong (turn (P.perm.toFun (turn 0 1)) k)) := by
  have A := pull_at_predecessor P h k K lh 0
  rw [P.fixes_zero,lh] at A
  have B := pull_at_predecessor P h k K lh (turn 0 1)
  rw [turn_plus_comm,lh] at B
  have EQ (y z : L l) (E : longPullEquiv P k y=z) :
      longPullEquiv P k x=z ↔ x=y := by
    rw [←E]
    exact (longPullEquiv P k).injective.eq_iff
  rw [twisted_long_formula]
  by_cases U : longPullEquiv P k x=h
  · rw [if_pos U, (EQ _ _ A).1 U]
    simp
  by_cases V : longPullEquiv P k x=turn h 1
  · have nA : x≠prevLong h := fun E => U ((EQ _ _ A).2 E)
    rw [if_neg U,if_pos V]
    rw [or_iff_right nA, (EQ _ _ B).1 V]; simp
  · have nA : x≠prevLong h := fun E => U ((EQ _ _ A).2 E)
    have nB : x≠prevLong (turn (P.perm.toFun (turn 0 1)) k) := fun E => V ((EQ _ _ B).2 E)
    rw [if_neg U,if_neg V,holes (longPullEquiv P k x)]
    simp [U,V,nA,nB]


private theorem turn_eq_translate (z : L l) (h : L l) (k : Nat)
    (lh : turn 0 k=h) : turn z k=h ↔ z=0 := by
  rw [←lh]
  exact ⟨turn_inj k,fun E => congrArg (fun u => turn u k) E⟩

/-- If the image of the unit pivot is not the predecessor of zero, an
adjacent pair with a 00 tie admits a no-rise strict descent. -/
theorem parity_adjacent_zero_descent (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (nonexceptional : turn (P.perm.toFun (turn 0 1)) 1≠0)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d)
    (par : h.val%2=j.val%2)
    (holes : ∀ x : L l, T (.long x)=false ↔ x=h ∨ x=turn h 1)
    (zero : row T j=false) (zero2 : row T (turn j 2)=false) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  have h0 := (holes h).2 (Or.inl rfl)
  have h1 := (holes (turn h 1)).2 (Or.inr rfl)
  have pa : h.val≡j.val [MOD q l d] := by rw [q2]; exact par
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 pa
  have K' : k≤Nat.lcm (l+1) (d+1) := by omega
  let Y := twistedInverse P T k h j false false
  obtain ⟨A,E⟩ := twistedInverse_actual P pivot1 q2 hd T C h j k K' lh sj h0
    (zero.trans zero2.symm) false false
  simp [bitCount,h1] at E
  have YC : CoreOnly Y := ⟨rfl,rfl⟩
  let p := P.perm.toFun (turn 0 1)
  let z := prevLong (turn p k)
  have HY (x : L l) : Y (.long x)=false ↔ x=prevLong h ∨ x=z := by
    simpa only [zero,true_and] using twisted_adjacent_holes P T h j k K' lh holes false x
  have ev : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have PZ : z.val%2=j.val%2 := by
    have F : longPullEquiv P k z=turn h 1 := by
      dsimp only [z,p]
      rw [pull_at_predecessor P h k K' lh,turn_plus_comm,lh]
    have G := longPull_phase P pres q2 k K' z
    rw [F,mod_turn _ _ ev] at G
    omega
  have R : Y (.long (turn z 1))=true := by
    apply Bool.eq_true_of_not_eq_false
    intro F
    rcases (HY _).1 F with H|H
    · have Q := congrArg (fun x : L l => turn x 1) H
      change turn (turn (prevLong (turn p k)) 1) 1=turn (prevLong h) 1 at Q
      rw [prevLong_step,prevLong_step,turn_plus_comm] at Q
      exact nonexceptional ((turn_eq_translate _ h k lh).1 Q)
    · exact switch_step z ev (congrArg (fun x : L l => x.val%2) H)
  have J : row Y j=row Y (turn j 2) := keep_active_tie T h j h1 D4
  obtain ⟨X,B,XC,XL,W⟩ := parity_aligned_boundary_descent P pres pivot1 q2 D4 hd m0 Y YC
    ⟨z,j,PZ,(HY z).2 (Or.inr rfl),R,J⟩
  exact ⟨X,⟨BackStep.trans P A.1 B.1,fun cap H Q => A.2 cap H (B.2 cap (E ▸ H) Q)⟩,
    XC,XL,W.trans E.symm⟩

/-- A canonical adjacent-hole gate strictly descends in two steps if its
chain splice supplies a short tie in the other phase. Both colors work. -/
theorem parity_adjacent_splice_descent (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j w : S d)
    (par : h.val%2=j.val%2)
    (holes : ∀ x : L l, T (.long x)=false ↔ x=h ∨ x=turn h 1)
    (tie : row T j=row T (turn j 2)) (phase : Same w j)
    (opp : put (oppositeRow T) j (tailBit T m0) w=
      put (oppositeRow T) j (tailBit T m0) (turn w 2)) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  have h0 := (holes h).2 (Or.inl rfl)
  have h1 := (holes (turn h 1)).2 (Or.inr rfl)
  have pa : h.val≡j.val [MOD q l d] := by rw [q2]; exact par
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 pa
  have K' : k≤Nat.lcm (l+1) (d+1) := by omega
  let Y := twistedInverse P T k h j false false
  obtain ⟨A,E⟩ := twistedInverse_actual P pivot1 q2 hd T C h j k K' lh sj h0 tie false false
  simp [bitCount,h1] at E
  have YC : CoreOnly Y := ⟨rfl,rfl⟩
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right _ _
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have tie' : row Y (turn w 1)=row Y (turn (turn w 1) 2) :=
    splice_pair_actual T h j w evD m0 phase opp
  have J : row Y j=row Y (turn j 2) := keep_active_tie T h j h1 D4
  have H : AlignedLongBoundary Y := by
    by_cases J0 : row T j=false
    · have nonempty : ∃ x : L l, Y (.long x)=true := by
        have avoid : ∃ u : L l, u≠h ∧ u≠turn h 1 := by
          refine ⟨turn h 2,?_,?_⟩
          · have diff : (turn (0:L l) 2).val=2 := by
              change (0+2)%(l+1)=2
              simpa only [Nat.zero_add] using Nat.mod_eq_of_lt (show 2<l+1 by omega)
            intro F
            have eq : turn (turn (0:L l) 2) h.val=turn 0 h.val := by
              rw [turn_plus_comm,turn_start]; exact F
            have eq' := congrArg Fin.val (turn_inj _ eq)
            simp only [diff,Fin.val_zero] at eq'
            omega
          · intro F
            rw [show (2 : Nat)=1+1 by rfl,←turn_add] at F
            exact boundary_points_ne (by omega) h (turn_inj 1 F)
        obtain ⟨u,uh,us⟩ := avoid
        refine ⟨(longPullEquiv P k).symm u,?_⟩
        change twistedInverse P T k h j false false (.long ((longPullEquiv P k).symm u))=true
        rw [twisted_long_formula,Equiv.apply_symm_apply,if_neg uh,if_neg us]
        exact Bool.eq_true_of_not_eq_false (fun F => (holes u).1 F |>.elim uh us)
      exact both_ties_make_boundary Y evD j w phase J tie'
        ⟨prevLong h,(twisted_adjacent_holes P T h j k K' lh holes false _).2 (Or.inl rfl)⟩ nonempty
    · have HY (x : L l) : Y (.long x)=false ↔ x=prevLong h := by
        simpa [J0] using twisted_adjacent_holes P T h j k K' lh holes false x
      have h' : Y (.long h)=true := by
        apply Bool.eq_true_of_not_eq_false
        intro F
        have Q := congrArg (fun x : L l => turn x 1) ((HY h).1 F)
        rw [prevLong_step] at Q
        exact boundary_points_ne (by omega) h Q
      exact ⟨prevLong h,turn w 1,prevLong_parity h w j evL evD par phase,(HY _).2 rfl,
        by rwa [prevLong_step],tie'⟩
  obtain ⟨X,B,XC,XL,W⟩ := parity_aligned_boundary_descent P pres pivot1 q2 D4 hd m0 Y YC H
  exact ⟨X,⟨BackStep.trans P A.1 B.1,fun cap U Q => A.2 cap U (B.2 cap (E ▸ U) Q)⟩,
    XC,XL,W.trans E.symm⟩

/-- Strict capped descent for the entire nonempty-long branch when the
permutation does not send the unit pivot to the predecessor of zero. -/
theorem parity_nonexceptional_nonempty_long_descent (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1) (nonexceptional : turn (P.perm.toFun (turn 0 1)) 1≠0)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (loc : HasLocalPhase T)
    (nonempty : ∃ x : L l, T (.long x)=true) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  by_cases H : AlignedLongBoundary T
  · exact parity_aligned_boundary_descent P pres pivot1 q2 D4 hd m0 T C H
  by_cases G : 2≤(longHoles T 0).card ∨ 2≤(longHoles T 1).card
  · exact parity_nonempty_long_many_holes_descent P pres pivot1 q2 D4 hd m0 T C loc nonempty G
  push Not at G
  obtain ⟨h,r,p,E,holes⟩ := residual_long_boundary_is_adjacent_pair q2 T loc H (by omega) (by omega)
  by_cases Z : ∃ j, Same j r ∧ row T j=false ∧ row T (turn j 2)=false
  · obtain ⟨j,J,J0,J2⟩ := Z
    exact parity_adjacent_zero_descent P pres pivot1 q2 D4 hd m0 nonexceptional T C h j
      (p.trans J.symm) holes J0 J2
  · have no (x : S d) (A : Same x r) (U : row T x=false) : row T (turn x 2)=true :=
      Bool.eq_true_of_not_eq_false (fun F => Z ⟨x,A,U,F⟩)
    have r1 : row T r=true := Bool.eq_true_of_not_eq_false (fun U => Z ⟨r,rfl,U,E.symm.trans U⟩)
    obtain ⟨j,J,J0,J2,w,W,F⟩ := splice_retains_eq D4 (by omega) r (row T)
      (oppositeRow T) (tailBit T m0) no ⟨r,rfl,r1,E.symm.trans r1⟩
    exact parity_adjacent_splice_descent P pres pivot1 q2 D4 hd m0 LL T C h j w
      (p.trans J.symm) holes (J0.trans J2.symm) (W.trans J.symm) F

private theorem exceptional_shift (P : Spec l d) (k : Nat) (h : L l) (lh : turn 0 k=h)
    (ex : turn (P.perm.toFun (turn 0 1)) 1=0) :
    turn (P.perm.toFun (turn 0 1)) k=prevLong h := by
  apply turn_inj 1
  rw [prevLong_step,turn_plus_comm,ex,lh]

private theorem short_offset_ne (x : S d) {a b : Nat} (A : a<d+1) (B : b<d+1)
    (ne : a≠b) : turn x a≠turn x b := by
  intro H
  have E : turn (turn (0:S d) a) x.val=turn (turn (0:S d) b) x.val := by
    rw [turn_plus_comm,turn_plus_comm (a:=b),turn_start]
    exact H
  have V := congrArg Fin.val (turn_inj _ E)
  change (0+a)%(d+1)=(0+b)%(d+1) at V
  exact ne (by simpa [Nat.mod_eq_of_lt A,Nat.mod_eq_of_lt B] using V)

/-- In the exceptional permutation, a single exposed hole with a tie in its
phase admits a two-unit descent when the opposite phase has a tie avoiding
the next splice. -/
theorem parity_exceptional_single_hole_double_descent (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1) (ex : turn (P.perm.toFun (turn 0 1)) 1=0)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d)
    (par : h.val%2=(turn j 3).val%2)
    (holes : ∀ x : L l, T (.long x)=false ↔ x=h)
    (pairA : row T j=row T (turn j 2))
    (pairB : row T (turn j 3)=row T (turn j 5)) :
    ∃ Y X, CappedBackStep P T Y ∧ CappedBackStep P Y X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential Y+1=canonicalPotential T ∧ canonicalPotential X+1=canonicalPotential Y := by
  let u := turn j 3
  have h0 := (holes h).2 rfl
  have h1 : T (.long (turn h 1))=true :=
    Bool.eq_true_of_not_eq_false (fun E => boundary_points_ne (by omega) h ((holes _).1 E))
  have pa : h.val≡u.val [MOD q l d] := by rw [q2]; exact par
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h u).1 pa
  have K' : k≤Nat.lcm (l+1) (d+1) := by omega
  have t : turn u 2=turn j 5 := turn_add j 3 2
  let Y := twistedInverse P T k h u false false
  obtain ⟨B,E⟩ := twistedInverse_actual P pivot1 q2 hd T C h u k K' lh sj h0
    (pairB.trans (congrArg (row T) t.symm)) false false
  simp [bitCount,h1] at E
  have A := pull_at_predecessor P h k K' lh 0
  rw [P.fixes_zero,lh] at A
  have HA : Y (.long (prevLong h))=false := by
    dsimp only [Y]
    rw [twisted_long_formula,A,if_pos rfl]
  have HH : Y (.long h)=true := by
    dsimp only [Y]
    rw [twisted_long_formula]
    have n : longPullEquiv P k h≠h := by
      intro F
      have Q := (longPullEquiv P k).injective (F.trans A.symm)
      have W := congrArg (fun x : L l => turn x 1) Q
      rw [prevLong_step] at W
      exact boundary_points_ne (by omega) h W
    have n' : longPullEquiv P k h≠turn h 1 := by
      have p := pull_at_predecessor P h k K' lh (turn 0 1)
      rw [exceptional_shift P k h lh ex,turn_plus_comm,lh] at p
      intro F
      have Q := (longPullEquiv P k).injective (p.trans F.symm)
      have W := congrArg (fun x : L l => turn (turn x 1) 1) Q
      rw [prevLong_step,prevLong_step,turn_add] at W
      have W' : turn (0:L l) 2=0 := by
        apply turn_inj k
        rw [turn_plus_comm,lh]
        exact W.symm
      have V := congrArg Fin.val W'
      change (0+2)%(l+1)=0 at V
      rw [Nat.zero_add,Nat.mod_eq_of_lt (by omega)] at V
      omega
    rw [if_neg n,if_neg n']
    exact Bool.eq_true_of_not_eq_false (fun F => n ((holes _).1 F))
  have parity : (prevLong h).val%2=j.val%2 := by
    have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
    have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right _ _
    have F := mod_turn (prevLong h) 1 evL
    rw [prevLong_step,par,mod_turn j 3 evD] at F
    omega
  have J : row Y j=row Y (turn j 2) := by
    have sj1 : turn u 1=turn j 4 := turn_add j 3 1
    have big : 5<d+1 := by omega
    have keep (a : Nat) (A : a≤2) : row Y (turn j a)=row T (turn j a) := by
      have n₁ : turn j a≠u := short_offset_ne j (by omega) (by omega) (by omega)
      have n₂ : turn j a≠turn u 2 := by rw [t]; exact short_offset_ne j (by omega) big (by omega)
      have n₃ : turn j a≠turn u 1 := by rw [sj1]; exact short_offset_ne j (by omega) (by omega) (by omega)
      rw [show row Y (turn j a)=row (swapInverse T h u false false) (turn j a) from rfl]
      simp [row,swapInverse,n₁,n₂,n₃]
    rw [←turn_zero j,keep 0 (by omega),turn_zero,keep 2 (by omega)]
    exact pairA
  obtain ⟨X,F,XC,XL,R⟩ := parity_aligned_boundary_descent P pres pivot1 q2 D4 hd m0 Y
    ⟨rfl,rfl⟩ ⟨prevLong h,j,parity,HA,by rwa [prevLong_step],J⟩
  exact ⟨Y,X,B,F,XC,XL,E.symm,R⟩

/-- The frozen adjacent pair can borrow one free short bit and repay it.
The four inverse endpoints have relative potentials +1, +1, 0, -1. -/
theorem parity_exceptional_borrow_descent (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1) (ex : turn (P.perm.toFun (turn 0 1)) 1=0)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d) (e : Bool)
    (par : h.val%2=j.val%2)
    (holes : ∀ x : L l, T (.long x)=false ↔ x=h ∨ x=turn h 1)
    (j0 : row T j=false) (j2 : row T (turn j 2)=false) (j4 : row T (turn j 4)=true)
    (j1 : row T (turn j 1)=e) (j5 : row T (turn j 5)=e)
    (chain : ∀ x : Fin m, T (.chain x)=e) :
    ∃ X, BackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T ∧
      ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  let u := turn j 2
  let H := prevLong (prevLong h)
  have h0 := (holes h).2 (Or.inl rfl)
  have h1 := (holes (turn h 1)).2 (Or.inr rfl)
  have pa : h.val≡j.val [MOD q l d] := by rw [q2]; exact par
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 pa
  have K' : k≤Nat.lcm (l+1) (d+1) := by omega
  let Y := twistedInverse P T k h j false true
  obtain ⟨A,E⟩ := twistedInverse_actual P pivot1 q2 hd T C h j k K' lh sj h0
    (j0.trans j2.symm) false true
  have EY : canonicalPotential Y=canonicalPotential T+1 := by
    simpa [bitCount,h1] using E.symm
  have HY (x : L l) : Y (.long x)=false ↔ x=H ∨ x=turn H 1 := by
    have R := twisted_adjacent_holes P T h j k K' lh holes true x
    rw [exceptional_shift P k h lh ex,j0] at R
    simpa only [H,prevLong_step,true_and,or_comm] using R
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right _ _
  have P2 : H.val%2=u.val%2 := by
    have E₁ := mod_turn H 1 evL
    have E₂ := mod_turn (prevLong h) 1 evL
    change (turn (prevLong (prevLong h)) 1).val%2=_ at E₁
    rw [prevLong_step] at E₁ E₂
    change H.val%2=(turn j 2).val%2
    rw [mod_turn _ _ evD]
    omega
  have B (a b : Nat) (A : a≤5) (B : b≤5) (D : a≠b) : turn j a≠turn j b :=
    short_offset_ne j (by omega) (by omega) D
  have n₂ : u≠j := by simpa using B 2 0 (by omega) (by omega) (by omega)
  have n₄ : turn u 2≠j := by
    rw [show turn u 2=turn j 4 from turn_add j 2 2]
    simpa using B 4 0 (by omega) (by omega) (by omega)
  have Y0 : row Y j=false := by
    change (swapInverse T h j false true) (.short j)=false
    simp [swapInverse,h1]
  have Y2 : row Y u=true := by
    change (swapInverse T h j false true) (.short u)=true
    simp [swapInverse,n₂,u]
  have Y4 : row Y (turn u 2)=true := by
    rw [show turn u 2=turn j 4 from turn_add j 2 2]
    change (swapInverse T h j false true) (.short (turn j 4))=true
    have n : turn j 4≠j := by simpa using B 4 0 (by omega) (by omega) (by omega)
    simp [swapInverse,n,B 4 2 (by omega) (by omega) (by omega),B 4 1 (by omega) (by omega) (by omega)]; exact j4
  have Y5 : row Y (turn j 5)=e := by
    change (swapInverse T h j false true) (.short (turn j 5))=e
    have n : turn j 5≠j := by simpa using B 5 0 (by omega) (by omega) (by omega)
    simp [swapInverse,n,B 5 2 (by omega) (by omega) (by omega),B 5 1 (by omega) (by omega) (by omega)]; exact j5
  have YC (x : Fin m) : Y (.chain x)=e := by
    change (swapInverse T h j false true) (.chain x)=e
    change (if G : x.val=0 then T (.short (turn j 1)) else T (.chain ⟨x.val-1,by have := x.isLt; omega⟩))=e
    split
    · exact j1
    · exact chain _
  have pa2 : H.val≡u.val [MOD q l d] := by rw [q2]; exact P2
  obtain ⟨b,G,lh2,sj2⟩ := (phase_iff H u).1 pa2
  have G' : b≤Nat.lcm (l+1) (d+1) := by omega
  have H0 := (HY H).2 (Or.inl rfl)
  have H1 := (HY (turn H 1)).2 (Or.inr rfl)
  let Z := twistedInverse P Y b H u false false
  obtain ⟨A₂,E₂⟩ := twistedInverse_actual P pivot1 q2 hd Y ⟨rfl,rfl⟩ H u b G' lh2 sj2 H0
    (Y2.trans Y4.symm) false false
  have EZ : canonicalPotential Z=canonicalPotential Y := by
    simpa [bitCount,H1] using E₂.symm
  have HZ (x : L l) : Z (.long x)=false ↔ x=prevLong H := by
    simpa [Y2] using twisted_adjacent_holes P Y H u b G' lh2 HY false x
  have KZ : (prevLong H).val%2=(turn j 3).val%2 := by
    have F := mod_turn (prevLong H) 1 evL
    rw [prevLong_step,P2,mod_turn _ _ evD] at F
    rw [mod_turn _ _ evD]
    omega
  have Z0 : row Z j=false := by
    change (swapInverse Y H u false false) (.short j)=false
    have J : turn u 1≠j := by
      rw [show turn u 1=turn j 3 from turn_add j 2 1]
      simpa using B 3 0 (by omega) (by omega) (by omega)
    simp [swapInverse,n₂.symm,n₄.symm,J.symm]; exact Y0
  have Z2 : row Z (turn j 2)=false := by
    change (swapInverse Y H u false false) (.short u)=false
    simp [swapInverse,H1]
  have Z3 : row Z (turn j 3)=e := by
    rw [←show turn u 1=turn j 3 from turn_add j 2 1]
    change (swapInverse Y H u false false) (.short (turn u 1))=e
    have nu : turn u 1≠u := by
      simpa using short_offset_ne u (show 1<d+1 by omega) (show 0<d+1 by omega) (by decide : 1≠0)
    have nu' : turn u 1≠turn u 2 := short_offset_ne u (by omega) (by omega) (by decide : 1≠2)
    simp [swapInverse,nu,nu',m0,YC]
  have Z5 : row Z (turn j 5)=e := by
    change (swapInverse Y H u false false) (.short (turn j 5))=e
    have n₃ : turn u 1=turn j 3 := turn_add j 2 1
    have n₄' : turn u 2=turn j 4 := turn_add j 2 2
    simp [swapInverse,u,n₃,n₄',B 5 2 (by omega) (by omega) (by omega),
      B 5 3 (by omega) (by omega) (by omega),B 5 4 (by omega) (by omega) (by omega)]; exact Y5
  obtain ⟨W,X,B₁,B₂,XC,XL,EW,EX⟩ :=
    parity_exceptional_single_hole_double_descent P pres pivot1 q2 D4 hd m0 LL ex Z
    ⟨rfl,rfl⟩ (prevLong H) j KZ HZ (Z0.trans Z2.symm) (Z3.trans Z5.symm)
  exact ⟨X,BackStep.trans P A.1 (BackStep.trans P A₂.1 (BackStep.trans P B₁.1 B₂.1)),
    XC,XL,by omega,fun cap U R => A.2 cap (by omega)
      (A₂.2 cap (by omega) (B₁.2 cap (by omega) (B₂.2 cap (by omega) R)))⟩

private theorem exceptional_zero_chain_shuttle (P : Spec l d)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (ex : turn (P.perm.toFun (turn 0 1)) 1=0)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d)
    (par : h.val%2=j.val%2)
    (holes : ∀ x : L l, T (.long x)=false ↔ x=h ∨ x=turn h 1)
    (j0 : row T j=false) (j2 : row T (turn j 2)=false) (i : Fin m) :
    ∃ (Y : Mask (Pos l d m)) (g : L l), CappedBackStep P T Y ∧ CoreOnly Y ∧ g.val%2=j.val%2 ∧
      (∀ x : L l, Y (.long x)=false ↔ x=g ∨ x=turn g 1) ∧
      canonicalPotential Y=canonicalPotential T ∧
      row Y (turn j 1)=T (.chain i) ∧
      (∀ x : S d, x≠turn j 1 → row Y x=row T x) := by
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right _ _
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have non0 : turn j 1≠j := fun E => switch_step j evD (by rw [E])
  have non2 : turn j 1≠turn j 2 := fun E => switch_step j evD
    (by rw [E]; exact same_step j evD)
  have walk (n : Nat) : ∀ (U : Mask (Pos l d m)) (Uc : CoreOnly U) (a : L l)
      (p : a.val%2=j.val%2)
      (hu : ∀ x : L l, U (.long x)=false ↔ x=a ∨ x=turn a 1)
      (u0 : row U j=false) (u2 : row U (turn j 2)=false)
      (ix : Fin m), m-ix.val=n →
      ∃ (Y : Mask (Pos l d m)) (g : L l), CappedBackStep P U Y ∧ CoreOnly Y ∧ g.val%2=j.val%2 ∧
        (∀ x : L l, Y (.long x)=false ↔ x=g ∨ x=turn g 1) ∧
        canonicalPotential Y=canonicalPotential U ∧
        row Y (turn j 1)=U (.chain ix) ∧
        (∀ x : S d, x≠turn j 1 → row Y x=row U x) := by
    induction n with
    | zero =>
      intro U Uc a p hu u0 u2 ix H
      have Z := ix.isLt
      omega
    | succ n ih =>
      intro U Uc a p hu u0 u2 ix H
      have a0 := (hu a).2 (Or.inl rfl)
      have a1 := (hu (turn a 1)).2 (Or.inr rfl)
      have pp : a.val≡j.val [MOD q l d] := by rw [q2]; exact p
      obtain ⟨k,K,lh,sj⟩ := (phase_iff a j).1 pp
      have K' : k≤Nat.lcm (l+1) (d+1) := by omega
      let V := twistedInverse P U k a j false false
      let g := prevLong (prevLong a)
      have gp : g.val%2=j.val%2 := by
        have A := mod_turn g 1 evL
        have B := mod_turn (prevLong a) 1 evL
        change (turn (prevLong (prevLong a)) 1).val%2=_ at A
        rw [prevLong_step] at A B
        omega
      have gv (x : L l) : V (.long x)=false ↔ x=g ∨ x=turn g 1 := by
        have R := twisted_adjacent_holes P U a j k K' lh hu false x
        rw [exceptional_shift P k a lh ex,u0] at R
        simpa only [g,prevLong_step,true_and,or_comm] using R
      obtain ⟨B,F⟩ := twistedInverse_actual P pivot1 q2 hd U Uc a j k K' lh sj a0
        (u0.trans u2.symm) false false
      have rank : canonicalPotential V=canonicalPotential U := by simpa [bitCount,a1] using F.symm
      have Vc : CoreOnly V := ⟨rfl,rfl⟩
      have tail : row V (turn j 1)=U (.chain ⟨m-1,by omega⟩) := by
        change (swapInverse U a j false false) (.short (turn j 1))=_
        simp [swapInverse,non0,non2,m0]
      have rest (x : S d) (X : x≠turn j 1) : row V x=row U x := by
        change (swapInverse U a j false false) (.short x)=U (.short x)
        by_cases J : x=j
        · subst x
          simpa [swapInverse,a1,row] using u0.symm
        by_cases J2 : x=turn j 2
        · rw [swapInverse,if_neg J,if_pos J2,J2]
          exact u2.symm
        · rw [swapInverse,if_neg J,if_neg J2,if_neg X]
      have V0 : row V j=false := (rest j non0.symm).trans u0
      have V2 : row V (turn j 2)=false := (rest _ non2.symm).trans u2
      by_cases E : ix.val+1=m
      · have J : (⟨m-1,by omega⟩ : Fin m)=ix := by apply Fin.ext; simp; omega
        exact ⟨V,g,B,Vc,gp,gv,rank,J ▸ tail,rest⟩
      · have Hx : ix.val+1<m := by have := ix.isLt; omega
        let ix' : Fin m := ⟨ix.val+1,Hx⟩
        have NN : m-ix'.val=n := by dsimp [ix']; omega
        have M : V (.chain ix')=U (.chain ix) := by
          change (swapInverse U a j false false) (.chain ix')=U (.chain ix)
          simp [swapInverse,ix']
        obtain ⟨Y,b,A,Yc,bp,byy,wy,ty,ry⟩ := ih V Vc g gp gv V0 V2 ix' NN
        exact ⟨Y,b,⟨BackStep.trans P B.1 A.1,
          fun cap G Z => B.2 cap G (A.2 cap (rank.symm ▸ G) Z)⟩,
          Yc,bp,byy,wy.trans rank,ty.trans M,fun x N => (ry x N).trans (rest x N)⟩
  exact walk (m-i.val) T C h par holes j0 j2 i rfl

theorem occur001 (ev : 2∣d+1) (A : S d→Bool) (r : S d)
    (r0 : A r=false) (r2 : A (turn r 2)=false) (w : S d) (W : Same w r) (w1 : A w=true) :
    ∃ j, Same j r ∧ A j=false ∧ A (turn j 2)=false ∧ A (turn j 4)=true := by
  by_contra! none
  obtain ⟨k,K⟩ := shift_to r w
  have G := mod_turn r k ev
  rw [K] at G
  unfold Same at W
  have e : k=2*(k/2) := by omega
  have recur (n : Nat) : A (turn r (2*n))=false ∧ A (turn (turn r (2*n)) 2)=false := by
    induction n with
    | zero => simpa using And.intro r0 r2
    | succ n ih =>
      let z := turn r (2*n)
      have p : Same z r := by
        change (turn r (2*n)).val%2=r.val%2
        rw [mod_turn _ _ ev]
        omega
      rw [Nat.mul_succ,←turn_add]
      refine ⟨ih.2,?_⟩
      rw [turn_add]
      have H : A (turn z 4)=false := Bool.eq_false_iff.2 (none _ p ih.1 ih.2)
      exact H
  have H := (recur (k/2)).1
  rw [←e,K,w1] at H
  contradiction

private def UnitRiseDescent (P : Spec l d) (T : Mask (Pos l d m)) : Prop :=
  ∃ X, BackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
    canonicalPotential X+1=canonicalPotential T ∧
    ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T

private theorem lift_capped_descent (P : Spec l d) {T : Mask (Pos l d m)}
    (w : ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T) : UnitRiseDescent P T := by
  obtain ⟨X,B,C,L,E⟩ := w
  exact ⟨X,B.1,C,L,E,fun cap Z S => B.2 cap (by omega) S⟩

/-- Closure of the exceptional adjacent-pair branch, including nonuniform
chains and the uniform-chain case where every canonical splice is frozen. -/
private theorem parity_exceptional_adjacent_descent (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1) (ex : turn (P.perm.toFun (turn 0 1)) 1=0)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (r : S d)
    (par : h.val%2=r.val%2)
    (holes : ∀ x : L l, T (.long x)=false ↔ x=h ∨ x=turn h 1)
    (tie : row T r=row T (turn r 2)) : UnitRiseDescent P T := by
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right _ _
  by_cases alt : TiedAt r (oppositeRow T)
  · obtain ⟨w,W,F⟩ := alt
    have b : AlignedLongBoundary T := by
      refine ⟨turn h 1,turn w 1,?_,(holes _).2 (Or.inr rfl),?_,?_⟩
      · rw [mod_turn _ _ evL,mod_turn _ _ evD]
        unfold Same at W
        omega
      · apply Bool.eq_true_of_not_eq_false
        intro H
        rcases (holes _).1 H with H|H
        · rw [turn_add] at H
          exact (short_offset_ne h (a:=2) (b:=0) (by omega) (by omega) (by decide)) (by simpa)
        · exact boundary_points_ne (by omega) (turn h 1) H
      · rw [turn_plus_comm w 1 2]
        exact F
    exact lift_capped_descent P (parity_aligned_boundary_descent P pres pivot1 q2 D4 hd m0 T C b)
  let A := row T
  let B := oppositeRow T
  let e := tailBit T m0
  have finish (j : S d) (J : Same j r) (U : A j=A (turn j 2)) (W : TiedAt r (put B j e)) :
      UnitRiseDescent P T := by
    obtain ⟨w,W,F⟩ := W
    exact lift_capped_descent P
      (parity_adjacent_splice_descent P pres pivot1 q2 D4 hd m0 LL T C h j w
        (par.trans J.symm) holes U (W.trans J.symm) F)
  have different (j : S d) (J : Same j r) (D : B j≠e) : TiedAt r (put B j e) := by
    have E : B j≠B (turn j 2) := fun U => alt ⟨j,J,U⟩
    have V : B (turn j 2)=e := by
      cases p : B j <;> cases q : B (turn j 2) <;> cases u : e <;> simp_all
    have n : turn j 2≠j := by
      simpa using short_offset_ne j (show 2<d+1 by omega) (show 0<d+1 by omega) (by decide : 2≠0)
    exact ⟨j,J,by simp [put,V,n]⟩
  by_cases zero : ∃ j, Same j r ∧ A j=false ∧ A (turn j 2)=false
  · by_cases one : ∃ j, Same j r ∧ A j=true ∧ A (turn j 2)=true
    · by_cases splice : ∃ j, Same j r ∧ A j=A (turn j 2) ∧ B j≠e
      · obtain ⟨j,J,U,D⟩ := splice
        exact finish j J U (different j J D)
      · have frozen (j : S d) (J : Same j r) (U : A j=A (turn j 2)) : B j=e := by
          by_contra F
          exact splice ⟨j,J,U,F⟩
        obtain ⟨j,J,j0,j2⟩ := zero
        by_cases chain : ∀ ix : Fin m, T (.chain ix)=e
        · obtain ⟨w,W,w1,_⟩ := one
          obtain ⟨z,Z,z0,z2,z4⟩ := occur001 evD A j j0 j2 w (W.trans J.symm) w1
          have Z' : Same z r := Z.trans J
          have z1 : row T (turn z 1)=e := frozen z Z' (z0.trans z2.symm)
          have z5 : row T (turn z 5)=e := by
            have F₁ : B z≠B (turn z 2) := fun E => alt ⟨z,Z',E⟩
            have F₂ : B (turn z 2)≠B (turn (turn z 2) 2) :=
              fun E => alt ⟨_,(same_step z evD).trans Z',E⟩
            have Q : B (turn (turn z 2) 2)=B z := by
              cases u : B z <;> cases v : B (turn z 2) <;> cases w : B (turn (turn z 2) 2) <;> simp_all
            change row T (turn (turn (turn z 2) 2) 1)=row T (turn z 1) at Q
            rw [turn_add,turn_add] at Q
            exact Q.trans z1
          exact parity_exceptional_borrow_descent P pres pivot1 q2 D4 hd m0 LL ex T C h z e
            (par.trans Z'.symm) holes z0 z2 z4 z1 z5 chain
        · push Not at chain
          obtain ⟨i,I⟩ := chain
          obtain ⟨Y,g,M,YC,gp,gy,W,tail,rest⟩ :=
            exceptional_zero_chain_shuttle P pivot1 q2 hd m0 ex T C h j (par.trans J.symm) holes j0 j2 i
          have E : row T (turn (turn j 1) 2)≠e := by
            intro Q
            exact alt ⟨j,J,(frozen j J (j0.trans j2.symm)).trans (by
              change e=row T (turn (turn j 2) 1)
              rw [turn_plus_comm j 2 1]
              exact Q.symm)⟩
          have N : turn (turn j 1) 2≠turn j 1 := by
            have F := short_offset_ne (turn j 1) (show 2<d+1 by omega) (show 0<d+1 by omega) (by decide : 2≠0)
            simpa using F
          have eq : row Y (turn j 1)=row Y (turn (turn j 1) 2) := by
            rw [tail,rest _ N]
            cases v : e <;> cases w : T (.chain i) <;> cases z : row T (turn (turn j 1) 2) <;> simp_all
          have al : AlignedLongBoundary Y := by
            refine ⟨turn g 1,turn j 1,?_,(gy _).2 (Or.inr rfl),?_,eq⟩
            · rw [mod_turn _ _ evL,mod_turn _ _ evD]; omega
            · apply Bool.eq_true_of_not_eq_false
              intro F
              rcases (gy _).1 F with F|F
              · rw [turn_add] at F
                have N := short_offset_ne g (show 2<l+1 by omega) (show 0<l+1 by omega) (by decide : 2≠0)
                exact N (by simpa using F)
              · exact boundary_points_ne (by omega) (turn g 1) F
          obtain ⟨X,N,XC,XL,F⟩ := parity_aligned_boundary_descent P pres pivot1 q2 D4 hd m0 Y YC al
          exact ⟨X,BackStep.trans P M.1 N.1,XC,XL,F.trans W,fun cap G Z =>
            M.2 cap (by omega) (N.2 cap (by omega) Z)⟩
    · have no (x : S d) (p : Same x r) (u : (!A x)=false) : (!A (turn x 2))=true := by
        apply Bool.eq_true_of_not_eq_false
        intro v
        have P : A x=true := by cases w : A x <;> simp_all
        have Q : A (turn x 2)=true := by cases w : A (turn x 2) <;> simp_all
        exact one ⟨x,p,P,Q⟩
      obtain ⟨j,J,j0,j2⟩ := zero
      obtain ⟨z,Z,z0,z2,W⟩ := splice_retains_eq D4 (by omega) r (fun x => !A x) B e no
        ⟨j,J,by simp [j0],by simp [j2]⟩
      have U : A z=A (turn z 2) := by
        cases a : A z <;> cases b : A (turn z 2) <;> simp_all
      exact finish z Z U W
  · have no (x : S d) (p : Same x r) (u : A x=false) : A (turn x 2)=true :=
      Bool.eq_true_of_not_eq_false (fun v => zero ⟨x,p,u,v⟩)
    have R : A r=true := Bool.eq_true_of_not_eq_false (fun u => zero ⟨r,rfl,u,tie.symm.trans u⟩)
    obtain ⟨j,J,j0,j2,W⟩ := splice_retains_eq D4 (by omega) r A B e no ⟨r,rfl,R,tie.symm.trans R⟩
    exact finish j J (j0.trans j2.symm) W

/-- Every locally admissible nonempty-long core mask admits an actual
strict descent with at most a one-unit temporary potential rise. -/
theorem parity_nonempty_long_unit_rise_descent (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (loc : HasLocalPhase T)
    (nonempty : ∃ x : L l, T (.long x)=true) :
    ∃ X, BackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T ∧
      ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  by_cases e : turn (P.perm.toFun (turn 0 1)) 1=0
  · by_cases H : AlignedLongBoundary T
    · exact lift_capped_descent P (parity_aligned_boundary_descent P pres pivot1 q2 D4 hd m0 T C H)
    by_cases G : 2≤(longHoles T 0).card ∨ 2≤(longHoles T 1).card
    · exact lift_capped_descent P
        (parity_nonempty_long_many_holes_descent P pres pivot1 q2 D4 hd m0 T C loc nonempty G)
    push Not at G
    obtain ⟨h,r,p,tie,holes⟩ := residual_long_boundary_is_adjacent_pair q2 T loc H (by omega) (by omega)
    exact parity_exceptional_adjacent_descent P pres pivot1 q2 D4 hd m0 LL e T C h r p holes tie
  · exact lift_capped_descent P
      (parity_nonexceptional_nonempty_long_descent P pres pivot1 q2 D4 hd m0 LL e T C loc nonempty)

/-- The sole remaining proof obligation for global parity-preserving
reachability: a locally admissible empty-long mask either has a bounded
base program or reduces by exactly one with a one-unit buffer. -/
def EmptyLongParitySolver (P : Spec l d) (m : Nat) : Prop :=
  ∀ T : Mask (Pos l d m), CoreOnly T → HasLocalPhase T →
    (∀ x : L l, T (.long x)=false) →
    CappedCoreRun P m (canonicalPotential T+1) T ∨
      (∃ X, BackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
        canonicalPotential X+1=canonicalPotential T ∧
        ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T)

theorem parity_local_capped_using_empty (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1) (solve : EmptyLongParitySolver P m)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (loc : HasLocalPhase T) :
    CappedCoreRun P m (canonicalPotential T+1) T := by
  have induction' (n : Nat) : ∀ U : Mask (Pos l d m), CoreOnly U → HasLocalPhase U →
      canonicalPotential U=n → CappedCoreRun P m (canonicalPotential U+1) U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U UC UL eq
      have B : CappedCoreRun P m (canonicalPotential U+1) U ∨ UnitRiseDescent P U := by
        by_cases F : ∃ x : L l, U (.long x)=true
        · exact Or.inr (parity_nonempty_long_unit_rise_descent P pres pivot1 q2 D4 hd m0 LL U UC UL F)
        · exact solve U UC UL (fun x => Bool.eq_false_iff.2 (fun E => F ⟨x,E⟩))
      rcases B with R|⟨X,_,XC,XL,rank,lift⟩
      · exact R
      · exact lift _ (Nat.le_refl _) ((ih _ (by omega) X XC XL rfl).weaken (by omega))
  exact induction' _ T C loc rfl

theorem parity_reachable_iff_local_using_empty (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (solve : EmptyLongParitySolver P m) (T : Mask (Pos l d m)) (C : CoreOnly T) :
    Hit P m T ↔ HasLocalPhase T := by
  constructor
  · rintro ⟨w,W⟩
    have wn : w≠[] := by
      rintro rfl
      have H := congrFun W (.finish : Pos l d m)
      change true=T .finish at H
      rw [C.1] at H
      contradiction
    exact W ▸ reachable_has_local_phase (by omega) P w wn
  · intro L
    exact (parity_local_capped_using_empty P pres pivot1 q2 D4 hd m0 L4 solve T C L).hit



/-- The reversed residuals consist of the unique initial mask and the
locally admissible core masks; equality and distinguishability are exact. -/
noncomputable def parity_residual_equiv_using_empty (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (solve : EmptyLongParitySolver P m) :
    Unit ⊕ LocalCore l d m ≃ Residuals (reverseLang (accepts (machine P m))) := by
  classical
  let R (u : Unit ⊕ LocalCore l d m) : Reached (machine P m) :=
    match u with
    | .inl _ => ⟨(machine P m).final,⟨[],rfl⟩⟩
    | .inr T => ⟨T.val,(parity_reachable_iff_local_using_empty P pres pivot1 q2 D4 hd L4 m0 solve T.val T.prop.1).2 T.prop.2⟩
  have I : Function.Injective R := by
    intro u v E
    have H := congrArg Subtype.val E
    cases u with
    | inl u =>
      cases v with
      | inl v => cases u; cases v; rfl
      | inr v =>
        have K := congrFun H (.finish : Pos l d m)
        change true=v.val .finish at K
        rw [v.prop.1.1] at K
        contradiction
    | inr u =>
      cases v with
      | inl v =>
        have K := congrFun H (.finish : Pos l d m)
        change u.val .finish=true at K
        rw [u.prop.1.1] at K
        contradiction
      | inr v => exact congrArg Sum.inr (Subtype.ext H)
  have S : Function.Surjective R := by
    intro Y
    obtain ⟨w,W⟩ := Y.prop
    by_cases N : w=[]
    · subst w
      exact ⟨.inl (),Subtype.ext W⟩
    · have C : CoreOnly Y.val := W ▸ nonempty_reverse_core P w N
      have L : HasLocalPhase Y.val := W ▸ reachable_has_local_phase (by omega) P w N
      exact ⟨.inr ⟨Y.val,C,L⟩,Subtype.ext rfl⟩
  let e := reverseResiduals P m hd
  exact (Equiv.ofBijective R ⟨I,S⟩).trans ⟨e.toFun,e.invFun,e.left_inv,e.right_inv⟩

theorem parity_reversal_card_using_empty (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (LE : l+1=h*2) (SE : d+1=(e+1)*2) (ev : Even (e+1))
    (L4 : 4≤l+1) (m0 : 0<m) (solve : EmptyLongParitySolver P m) :
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) =
      1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  have D4 : 4∣d+1 := by
    obtain ⟨r,R⟩ := ev
    refine ⟨r,?_⟩
    rw [SE,R]
    omega
  have E := Nat.card_congr (parity_residual_equiv_using_empty P pres pivot1 q2 D4 hd L4 m0 solve)
  rw [Nat.card_sum,Nat.card_congr (localProfileEquiv LE SE q2),good_rows_count h e m ev] at E
  simpa using E.symm


end ReversalFormal.GeneralGates
