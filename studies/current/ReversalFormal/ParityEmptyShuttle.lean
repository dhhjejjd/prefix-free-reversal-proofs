import ReversalFormal.ParityEmptyEleven

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_zero turn_period)
open ReversalFormal.TopBand (bitCount)

theorem parity_zero_long_shuttle (P : Spec l d)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (j : S d) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (j0 : row T j=false) (j2 : row T (turn j 2)=false) (i : Fin m) :
    ∃ Y, CappedBackStep P T Y ∧ CoreOnly Y ∧ (∀ x : L l, Y (.long x)=false) ∧
      canonicalPotential Y=canonicalPotential T ∧
      row Y (turn j 1)=T (.chain i) ∧
      (∀ x : S d, x≠turn j 1 → row Y x=row T x) := by
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have non0 : turn j 1≠j := fun E => switch_step j evD (by rw [E])
  have non2 : turn j 1≠turn j 2 := fun E => switch_step j evD
    (by change (turn j 1).val%2=j.val%2; rw [E]; exact same_step j evD)
  let h : L l := ⟨j.val%2,by omega⟩
  have par : h.val≡j.val [MOD q l d] := by rw [q2]; exact Nat.mod_mod _ _
  have oneStep (U : Mask (Pos l d m)) (Uc : CoreOnly U)
      (eu : ∀ x : L l, U (.long x)=false) (u0 : row U j=false) (u2 : row U (turn j 2)=false) :
      let V := swapInverse U h j false false
      CappedBackStep P U V ∧ CoreOnly V ∧ (∀ x : L l, V (.long x)=false) ∧
      canonicalPotential V=canonicalPotential U ∧
      row V (turn j 1)=U (.chain ⟨m-1,by omega⟩) ∧
      (∀ x : S d, x≠turn j 1 → row V x=row U x) ∧
      (∀ (u : Fin m) (H : u.val+1<m), V (.chain ⟨u.val+1,H⟩)=U (.chain u)) := by
    let V := swapInverse U h j false false
    obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 par
    let W := twistedInverse P U k h j false false
    have R := twistedInverse_actual P pivot1 q2 hd U Uc h j k (by omega) lh sj
      (eu _) (u0.trans u2.symm) false false
    have emptyW (x : L l) : W (.long x)=false := by
      change twistedInverse P U k h j false false (.long x)=false
      rw [twisted_long_formula]
      simp [eu,u0]
    have emptyV (x : L l) : V (.long x)=false := by
      change (swapInverse U h j false false) (.long x)=false
      simp [swapInverse,eu,show U (.short j)=false from u0]
    have WV : W=V := by
      funext x
      cases x with
      | long x => exact (emptyW x).trans (emptyV x).symm
      | short | chain | finish | dead => rfl
    rw [show twistedInverse P U k h j false false=W from rfl,WV] at R
    have p := R.2
    simp [eu,bitCount] at p
    refine ⟨R.1,swapInverse_core ..,emptyV,p.symm,by simp [V,row,swapInverse,non0,non2,m0],?_,?_⟩
    · intro x X
      change (swapInverse U h j false false) (.short x)=U (.short x)
      by_cases J : x=j
      · subst x
        change U (.short j)=false at u0
        simp [swapInverse,eu,show U (.short j)=false from u0]
      by_cases K : x=turn j 2
      · rw [swapInverse,if_neg J,if_pos K,K]
        exact u2.symm
      · rw [swapInverse,if_neg J,if_neg K,if_neg X]
    · intro u H
      simp [V,swapInverse]
  have walk (n : Nat) : ∀ (U : Mask (Pos l d m)) (Uc : CoreOnly U)
      (eu : ∀ x : L l, U (.long x)=false) (u0 : row U j=false) (u2 : row U (turn j 2)=false)
      (ix : Fin m), m-ix.val=n →
      ∃ Y, CappedBackStep P U Y ∧ CoreOnly Y ∧ (∀ x : L l, Y (.long x)=false) ∧
        canonicalPotential Y=canonicalPotential U ∧
        row Y (turn j 1)=U (.chain ix) ∧
        (∀ x : S d, x≠turn j 1 → row Y x=row U x) := by
    induction n with
    | zero =>
      intro U Uc eu u0 u2 ix H
      have Z := ix.isLt
      omega
    | succ n ih =>
      intro U Uc eu u0 u2 ix H
      obtain ⟨B,Vc,ev,rank,tail,rest,move⟩ := oneStep U Uc eu u0 u2
      let V := swapInverse U h j false false
      change CappedBackStep P U V at B
      have V0 : row V j=false := (rest j non0.symm).trans u0
      have V2 : row V (turn j 2)=false := (rest _ non2.symm).trans u2
      by_cases E : ix.val+1=m
      · have J : (⟨m-1,by omega⟩ : Fin m)=ix := by apply Fin.ext; simp; omega
        exact ⟨V,B,Vc,ev,rank,J ▸ tail,rest⟩
      · have Hx : ix.val+1<m := by have := ix.isLt; omega
        let ix' : Fin m := ⟨ix.val+1,Hx⟩
        have NN : m-ix'.val=n := by dsimp [ix']; omega
        obtain ⟨Y,A,Yc,ey,wy,ty,ry⟩ := ih V Vc ev V0 V2 ix' NN
        exact ⟨Y,⟨BackStep.trans P B.1 A.1,
          fun cap H Z => B.2 cap H (A.2 cap (rank.symm ▸ H) Z)⟩,
          Yc,ey,wy.trans rank,ty.trans (move ix Hx),fun x E => (ry x E).trans (rest x E)⟩
  exact walk (m-i.val) T C empty j0 j2 i rfl


theorem parity_buffered_gap_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (j : S d) (j0 : row T j=false) (j2 : row T (turn j 2)=false)
    (near : row T (turn (turn j 1) 2)=true) (i : Fin m) (fullBit : T (.chain i)=true) :
    LowerResult P T := by
  obtain ⟨Y,B,Yc,ey,rank,chosen,rest⟩ := parity_zero_long_shuttle P pivot1 q2 hd m0 j T C empty j0 j2 i
  have M : turn (turn j 1) 2≠turn j 1 := fun E => alternating_tag D4 (turn j 1) (by rw [E])
  obtain ⟨X,A,Xc,Xl,Xr,lift⟩ := parity_empty_long_eleven_unit_rise_descent P odd pivot1 q2 D4 hd m0 L4 Y Yc ey
    (turn j 1) (chosen.trans fullBit) ((rest _ M).trans near)
  exact ⟨X,Xc,Xl,Xr.trans rank,BackStep.trans P B.1 A,
    fun cap H R => B.2 cap (by omega) (lift cap (by omega) R)⟩

theorem parity_triple_zero_with_buffer_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (zeroes : ∃ j : S d, row T j=false ∧ row T (turn j 1)=false ∧ row T (turn j 2)=false)
    (someShort : ∃ x : S d, row T x=true) (someChain : ∃ i : Fin m, T (.chain i)=true) :
    LowerResult P T := by
  obtain ⟨j,A,B,Ct⟩ := receiver_before_short_one T zeroes someShort
  obtain ⟨i,I⟩ := someChain
  exact parity_buffered_gap_descent P odd pivot1 q2 D4 hd L4 m0 T C empty j A B Ct i I

/-- Move an isolated short one into a chain with a zero, then extract a
buffered one near another occupied short site. Net descent, no overshoot. -/
theorem parity_drain_isolated_short_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (CT : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (j : S d) (j0 : row T j=false) (j1 : row T (turn j 1)=true)
    (j2 : row T (turn j 2)=false) (someOther : ∃ x : S d, x≠turn j 1 ∧ row T x=true)
    (iz : Fin m) (iz0 : T (.chain iz)=false) :
    LowerResult P T := by
  classical
  obtain ⟨Y,B,YC,ey,rank,slot,rest⟩ :=
    parity_zero_long_shuttle P pivot1 q2 hd m0 j T CT empty j0 j2 iz
  have Y0 : row Y j=false := (rest j (fun E => switch_step j ((show (2:Nat)∣4 by decide).trans D4) (by rw [←E]))).trans j0
  have Y1 : row Y (turn j 1)=false := slot.trans iz0
  have Y2 : row Y (turn j 2)=false := (rest _ (fun E =>
    switch_step j ((show (2:Nat)∣4 by decide).trans D4) (by rw [←E]; exact same_step j ((show (2:Nat)∣4 by decide).trans D4)))).trans j2
  obtain ⟨x,N,H⟩ := someOther
  have Yx : row Y x=true := (rest x N).trans H
  have Ybuf : ∃ i : Fin m, Y (.chain i)=true := by
    by_contra! buf
    have yempty (i : Fin m) : Y (.chain i)=false := Bool.eq_false_iff.2 (buf i)
    have eqLong (U : Mask (Pos l d m)) (E : ∀ u : L l, U (.long u)=false) :
        longMass U=0 := by simp [longMass,E,bitCount]
    have W : totalWeight Y=totalWeight T := by
      unfold canonicalPotential at rank
      rwa [eqLong Y ey,eqLong T empty,Nat.add_zero,Nat.add_zero] at rank
    let occ (U : Mask (Pos l d m)) := ReversalFormal.ExitObstructions.occupied U
    have sub : occ Y⊆occ T := by
      intro p R
      have A := ReversalFormal.ExitObstructions.mem_occupied.1 R
      apply ReversalFormal.ExitObstructions.mem_occupied.2
      cases p with
      | long u => rw [ey] at A; contradiction
      | chain u => rw [yempty] at A; contradiction
      | finish => rw [YC.1] at A; contradiction
      | dead => rw [YC.2] at A; contradiction
      | short u =>
        by_cases K : u=turn j 1
        · change row Y u=true at A
          rw [K,Y1] at A; contradiction
        · exact (rest u K).symm.trans A
    have proper : occ Y ⊂ occ T := by
      apply Finset.ssubset_iff_subset_ne.2
      refine ⟨sub,?_⟩
      intro E
      have M : (.short (turn j 1) : Pos l d m)∈occ T :=
        ReversalFormal.ExitObstructions.mem_occupied.2 j1
      rw [←E] at M
      have J := ReversalFormal.ExitObstructions.mem_occupied.1 M
      change row Y (turn j 1)=true at J
      rw [Y1] at J
      contradiction
    have E := Finset.card_lt_card proper
    exact (Nat.ne_of_lt E) W
  obtain ⟨X,XC,L,Xr,A,lift⟩ :=
    parity_triple_zero_with_buffer_descent P odd pivot1 q2 D4 hd L4 m0 Y YC ey ⟨j,Y0,Y1,Y2⟩ ⟨x,Yx⟩ Ybuf
  exact ⟨X,XC,L,Xr.trans rank,BackStep.trans P B.1 A,fun cap H R => B.2 cap (by omega) (lift cap (by omega) R)⟩



end ReversalFormal.GeneralGates
