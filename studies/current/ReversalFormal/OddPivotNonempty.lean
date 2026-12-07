import ReversalFormal.OddPivotBorrow
import ReversalFormal.ParityAdjacent

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_zero turn_add)
open ReversalFormal.TopBand (bitCount)

private theorem push_lower (P : Spec l d) {T Y : Mask (Pos l d m)}
    (D : CappedBackStep P T Y) (rank : canonicalPotential Y=canonicalPotential T)
    (R : LowerResult P Y) : LowerResult P T := by
  obtain ⟨X,C,L,W,B,F⟩ := R
  exact ⟨X,C,L,W.trans rank,BackStep.trans P D.1 B,fun cap G Z => D.2 cap (by omega) (F cap (by omega) Z)⟩

private theorem plateau_splice_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1)
    (hd : 3*q l d≤d+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (h : L l) (j w : S d) (par : h.val%2=j.val%2) (W : Same w j)
    (h0 : T (.long h)=false) (h1 : T (.long (turn h 1))=false)
    (tie : row T j=row T (turn j 2))
    (splice : put (oppositeRow T) j (tailBit T m0) w=
      put (oppositeRow T) j (tailBit T m0) (turn w 2))
    (occ : ∃ x : L l, T (.long x)=true) : LowerResult P T := by
  have A : h.val≡j.val [MOD q l d] := by rw [q2]; exact par
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 A
  have K' : k≤Nat.lcm (l+1) (d+1) := by omega
  let Y := twistedInverse P T k h j false false
  obtain ⟨Step,F⟩ := twistedInverse_actual P pivot q2 hd T C h j k K' lh sj h0 tie false false
  have rank : canonicalPotential Y=canonicalPotential T := by simpa [bitCount,h1] using F.symm
  have al := both_ties_make_boundary Y (show 2∣d+1 from q2 ▸ Nat.gcd_dvd_right _ _) j w W
    (keep_active_tie T h j h1 D4)
    (splice_pair_actual T h j w (show 2∣d+1 from q2 ▸ Nat.gcd_dvd_right _ _) m0 W splice)
    ⟨_,twist_free_hole P T h j k K' lh false⟩ (twist_preserves_some_occupied P T h j k false h0 h1 occ)
  exact push_lower P Step rank
    (lift_lower (odd_pivot_aligned_descent P odd pivot q2 D4 hd m0 Y ⟨rfl,rfl⟩ al))

private theorem mismatch_gives_tie (T : Mask (Pos l d m)) (m0 : 0<m) (j : S d)
    (D4 : 4∣d+1) (alt : ¬TiedAt j (oppositeRow T))
    (M : oppositeRow T j≠tailBit T m0) :
    put (oppositeRow T) j (tailBit T m0) j=
      put (oppositeRow T) j (tailBit T m0) (turn j 2) := by
  have E : oppositeRow T j≠oppositeRow T (turn j 2) := fun F => alt ⟨j,rfl,F⟩
  have P : oppositeRow T (turn j 2)=tailBit T m0 := by
    cases a : oppositeRow T j <;> cases b : oppositeRow T (turn j 2) <;> cases c : tailBit T m0 <;> simp_all
  have N : turn j 2≠j := fun E => alternating_tag D4 j (by rw [E])
  simp [put,N,P]

private theorem shuttle_to_mismatch (P : Spec l d) (odd : OddPivotImage P)
    (pivot : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1)
    (hd : 3*q l d≤d+1) (m0 : 0<m) (j : S d)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (par : h.val%2=j.val%2)
    (h0 : T (.long h)=false)
    (j0 : row T j=false) (j2 : row T (turn j 2)=false)
    (occ : ∃ x : L l, T (.long x)=true) (alt : ¬TiedAt j (oppositeRow T))
    (i : Fin m) (I : oppositeRow T j≠T (.chain i)) : LowerResult P T := by
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right _ _
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have hl : 0<l := by obtain ⟨x,E⟩ := evL; omega
  have N0 : turn j 1≠j := fun E => switch_step j evD (by rw [E])
  have N2 : turn j 1≠turn j 2 := fun E => switch_step j evD (by rw [E]; exact same_step j evD)
  have walk (n : Nat) : ∀ (U : Mask (Pos l d m)), CoreOnly U → ∀ (g : L l),
      g.val%2=j.val%2 → U (.long g)=false →
      row U j=false → row U (turn j 2)=false → (∃ x : L l, U (.long x)=true) →
      (¬TiedAt j (oppositeRow U)) → ∀ (ix : Fin m), oppositeRow U j≠U (.chain ix) →
      m-ix.val=n → LowerResult P U := by
    induction n with
    | zero =>
      intro U UC g pp g0 u0 u2 occ alt ix ixD H
      have := ix.isLt
      omega
    | succ n ih =>
      intro U UC g pp g0 u0 u2 occ alt ix ixD H
      by_cases g1 : U (.long (turn g 1))=true
      · exact lift_lower (odd_pivot_aligned_descent P odd pivot q2 D4 hd m0 U UC
          ⟨g,j,pp,g0,g1,u0.trans u2.symm⟩)
      have g1' : U (.long (turn g 1))=false := Bool.eq_false_iff.2 g1
      by_cases M : oppositeRow U j=tailBit U m0
      · have A : g.val≡j.val [MOD q l d] := by rw [q2]; exact pp
        obtain ⟨k,K,lg,sj⟩ := (phase_iff g j).1 A
        have K' : k≤Nat.lcm (l+1) (d+1) := by omega
        let V := twistedInverse P U k g j false false
        let z := capturedLong P k
        obtain ⟨Step,F⟩ := twistedInverse_actual P pivot q2 hd U UC g j k K' lg sj g0
          (u0.trans u2.symm) false false
        have rank : canonicalPotential V=canonicalPotential U := by simpa [bitCount,g1'] using F.symm
        have Pz : z.val%2=j.val%2 := (capturedLong_phase P odd q2 g k lg).trans pp
        have z0 : V (.long z)=false := (twist_capture_bit P pivot U g j hl k K' lg false).trans u0
        have stay (x : S d) : row V x=row U x := by
          change (swapInverse U g j false false) (.short x)=U (.short x)
          by_cases x0 : x=j
          · subst x
            simpa [swapInverse,g1',row] using u0.symm
          by_cases x2 : x=turn j 2
          · rw [swapInverse,if_neg x0,if_pos x2,x2]
            exact u2.symm
          · by_cases x1 : x=turn j 1
            · subst x
              rw [swapInverse,if_neg N0,if_neg N2,if_pos rfl,dif_pos m0]
              exact M.symm
            · rw [swapInverse,if_neg x0,if_neg x2,if_neg x1]
        have Valt : ¬TiedAt j (oppositeRow V) := by
          rintro ⟨w,P,W⟩
          change row V (turn w 1)=row V (turn (turn w 2) 1) at W
          exact alt ⟨w,P,(stay _).symm.trans (W.trans (stay _))⟩
        have ix_lt : ix.val+1<m := by
          by_contra! X
          have E : (⟨m-1,by omega⟩ : Fin m)=ix := by apply Fin.ext; have := ix.isLt; simp; omega
          exact ixD (M.trans (show tailBit U m0=U (.chain ix) from congrArg (fun z => U (.chain z)) E))
        let iy : Fin m := ⟨ix.val+1,ix_lt⟩
        have YM : V (.chain iy)=U (.chain ix) := by
          change (swapInverse U g j false false) (.chain iy)=_
          simp [swapInverse,iy]
        have W : oppositeRow V j≠V (.chain iy) := by
          change row V (turn j 1)≠V (.chain iy)
          rw [stay,YM]
          exact ixD
        exact push_lower P Step rank (ih V ⟨rfl,rfl⟩ z Pz z0 ((stay _).trans u0) ((stay _).trans u2)
          (twist_preserves_some_occupied P U g j k false g0 g1' occ) Valt iy W (by dsimp [iy]; omega))
      · exact plateau_splice_descent P odd pivot q2 D4 hd m0 U UC g j j pp rfl g0 g1'
          (u0.trans u2.symm) (mismatch_gives_tie U m0 j D4 alt M) occ
  exact walk (m-i.val) T C h par h0 j0 j2 occ alt i I rfl

/-- The exact hole and weight accounting needs only the parity of the
pivot image. No other long permutation position is constrained. -/
theorem odd_pivot_nonempty_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (loc : HasLocalPhase T)
    (occ : ∃ x : L l, T (.long x)=true) : LowerResult P T := by
  by_cases H : AlignedLongBoundary T
  · exact lift_lower (odd_pivot_aligned_descent P odd pivot q2 D4 hd m0 T C H)
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right _ _
  obtain ⟨h,r,par,h0,tie⟩ := find_tie_at T q2 loc
  have h1 : T (.long (turn h 1))=false := Bool.eq_false_iff.2 (fun X => H ⟨h,r,par,h0,X,tie⟩)
  have alt : ¬TiedAt r (oppositeRow T) := by
    rintro ⟨w,W,Wt⟩
    apply H
    exact both_ties_make_boundary T evD r w W tie (by
      rw [turn_plus_comm w 1 2]
      exact Wt) ⟨h,h0⟩ occ
  have done (j : S d) (J : Same j r) (E : row T j=row T (turn j 2))
      (F : TiedAt r (put (oppositeRow T) j (tailBit T m0))) : LowerResult P T := by
    obtain ⟨w,W,F⟩ := F
    exact plateau_splice_descent P odd pivot q2 D4 hd m0 T C h j w (par.trans J.symm)
      (W.trans J.symm) h0 h1 E F occ
  by_cases Z : ∃ j, Same j r ∧ row T j=false ∧ row T (turn j 2)=false
  · by_cases E : ∃ j, Same j r ∧ row T j=true ∧ row T (turn j 2)=true
    · by_cases X : ∃ j, Same j r ∧ row T j=row T (turn j 2) ∧ oppositeRow T j≠tailBit T m0
      · obtain ⟨j,J,F,M⟩ := X
        have nj : ¬TiedAt j (oppositeRow T) := fun ⟨w,W,t⟩ => alt ⟨w,W.trans J,t⟩
        exact done j J F ⟨j,J,mismatch_gives_tie T m0 j D4 nj M⟩
      have frozen (j : S d) (J : Same j r) (F : row T j=row T (turn j 2)) :
          oppositeRow T j=tailBit T m0 := by by_contra G; exact X ⟨j,J,F,G⟩
      obtain ⟨z,Z,z0,z2⟩ := Z
      by_cases buf : ∃ i : Fin m, T (.chain i)≠tailBit T m0
      · obtain ⟨i,I⟩ := buf
        exact shuttle_to_mismatch P odd pivot q2 D4 hd m0 z T C h (par.trans Z.symm)
          h0 z0 z2 occ (fun ⟨w,W,t⟩ => alt ⟨w,W.trans Z,t⟩) i
          (by rw [frozen z Z (z0.trans z2.symm)]; exact I.symm)
      · obtain ⟨w,W,w1,_⟩ := E
        obtain ⟨j,J,j0,j2,j4⟩ := occur001 evD (row T) z z0 z2 w (W.trans Z.symm) w1
        have pr : Same j r := J.trans Z
        let e := tailBit T m0
        have j1 : row T (turn j 1)=e := frozen j pr (j0.trans j2.symm)
        have j5 : row T (turn j 5)=e := by
          have F₁ : oppositeRow T j≠oppositeRow T (turn j 2) := fun E => alt ⟨j,pr,E⟩
          have F₂ : oppositeRow T (turn j 2)≠oppositeRow T (turn (turn j 2) 2) :=
            fun E => alt ⟨_,(same_step j evD).trans pr,E⟩
          have Q : oppositeRow T (turn (turn j 2) 2)=oppositeRow T j := by
            cases u : oppositeRow T j <;> cases v : oppositeRow T (turn j 2) <;>
              cases w : oppositeRow T (turn (turn j 2) 2) <;> simp_all
          change row T (turn (turn (turn j 2) 2) 1)=row T (turn j 1) at Q
          rw [turn_add,turn_add] at Q
          exact Q.trans j1
        exact odd_pivot_borrow P odd pivot q2 D4 hd m0 T C h j e (par.trans pr.symm)
          h0 h1 j0 j2 j4 j1 j5 (fun x => Classical.not_not.1 (fun N => buf ⟨x,N⟩)) occ
    · have no (x : S d) (p : Same x r) (u : (!row T x)=false) : (!row T (turn x 2))=true := by
        apply Bool.eq_true_of_not_eq_false
        intro v
        have P : row T x=true := by cases w : row T x <;> simp_all
        have Q : row T (turn x 2)=true := by cases w : row T (turn x 2) <;> simp_all
        exact E ⟨x,p,P,Q⟩
      obtain ⟨j,J,j0,j2⟩ := Z
      obtain ⟨z,Z,z0,z2,W⟩ := splice_retains_eq D4 (by omega) r (fun x => !row T x)
        (oppositeRow T) (tailBit T m0) no ⟨j,J,by simp [j0],by simp [j2]⟩
      have U : row T z=row T (turn z 2) := by
        cases a : row T z <;> cases b : row T (turn z 2) <;> simp_all
      exact done z Z U W
  · have no (x : S d) (p : Same x r) (u : row T x=false) : row T (turn x 2)=true :=
      Bool.eq_true_of_not_eq_false (fun v => Z ⟨x,p,u,v⟩)
    have R : row T r=true := Bool.eq_true_of_not_eq_false (fun u => Z ⟨r,rfl,u,tie.symm.trans u⟩)
    obtain ⟨j,J,j0,j2,W⟩ := splice_retains_eq D4 (by omega) r (row T)
      (oppositeRow T) (tailBit T m0) no ⟨r,rfl,R,tie.symm.trans R⟩
    exact done j J (j0.trans j2.symm) W

end ReversalFormal.GeneralGates
