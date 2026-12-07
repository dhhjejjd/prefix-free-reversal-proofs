import ReversalFormal.TwoPhaseCount

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_period)
open ReversalFormal.TopBand (bitCount)

/-- A short 11 gate is usable even when each long phase consists of just
one site, if the displaced opposite-phase bit still permits a short tie. -/
def SafeCapture (T : Mask (Pos l d m)) (m0 : 0<m) : Prop :=
  ∃ j : S d, row T j=true ∧ row T (turn j 2)=true ∧
    TiedAt j (put (oppositeRow T) j (tailBit T m0))

theorem safe_capture_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1)
    (hd : 3*q l d≤d+1) (m0 : 0<m) (T : Mask (Pos l d m)) (TC : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false) (safe : SafeCapture T m0) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  have hl : 0<l := by
    by_contra! E
    have Z : l=0 := by omega
    subst l
    simp at evL
  obtain ⟨j,J0,J2,w,W,Tie⟩ := safe
  let h : L l := ⟨j.val%2,by omega⟩
  have par : h.val≡j.val [MOD q l d] := by
    rw [q2]
    exact Nat.mod_mod _ _
  let Y := swapInverse T h j false false
  have R := swapInverse_actual P idPerm pivot1 q2 hd T TC h j par (empty _) (J0.trans J2.symm) false false
  have YC : CoreOnly Y := swapInverse_core ..
  have E := long_new_edge T h j hl
  have B : AlignedLongBoundary Y :=
    ⟨prevLong h,turn w 1,prevLong_parity h w j evL evD (Nat.mod_mod _ _) W,E.1,
      by rw [prevLong_step]; exact E.2.trans J0,
      splice_pair_actual T h j w evD m0 W Tie⟩
  obtain ⟨X,F,XC,XL,XP⟩ := aligned_long_boundary_descent P idPerm pivot1 q2 D4 hd m0 Y YC B
  have YP := R.2
  simp [empty,bitCount] at YP
  change canonicalPotential T=canonicalPotential Y at YP
  exact ⟨X,⟨BackStep.trans P R.1.1 F.1,fun cap H Z => R.1.2 cap H (F.2 cap (YP ▸ H) Z)⟩,
    XC,XL,XP.trans YP.symm⟩

private theorem put_agrees_else {A : S d→Bool} {x y : S d} {b : Bool} (ne : y≠x) :
    put A x b y=A y := if_neg ne

private theorem tag_step_four (D4 : 4∣d+1) (x : S d) :
    (turn x 4).val%4=x.val%4 := by
  change ((x.val+4)%(d+1))%4=x.val%4
  rw [Nat.mod_mod_of_dvd _ D4]
  omega

private theorem spare_site (x y : S d) (D4 : 4∣d+1) (hd : 6≤d+1) :
    ∃ z : S d, Same z x ∧ z≠x ∧ z≠y := by
  have evD := (show (2:Nat)∣4 by decide).trans D4
  have a : turn x 2≠x := fun E => alternating_tag D4 x (by rw [E])
  by_cases B : turn x 2=y
  · have e : turn x 4≠x := by
      intro H
      have F : turn (turn (0:S d) 4) x.val=turn (0:S d) x.val := by
        rw [turn_plus_comm,CoprimeThree.turn_start]; exact H
      have J := congrArg Fin.val (turn_inj _ F)
      simp [turn,Nat.mod_eq_of_lt (show 4<d+1 by omega)] at J
    have f : turn x 4≠y := by
      intro E
      have W := tag_step_four D4 x
      rw [E,←B] at W
      exact alternating_tag D4 x (by rw [W])
    refine ⟨turn x 4,?_,e,f⟩
    unfold Same
    rw [mod_turn _ _ evD]
    omega
  · exact ⟨turn x 2,same_step x evD,a,B⟩

/-- For a nonalternating opposite row, at most one candidate splice site
can turn it into an alternating row. -/
theorem unsafe_splice_unique (D4 : 4∣d+1) (hd : 6≤d+1) (r : S d)
    (B : S d→Bool) (b : Bool) (R : TiedAt r B) (x y : S d)
    (X : Same x r) (Y : Same y r)
    (HX : ¬TiedAt r (put B x b)) (HY : ¬TiedAt r (put B y b)) :
    x=y := by
  by_contra ne
  obtain ⟨z,Z,z0,z1⟩ := spare_site x y D4 hd
  have ev := (show (2:Nat)∣4 by decide).trans D4
  have E : put B x b z=put B y b z := by simp [put,z0,z1]
  have U := alt_uniq_on_phase ev r (put B x b) (put B y b) HX HY z (Z.trans X) E x X
  have F : B x=b := by simpa [put,ne] using U.symm
  have A : put B x b=B := by
    funext p
    by_cases K : p=x <;> simp [put,K,F]
  exact HX (A.symm ▸ R)

/-- If a 00-free short phase contains a 11, a safe capture always exists.
This part of the earlier argument never needs spare space in the long row. -/
theorem safe_capture_of_no00 (D4 : 4∣d+1) (hd : 6≤d+1)
    (T : Mask (Pos l d m)) (m0 : 0<m) (r : S d)
    (no00 : ∀ x, Same x r → row T x=false → row T (turn x 2)=true)
    (eleven : ∃ j, Same j r ∧ row T j=true ∧ row T (turn j 2)=true) :
    SafeCapture T m0 := by
  obtain ⟨j,J,A,B,w,W,E⟩ :=
    splice_retains_eq D4 hd r (row T) (oppositeRow T) (tailBit T m0) no00 eleven
  exact ⟨j,A,B,w,W.trans J.symm,E⟩

/-- Exact structure of the first obstruction for a particular short 11:
the opposite row is alternating after modifying just the splice site. -/
theorem failed_capture_opposite_alternates (T : Mask (Pos l d m)) (m0 : 0<m)
    (bad : ¬SafeCapture T m0) (j : S d) (J : row T j=true ∧ row T (turn j 2)=true) :
    ¬TiedAt j (put (oppositeRow T) j (tailBit T m0)) := fun H => bad ⟨j,J.1,J.2,H⟩


private theorem at_val_small (i : Nat) (I : i<d+1) : (atS d i).val=i := by
  simp [atS,turn,Nat.mod_eq_of_lt I]

private theorem zero_long_light (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (L : ∀ x, T (.long x)=false) (J : row T j=false) :
    ∀ x, swapInverse T h j false true (.long x)=false := by
  intro x
  change T (.short j)=false at J
  by_cases A : turn x 1=h <;> by_cases B : turn x 1=turn h 1 <;>
    simp [swapInverse,A,B,L,J]

/-- The second obstruction is not frozen: a missing one in the opposite
alternating row permits four inverse gates with potential +1,+1,0,-1.
Only the listed six positions and the original chain tail are used. -/
theorem near_alternating_capture_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (TC : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false) (tail : tailBit T m0=true)
    (u0 : row T (atS d 0)=true) (u1 : row T (atS d 1)=false)
    (u2 : row T (atS d 2)=true) (u3 : row T (atS d 3)=false)
    (u5 : row T (atS d 5)=true) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧
      BackStep P T X ∧ ∀ cap, canonicalPotential T+1≤cap →
        CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have hl : 0<l := by
    by_contra! E
    have Z : l=0 := by omega
    subst l
    simp at evL
  have D6 : 6≤d+1 := by omega
  let h : L l := turn 0 1
  have vert : h.val=1 := by simp [h,turn,Nat.mod_eq_of_lt (show 1<l+1 by omega)]
  have par (n : Nat) (N : n<d+1) (B : n%2=1) :
      h.val≡(atS d n).val [MOD q l d] := by rw [q2,vert,at_val_small _ N]; exact B.symm
  have a0 : atS d 0=(0:S d) := CoprimeThree.turn_zero _
  have stepped (i j : Nat) : turn (atS d i) j=atS d (i+j) := turn_add _ _ _
  let A := swapInverse T h (atS d 1) false true
  let B := swapInverse A h (atS d 3) false false
  let Z := swapInverse B (0:L l) (0:S d) false false
  have Arow (n : Nat) (N : n<d+1) :
      row A (atS d n)=if n=3 then true else row T (atS d n) := by
    dsimp only [A]
    unfold row
    rw [short_swap_at _ _ 1 n (by omega) N true]
    by_cases W : n=1
    · subst n
      simp [empty,show T (.short (atS d 1))=false from u1]
    by_cases Y : n=2
    · subst n
      have V : T (.chain ⟨m-1,by omega⟩)=true := tail
      simp [m0,V,show T (.short (atS d 2))=true from u2]
    · simp [W,Y]
  have Al : ∀ u : L l, A (.long u)=false := zero_long_light T h _ empty u1
  have A3 : row A (atS d 3)=true := by rw [Arow _ (by omega),if_pos rfl]
  have A5 : row A (atS d 5)=true := by rw [Arow _ (by omega),if_neg (by decide)]; exact u5
  have r1 := swapInverse_actual P idPerm pivot1 q2 hd T TC h (atS d 1)
    (par _ (by omega) (by decide)) (empty _) (by rw [stepped]; exact u1.trans u3.symm) false true
  have r2 := swapInverse_actual P idPerm pivot1 q2 hd A (swapInverse_core ..) h (atS d 3)
    (par _ (by omega) (by decide)) (Al _) (by rw [stepped]; exact A3.trans A5.symm) false false
  have Bl : ∀ u : L l, B (.long u)=decide (u=h) := occurs_zero_long_single A h _ Al hl A3
  have Bl0 : B (.long (0:L l))=false := by
    rw [Bl]
    have N : (0:L l)≠h := fun K => by have E := congrArg Fin.val K; rw [Fin.val_zero,vert] at E; contradiction
    simp [N]
  have Bl1 : B (.long (turn 0 1))=true := by change B (.long h)=true; simp [Bl]
  have Brow (n : Nat) (N : n<d+1) (E₁ : n≠3) (E₂ : n≠4) (E₃ : n≠5) :
      row B (atS d n)=row A (atS d n) := by
    dsimp only [B]
    unfold row
    rw [short_swap_at _ _ 3 n (by omega) N false]
    simp [E₁,E₂,E₃]
  have B0 : row B 0=true := by
    rw [←a0,Brow 0 (by omega) (by decide) (by decide) (by decide),Arow 0 (by omega),if_neg (by decide)]
    exact u0
  have B2 : row B (atS d 2)=true := by
    rw [Brow 2 (by omega) (by decide) (by decide) (by decide),Arow 2 (by omega),if_neg (by decide)]
    exact u2
  have B3 : row B (atS d 3)=false := by
    dsimp only [B]
    unfold row
    rw [short_swap_at _ _ 3 3 (by omega) (by omega) false,if_pos rfl,Al]
  have B5 : row B (atS d 5)=false := by
    dsimp only [B]
    unfold row
    rw [short_swap_at _ _ 3 5 (by omega) (by omega) false]
    rfl
  have r3 := swapInverse_actual P idPerm pivot1 q2 hd B (swapInverse_core ..)
    (0:L l) (0:S d) (by rfl) Bl0 (B0.trans B2.symm) false false
  have Zedge := long_new_edge B (0:L l) (0:S d) hl
  have Zrow (n : Nat) (N : n<d+1) (N₀ : n≠0) (N₁ : n≠1) (N₂ : n≠2) :
      row Z (atS d n)=row B (atS d n) := by
    dsimp only [Z]
    unfold row
    rw [←a0,short_swap_at _ _ 0 n (by omega) N false]
    simp [N₀,N₁,N₂]
  have phase : (prevLong (0:L l)).val%2=(atS d 3).val%2 := by
    have P := mod_turn (prevLong (0:L l)) 1 evL
    rw [prevLong_step,Fin.val_zero] at P
    rw [at_val_small _ (by omega)]
    omega
  have boundary : AlignedLongBoundary Z :=
    ⟨prevLong 0,atS d 3,phase,Zedge.1,by rw [prevLong_step]; exact Zedge.2.trans B0,by
      change row Z (atS d 3)=row Z (turn (atS d 3) 2)
      rw [stepped,Zrow 3 (by omega) (by decide) (by decide) (by decide),
        Zrow 5 (by omega) (by decide) (by decide) (by decide),B3,B5]⟩
  obtain ⟨X,F,XC,XL,XP⟩ :=
    aligned_long_boundary_descent P idPerm pivot1 q2 D4 hd m0 Z (swapInverse_core ..) boundary
  have W1 := r1.2
  have W2 := r2.2
  have W3 := r3.2
  simp [empty,bitCount] at W1
  simp [Al,bitCount] at W2
  simp [Bl1,bitCount] at W3
  change canonicalPotential T+1=canonicalPotential A at W1
  change canonicalPotential A=canonicalPotential B at W2
  change canonicalPotential B=canonicalPotential Z+1 at W3
  refine ⟨X,XC,XL,by omega,
    BackStep.trans P (BackStep.trans P (BackStep.trans P r1.1.1 r2.1.1) r3.1.1) F.1,?_⟩
  intro cap H R
  exact r1.1.2 cap (by omega) (r2.1.2 cap (by omega) (r3.1.2 cap (by omega) (F.2 cap (by omega) R)))


private theorem row_at_rot (T : Mask (Pos l d m)) (j : S d) (k : ℕ) :
    row (rotated T j.val) (atS d k)=row T (turn j k) := by
  change row T (turn (turn (0:S d) k) j.val)=_
  rw [turn_plus_comm,CoprimeThree.turn_start]

/-- If the old opposite phase has a missing one at the offending splice,
the four-gate macro applies in the coordinates of that splice. -/
theorem missing_one_capture_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (empty : ∀ x : L l, T (.long x)=false)
    (j : S d) (J0 : row T j=true) (J2 : row T (turn j 2)=true)
    (J1 : oppositeRow T j=false) (tail : tailBit T m0=true)
    (alt : ¬TiedAt j (put (oppositeRow T) j true)) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧
      BackStep P T X ∧ ∀ cap, canonicalPotential T+1≤cap →
        CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  let A := put (oppositeRow T) j true
  have ev := (show (2:Nat)∣4 by decide).trans D4
  have h2 : turn j 2≠j := fun E => alternating_tag D4 j (by rw [E])
  have h4 : turn (turn j 2) 2≠j := by
    intro E
    have F : turn (turn (0:S d) 4) j.val=turn (0:S d) j.val := by
      rw [turn_plus_comm,CoprimeThree.turn_start]
      simpa only [turn_add] using E
    have H := congrArg Fin.val (turn_inj _ F)
    simp [turn,Nat.mod_eq_of_lt (show 4<d+1 by omega)] at H
  have other (x : S d) (H : Same x j) : A (turn x 2)= !A x := by
    have B : A x≠A (turn x 2) := fun E => alt ⟨x,H,E⟩
    cases E : A x <;> cases F : A (turn x 2) <;> simp_all
  have x0 : A j=true := by simp [A,put]
  have x2 := other j rfl
  have x4 := other (turn j 2) (same_step j ev)
  rw [x0] at x2
  rw [show A (turn j 2)=false from x2] at x4
  have op2 : oppositeRow T (turn j 2)=false := (put_agrees_else h2).symm.trans x2
  have op4 : oppositeRow T (turn (turn j 2) 2)=true := (put_agrees_else h4).symm.trans x4
  let U := rotated T j.val
  have rank : canonicalPotential U=canonicalPotential T := canonical_rotation_conserves T j.val
  have U0 : row U (atS d 0)=true := by rw [row_at_rot, CoprimeThree.turn_zero]; exact J0
  have U1 : row U (atS d 1)=false := by rw [row_at_rot]; exact J1
  have U2 : row U (atS d 2)=true := by rw [row_at_rot]; exact J2
  have U3 : row U (atS d 3)=false := by
    rw [row_at_rot]
    simpa [row,oppositeRow,turn_add] using op2
  have U5 : row U (atS d 5)=true := by
    rw [row_at_rot]
    simpa [row,oppositeRow,turn_add] using op4
  obtain ⟨X,XC,XL,W,B,H⟩ :=
    near_alternating_capture_descent P idPerm pivot1 q2 D4 hd m0 U C (fun _ => empty _)
      tail U0 U1 U2 U3 U5
  have R := CappedBackStep.unrotate P T C j.val
  exact ⟨X,XC,XL,W.trans rank,BackStep.trans P R.1 B,fun cap U R' => R.2 cap (by omega) (H cap (by omega) R')⟩

/-- When a replacement 0 repairs an opposite alternating row, the old
opposite row is 00-free and itself offers a safe 11 capture. -/
theorem excess_one_alternating_safe (D4 : 4∣d+1) (hd : 6≤d+1)
    (T : Mask (Pos l d m)) (m0 : 0<m) (j : S d)
    (J : oppositeRow T j=true) (tail : tailBit T m0=false)
    (A : ¬TiedAt j (put (oppositeRow T) j false)) : SafeCapture T m0 := by
  let op := oppositeRow T
  let f := put op j false
  have ev := (show (2:Nat)∣4 by decide).trans D4
  have g : turn j 2≠j := fun E => alternating_tag D4 j (by rw [E])
  have f0 : f j=false := by simp [f,put]
  have f2 : f (turn j 2)=true := by
    apply Bool.eq_true_of_not_eq_false
    intro E
    exact A ⟨j,rfl,f0.trans E.symm⟩
  have op2 : op (turn j 2)=true := (put_agrees_else g).symm.trans f2
  have no00 (x : S d) (X : Same x (turn j 1)) (Q : row T x=false) :
      row T (turn x 2)=true := by
    obtain ⟨p,E⟩ := (Finite.surjective_of_injective (fun _ _ K => turn_inj 1 K) :
      Function.Surjective (fun z : S d => turn z 1)) x
    change turn p 1=x at E
    have P : Same p j := by
      unfold Same at *
      rw [←E,mod_turn _ _ ev,mod_turn _ _ ev] at X
      omega
    have opP : op p=false := by change row T (turn p 1)=false; rwa [E]
    have p_ne : p≠j := fun H => by rw [H] at opP; exact Bool.false_ne_true (opP.symm.trans J)
    have F : f p=false := (put_agrees_else p_ne).trans opP
    have H : f (turn p 2)=true := by
      apply Bool.eq_true_of_not_eq_false
      exact fun N => A ⟨p,P,F.trans N.symm⟩
    have U : op (turn p 2)=true := by
      by_cases E : turn p 2=j
      · rwa [E]
      · exact (put_agrees_else E).symm.trans H
    change row T (turn (turn p 2) 1)=true at U
    rwa [turn_plus_comm,E] at U
  have pair : ∃ y, Same y (turn j 1) ∧ row T y=true ∧ row T (turn y 2)=true := by
    refine ⟨turn j 1,rfl,J,?_⟩
    simpa [row,op,oppositeRow,turn_add] using op2
  exact safe_capture_of_no00 D4 hd T m0 (turn j 1) no00 pair

/-- If an unsafe 11 changes the opposite row rather than leaving it
alone, the target always has a bounded descent. -/
theorem changed_splice_eleven_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (empty : ∀ x : L l, T (.long x)=false)
    (j : S d) (J0 : row T j=true) (J2 : row T (turn j 2)=true)
    (change : oppositeRow T j≠tailBit T m0) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧
      BackStep P T X ∧ ∀ cap, canonicalPotential T+1≤cap →
        CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  by_cases A : SafeCapture T m0
  · obtain ⟨X,F,XC,XL,W⟩ := safe_capture_descent P idPerm pivot1 q2 D4 hd m0 T C empty A
    exact ⟨X,XC,XL,W,F.1,fun cap H R => F.2 cap (by omega) R⟩
  · have N := failed_capture_opposite_alternates T m0 A j ⟨J0,J2⟩
    cases tail : tailBit T m0 with
    | false =>
      rw [tail] at N
      have B : oppositeRow T j=true := Bool.eq_true_of_not_eq_false (tail ▸ change)
      exact (A (excess_one_alternating_safe D4 (by omega) T m0 j B tail N)).elim
    | true =>
      rw [tail] at N
      have B : oppositeRow T j=false := Bool.eq_false_iff.2 (tail ▸ change)
      exact missing_one_capture_descent P idPerm pivot1 q2 D4 hd m0 T C empty j J0 J2 B tail N


/-- Changing a 00 splice with a chain bit leaves a safe 11 elsewhere when
the original opposite row was alternating. Alternation cannot be restored
by changing a different site. -/
theorem alter_splice_then_capture (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (empty : ∀ x : L l, T (.long x)=false)
    (x j : S d) (Pj : Same j x) (X0 : row T x=true) (X2 : row T (turn x 2)=true)
    (J0 : row T j=false) (J2 : row T (turn j 2)=false)
    (alt : ¬TiedAt x (oppositeRow T)) (i : Fin m)
    (diff : T (.chain i)≠oppositeRow T j) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  have ev := (show (2:Nat)∣4 by decide).trans D4
  obtain ⟨Y,B,YC,Yl,rank,J,rest⟩ :=
    zero_long_shuttle P idPerm pivot1 q2 D4 hd m0 j T C empty J0 J2 i
  have xj : x≠j := fun E => by rw [E,J0] at X0; contradiction
  have x0 : row Y x=true := by
    rw [rest]
    · exact X0
    · intro E
      exact switch_step j ev (E ▸ Pj.symm)
  have x2 : row Y (turn x 2)=true := by
    rw [rest]
    · exact X2
    · intro E
      have P : Same (turn x 2) j := (same_step x ev).trans Pj.symm
      exact switch_step j ev (E ▸ P)
  have existsTie : TiedAt x (put (oppositeRow Y) x (tailBit Y m0)) := by
    by_contra! N
    obtain ⟨z,Z,z0,z1⟩ := spare_site x j D4 (by omega)
    have agree : put (oppositeRow Y) x (tailBit Y m0) z=oppositeRow T z := by
      rw [put_agrees_else z0]
      apply rest
      exact fun E => z1 (turn_inj 1 E)
    have E := alt_uniq_on_phase ev x (put (oppositeRow Y) x (tailBit Y m0))
      (oppositeRow T) N alt z Z agree j Pj
    rw [put_agrees_else xj.symm] at E
    exact diff (J.symm.trans E)
  obtain ⟨Z,W,ZC,ZL,R⟩ :=
    safe_capture_descent P idPerm pivot1 q2 D4 hd m0 Y YC Yl ⟨x,x0,x2,existsTie⟩
  exact ⟨Z,⟨BackStep.trans P B.1 W.1,fun cap H G => B.2 cap H (W.2 cap (rank.symm ▸ H) G)⟩,
    ZC,ZL,R.trans rank⟩

/-- The unhandled configurations after the safe, altered, and shuttle
captures all have a uniform chain and an alternating opposite phase.
In the active phase every 00/11 start sees the same bit at its splice. -/
def UniformAlternatingBarrier (T : Mask (Pos l d m)) : Prop :=
  ∃ (r : S d) (b : Bool),
    row T r=true ∧ row T (turn r 2)=true ∧
    (∀ i : Fin m, T (.chain i)=b) ∧
    (¬TiedAt r (oppositeRow T)) ∧
    (∃ j, Same j r ∧ row T j=false ∧ row T (turn j 2)=false) ∧
    ∀ j, Same j r → row T j=row T (turn j 2) → oppositeRow T j=b

theorem eleven_descent_or_uniform_barrier (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (empty : ∀ x : L l, T (.long x)=false)
    (E : ∃ x : S d, row T x=true ∧ row T (turn x 2)=true) :
    UniformAlternatingBarrier T ∨
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧
      BackStep P T X ∧ ∀ cap, canonicalPotential T+1≤cap →
        CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  by_cases safe : SafeCapture T m0
  · obtain ⟨X,B,XC,XL,N⟩ := safe_capture_descent P idPerm pivot1 q2 D4 hd m0 T C empty safe
    exact Or.inr ⟨X,XC,XL,N,B.1,fun cap H R => B.2 cap (by omega) R⟩
  by_cases changed : ∃ j : S d, row T j=true ∧ row T (turn j 2)=true ∧ oppositeRow T j≠tailBit T m0
  · obtain ⟨j,J0,J2,J⟩ := changed
    exact Or.inr (changed_splice_eleven_descent P idPerm pivot1 q2 D4 hd m0 T C empty j J0 J2 J)
  obtain ⟨r,R0,R2⟩ := E
  let b := tailBit T m0
  have old : oppositeRow T r=b := Classical.byContradiction (fun H => changed ⟨r,R0,R2,H⟩)
  have alt : ¬TiedAt r (oppositeRow T) := by
    have equation : put (oppositeRow T) r b=oppositeRow T := by
      funext z
      by_cases E : z=r <;> simp [put,E,old]
    rw [←equation]
    exact failed_capture_opposite_alternates T m0 safe r ⟨R0,R2⟩
  have zeros : ∃ j, Same j r ∧ row T j=false ∧ row T (turn j 2)=false := by
    by_contra! N
    have no (j : S d) (J : Same j r) (Z : row T j=false) : row T (turn j 2)=true :=
      Bool.eq_true_of_not_eq_false (N j J Z)
    exact safe (safe_capture_of_no00 D4 (by omega) T m0 r no ⟨r,rfl,R0,R2⟩)
  by_cases breakable : ∃ j : S d, Same j r ∧ row T j=false ∧ row T (turn j 2)=false ∧
      ∃ i : Fin m, T (.chain i)≠oppositeRow T j
  · obtain ⟨j,J,J0,J2,i,I⟩ := breakable
    obtain ⟨X,B,XC,XL,N⟩ := alter_splice_then_capture P idPerm pivot1 q2 D4 hd m0 T C empty r j J R0 R2 J0 J2 alt i I
    exact Or.inr ⟨X,XC,XL,N,B.1,fun cap H R => B.2 cap (by omega) R⟩
  · obtain ⟨j,J,J0,J2⟩ := zeros
    have chain (i : Fin m) : T (.chain i)=oppositeRow T j :=
      Classical.byContradiction (fun E => breakable ⟨j,J,J0,J2,i,E⟩)
    have choose (x : S d) (X : Same x r) (Q : row T x=row T (turn x 2)) :
        oppositeRow T x=b := by
      cases X0 : row T x with
      | false =>
        have XX : T (.chain ⟨m-1,by omega⟩)=oppositeRow T x :=
          Classical.byContradiction (fun H => breakable ⟨x,X,X0,Q.symm.trans X0,_,H⟩)
        exact XX.symm
      | true =>
        exact Classical.byContradiction (fun H => changed ⟨x,X0,Q.symm.trans X0,H⟩)
    refine Or.inl ⟨r,b,R0,R2,fun i => (chain i).trans ?_,alt,⟨j,J,J0,J2⟩,choose⟩
    exact choose j J (J0.trans J2.symm)


private def R1 (T : Mask (Pos 1 d m)) (a b : Bool) : Prop :=
  T (.long (0:L 1))=a ∧ T (.long (1:L 1))=b

private theorem r1_allzero (T : Mask (Pos 1 d m)) (R : R1 T false false) :
    ∀ x : L 1, T (.long x)=false := by
  intro x
  fin_cases x
  · exact R.1
  · exact R.2

private theorem r1_swap (T : Mask (Pos 1 d m)) (j : S d) (b : Bool) :
    R1 (swapInverse T (0:L 1) j false b) (row T j) false ∧
    R1 (swapInverse T (1:L 1) j false b) false (row T j) := by
  unfold R1
  have E : turn (0:L 1) 1=1 := by decide
  have F : turn (1:L 1) 1=0 := by decide
  simp [swapInverse,row,E,F]

private theorem row_special (T : Mask (Pos l d m)) (h : L l) (a : S d) (b : Bool)
    (D4 : 4∣d+1) :
    row (swapInverse T h a false b) a=T (.long (turn h 1)) ∧
    row (swapInverse T h a false b) (turn a 2)=b := by
  have H : turn a 2≠a := fun E => alternating_tag D4 a (by rw [E])
  simp [row,swapInverse,H]

private theorem row_ident (T : Mask (Pos l d m)) (h : L l) (j z : S d) (b : Bool)
    (A : z≠j) (B : z≠turn j 2) (C : z≠turn j 1) :
    row (swapInverse T h j false b) z=row T z := by
  simp [row,swapInverse,A,B,C]

/-- The uniform alternating barrier can be escaped with one unit of
temporary potential. The all-zero chain uses two conservative transfers
through the same odd 00 window; the all-one chain uses a shorter route. -/
theorem uniform_alternating_window_descent (P : Spec 1 d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q 1 d=2) (D4 : 4∣d+1) (hd : 3*q 1 d≤d+1)
    (m0 : 0<m) (T : Mask (Pos 1 d m)) (TC : CoreOnly T)
    (empty : ∀ x : L 1, T (.long x)=false)
    (b : Bool) (full : ∀ i : Fin m, T (.chain i)=b)
    (u0 : row T (atS d 0)=false) (u1 : row T (atS d 1)=b) (u2 : row T (atS d 2)=false)
    (u4 : row T (atS d 4)=true) (u5 : row T (atS d 5)=b)
    (prev : row T (atS d (d-1))=true) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧
      BackStep P T X ∧ ∀ cap, canonicalPotential T+1≤cap →
        CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  have ev := (show (2:Nat)∣4 by decide).trans D4
  have evn := Nat.mod_eq_zero_of_dvd ev
  have D8 : 8≤d+1 := by obtain ⟨a,A⟩ := D4; omega
  have ne (u v : Nat) (U : u<d+1) (V : v<d+1) (I : u≠v) : atS d u≠atS d v := by
    intro E
    have W := congrArg Fin.val E
    rw [at_val_small _ U,at_val_small _ V] at W
    exact I W
  have sh (n k : Nat) : turn (atS d n) k=atS d (n+k) := turn_add _ _ _
  have par (q' : L 1) (n : Nat) (N : n<d+1) (Q : q'.val=n%2) :
      q'.val≡(atS d n).val [MOD q 1 d] := by
    rw [q2,at_val_small _ N,Q]; exact Nat.mod_mod _ _
  have E0 : turn (0:L 1) 1=1 := by decide
  have E1 : turn (1:L 1) 1=0 := by decide
  let A := swapInverse T (0:L 1) (atS d 0) false true
  let B := swapInverse A (0:L 1) (atS d 2) false false
  have Al : ∀ x : L 1, A (.long x)=false := zero_long_light T _ _ empty u0
  have Ac (x : Fin m) : A (.chain x)=b := by
    by_cases J : x.val=0
    · simp only [A,swapInverse,J,dif_pos,sh]; exact u1
    · simp [A,swapInverse,J,full]
  have A0 : row A (atS d 0)=false := (row_special T _ _ _ D4).1.trans (empty _)
  have A2 : row A (atS d 2)=true := by
    have K := (row_special T (0:L 1) (atS d 0) true D4).2
    rwa [sh] at K
  have A4 : row A (atS d 4)=true := by
    dsimp only [A]
    rw [row_ident _ _ _ _ _ (ne 4 0 (by omega) (by omega) (by decide))
      (by rw [sh]; exact ne 4 2 (by omega) (by omega) (by decide))
      (by rw [sh]; exact ne 4 1 (by omega) (by omega) (by decide))]
    exact u4
  have A5 : row A (atS d 5)=b := by
    dsimp only [A]
    rw [row_ident _ _ _ _ _ (ne 5 0 (by omega) (by omega) (by decide))
      (by rw [sh]; exact ne 5 2 (by omega) (by omega) (by decide))
      (by rw [sh]; exact ne 5 1 (by omega) (by omega) (by decide))]
    exact u5
  have r1 := swapInverse_actual P idPerm pivot1 q2 hd T TC (0:L 1) (atS d 0)
    (par _ _ (by omega) rfl) (empty _) (by rw [sh]; exact u0.trans u2.symm) false true
  have r2 := swapInverse_actual P idPerm pivot1 q2 hd A (swapInverse_core ..)
    (0:L 1) (atS d 2) (par _ _ (by omega) rfl) (Al _)
    (by rw [sh]; exact A2.trans A4.symm) false false
  have BL : R1 B true false := by
    have w := (r1_swap A (atS d 2) false).1
    rwa [A2] at w
  have e0 : row B (atS d 0)=false := by
    dsimp only [B]
    unfold row
    rw [short_swap_at _ _ 2 0 (by omega) (by omega) false]
    exact A0
  have e2 : row B (atS d 2)=false := (row_special A _ _ _ D4).1.trans (Al _)
  have e3 : row B (atS d 3)=b := by
    dsimp only [B]
    unfold row
    rw [short_swap_at _ _ 2 3 (by omega) (by omega) false]
    simpa [m0] using Ac ⟨m-1,by omega⟩
  have e5 : row B (atS d 5)=b := by
    dsimp only [B]
    unfold row
    rw [short_swap_at _ _ 2 5 (by omega) (by omega) false]
    exact A5
  have preservePrev (U : Mask (Pos 1 d m)) (k : Nat) (h : L 1) (c : Bool)
      (D : k+2<d-1) :
      row (swapInverse U h (atS d k) false c) (atS d (d-1))=row U (atS d (d-1)) := by
    unfold row
    rw [short_swap_at _ _ k _ (by omega) (by omega) c]
    simp [show d-1≠k by omega,show d-1≠k+1 by omega,show d-1≠k+2 by omega]
  have ep : row B (atS d (d-1))=true := by
    dsimp only [B]; rw [preservePrev _ 2 _ _ (by omega)]
    dsimp only [A]; rw [preservePrev _ 0 _ _ (by omega)]
    exact prev
  have W1 := r1.2
  have W2 := r2.2
  simp [empty,bitCount] at W1
  simp [Al,bitCount] at W2
  change canonicalPotential T+1=canonicalPotential A at W1
  change canonicalPotential A=canonicalPotential B at W2
  have pre (X : Mask (Pos 1 d m)) (W : CappedBackStep P B X) (XP : canonicalPotential X+1=canonicalPotential T) :
      BackStep P T X ∧ ∀ cap, canonicalPotential T+1≤cap →
        CappedCoreRun P m cap X → CappedCoreRun P m cap T :=
    ⟨BackStep.trans P (BackStep.trans P r1.1.1 r2.1.1) W.1,fun cap H Z =>
      r1.1.2 cap (by omega) (r2.1.2 cap (by omega) (W.2 cap (by omega) Z))⟩
  cases b with
  | true =>
    let Z := swapInverse B (1:L 1) (atS d 3) false false
    have R := swapInverse_actual P idPerm pivot1 q2 hd B (swapInverse_core ..)
      (1:L 1) (atS d 3) (par _ _ (by omega) rfl) BL.2 (by rw [sh]; exact e3.trans e5.symm) false false
    have ZL : R1 Z false true := by
      have E := (r1_swap B (atS d 3) false).2
      rwa [e3] at E
    have Z0 : row Z (atS d 0)=false := by
      dsimp only [Z]; unfold row
      rw [short_swap_at _ _ 3 0 (by omega) (by omega) false]; exact e0
    have Z2 : row Z (atS d 2)=false := by
      dsimp only [Z]; unfold row
      rw [short_swap_at _ _ 3 2 (by omega) (by omega) false]; exact e2
    have H : AlignedLongBoundary Z :=
      ⟨0,atS d 0,by rw [Fin.val_zero,at_val_small _ (by omega)],ZL.1,by rw [E0]; exact ZL.2,
        by change row Z (atS d 0)=row Z (turn (atS d 0) 2); rw [sh]; exact Z0.trans Z2.symm⟩
    obtain ⟨X,W,XC,XL,XP⟩ :=
      aligned_long_boundary_descent P idPerm pivot1 q2 D4 hd m0 Z (swapInverse_core ..) H
    have R3 := R.2
    rw [E1,BL.1] at R3
    simp [bitCount] at R3
    change canonicalPotential B=canonicalPotential Z+1 at R3
    have phi : canonicalPotential X+1=canonicalPotential T := by omega
    have pair := pre X ⟨BackStep.trans P R.1.1 W.1,fun c G K => R.1.2 c G (W.2 c (by omega) K)⟩ phi
    exact ⟨X,XC,XL,phi,pair.1,pair.2⟩
  | false =>
    let C := swapInverse B (1:L 1) (atS d 3) false true
    let F := swapInverse C (1:L 1) (atS d 3) false false
    let G := swapInverse F (0:L 1) (atS d 0) false false
    let Y := swapInverse G (0:L 1) (atS d (d-1)) false false
    have r3 := swapInverse_actual P idPerm pivot1 q2 hd B (swapInverse_core ..)
      (1:L 1) (atS d 3) (par _ _ (by omega) rfl) BL.2 (by rw [sh]; exact e3.trans e5.symm) false true
    have CR : R1 C false false := by
      have H := (r1_swap B (atS d 3) true).2
      rwa [e3] at H
    have C3 : row C (atS d 3)=true := by
      have V := (row_special B (1:L 1) (atS d 3) true D4).1
      rwa [E1,BL.1] at V
    have C5 : row C (atS d 5)=true := by
      have V := (row_special B (1:L 1) (atS d 3) true D4).2
      rwa [sh] at V
    have r4 := swapInverse_actual P idPerm pivot1 q2 hd C (swapInverse_core ..)
      (1:L 1) (atS d 3) (par _ _ (by omega) rfl) CR.2 (by rw [sh]; exact C3.trans C5.symm) false false
    have FL : R1 F false true := by
      have H := (r1_swap C (atS d 3) false).2
      rwa [C3] at H
    have unaffected (U : Mask (Pos 1 d m)) (j n : Nat) (h : L 1) (c : Bool)
        (J : j+2<d+1) (N : n<d+1) (a : n≠j) (b : n≠j+1) (c' : n≠j+2) :
        row (swapInverse U h (atS d j) false c) (atS d n)=row U (atS d n) := by
      unfold row
      rw [short_swap_at _ _ _ _ J N]
      simp [a,b,c']
    have F0 : row F (atS d 0)=false := by
      dsimp only [F]
      rw [unaffected _ 3 0 _ _ (by omega) (by omega) (by decide) (by decide) (by decide)]
      dsimp only [C]
      rw [unaffected _ 3 0 _ _ (by omega) (by omega) (by decide) (by decide) (by decide)]
      exact e0
    have F2 : row F (atS d 2)=false := by
      dsimp only [F]
      rw [unaffected _ 3 2 _ _ (by omega) (by omega) (by decide) (by decide) (by decide)]
      dsimp only [C]
      rw [unaffected _ 3 2 _ _ (by omega) (by omega) (by decide) (by decide) (by decide)]
      exact e2
    have F3 : row F (atS d 3)=false := by
      have V := (row_special C (1:L 1) (atS d 3) false D4).1
      rwa [E1,CR.1] at V
    have F5 : row F (atS d 5)=false := by
      have V := (row_special C (1:L 1) (atS d 3) false D4).2
      rwa [sh] at V
    have r5 := swapInverse_actual P idPerm pivot1 q2 hd F (swapInverse_core ..)
      (0:L 1) (atS d 0) (par _ _ (by omega) rfl) FL.1 (by rw [sh]; exact F0.trans F2.symm) false false
    have GL : R1 G false false := by
      have H := (r1_swap F (atS d 0) false).1
      rwa [F0] at H
    have G0 : row G (atS d 0)=true := by
      have V := (row_special F (0:L 1) (atS d 0) false D4).1
      rwa [E0,FL.2] at V
    have Gp : row G (atS d (d-1))=true := by
      dsimp only [G]; rw [preservePrev _ 0 _ _ (by omega)]
      dsimp only [F]; rw [preservePrev _ 3 _ _ (by omega)]
      dsimp only [C]; rw [preservePrev _ 3 _ _ (by omega)]
      exact ep
    have done6 : turn (atS d (d-1)) 2=atS d 0 := by
      unfold atS
      rw [turn_add,show d-1+2=d+1 by omega,turn_period,CoprimeThree.turn_zero]
    have j6 : turn (atS d (d-1)) 1=atS d d := by rw [sh,show d-1+1=d by omega]
    have R6 := swapInverse_actual P idPerm pivot1 q2 hd G (swapInverse_core ..)
      (0:L 1) (atS d (d-1)) (par _ _ (by omega) (by change 0=(d-1)%2; omega)) GL.1
      (by rw [done6]; exact Gp.trans G0.symm) false false
    have YL : R1 Y true false := by
      have E := (r1_swap G (atS d (d-1)) false).1
      rwa [Gp] at E
    have Yeq (n : Nat) (N : 3≤n ∧ n≤5) : row Y (atS d n)=row F (atS d n) := by
      dsimp only [Y]
      rw [row_ident _ _ _ _ _ (ne _ _ (by omega) (by omega) (by omega))
        (by rw [done6]; exact ne _ _ (by omega) (by omega) (by omega))
        (by rw [j6]; exact ne _ _ (by omega) (by omega) (by omega))]
      exact unaffected _ 0 n _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have H : AlignedLongBoundary Y :=
      ⟨1,atS d 3,by rw [at_val_small _ (by omega)]; decide,YL.2,by rw [E1]; exact YL.1,by
        change row Y (atS d 3)=row Y (turn (atS d 3) 2)
        rw [sh,Yeq 3 (by omega),Yeq 5 (by omega),F3,F5]⟩
    obtain ⟨X,W,XC,XL,XP⟩ :=
      aligned_long_boundary_descent P idPerm pivot1 q2 D4 hd m0 Y (swapInverse_core ..) H
    have w3 := r3.2
    have w4 := r4.2
    have w5 := r5.2
    have w6 := R6.2
    rw [E1,BL.1] at w3
    rw [E1,CR.1] at w4
    rw [E0,FL.2] at w5
    rw [E0,GL.2] at w6
    simp [bitCount] at w3 w4 w5 w6
    change canonicalPotential B=canonicalPotential C at w3
    change canonicalPotential C=canonicalPotential F at w4
    change canonicalPotential F=canonicalPotential G+1 at w5
    change canonicalPotential G=canonicalPotential Y at w6
    have phi : canonicalPotential X+1=canonicalPotential T := by omega
    have path : CappedBackStep P B X :=
      ⟨BackStep.trans P (BackStep.trans P (BackStep.trans P (BackStep.trans P r3.1.1 r4.1.1) r5.1.1) R6.1.1) W.1,
        fun cap H R => r3.1.2 cap H (r4.1.2 cap (by omega) (r5.1.2 cap (by omega)
          (R6.1.2 cap (by omega) (W.2 cap (by omega) R))))⟩
    have E := pre X path phi
    exact ⟨X,XC,XL,phi,E.1,E.2⟩


theorem uniform_alternating_barrier_descent (P : Spec 1 d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q 1 d=2) (D4 : 4∣d+1) (hd : 3*q 1 d≤d+1)
    (m0 : 0<m) (T : Mask (Pos 1 d m)) (C : CoreOnly T)
    (empty : ∀ x : L 1, T (.long x)=false) (H : UniformAlternatingBarrier T) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧
      BackStep P T X ∧ ∀ cap, canonicalPotential T+1≤cap →
        CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  obtain ⟨r,b,_,_,chain,alt,⟨j,J,J0,J2⟩,tie⟩ := H
  have ev := (show (2:Nat)∣4 by decide).trans D4
  let U := rotated T j.val
  have rank : canonicalPotential U=canonicalPotential T := canonical_rotation_conserves T j.val
  have ps : oppositeRow T j=b := tie _ J (J0.trans J2.symm)
  have no (x : S d) (X : Same x r) : oppositeRow T (turn x 2)= !oppositeRow T x := by
    have E : oppositeRow T x≠oppositeRow T (turn x 2) := fun K => alt ⟨x,X,K⟩
    cases A : oppositeRow T x <;> cases B : oppositeRow T (turn x 2) <;> simp_all
  have phase : Same (turn j 2) r := (same_step j ev).trans J
  have A4 : row T (turn (turn j 2) 2)=true := by
    apply Bool.eq_true_of_not_eq_false
    intro A
    have F := tie _ phase (J2.trans A.symm)
    have N := no j J
    rw [ps,F] at N
    cases b <;> contradiction
  have B4 : oppositeRow T (turn (turn j 2) 2)=b := by
    rw [no _ phase,no j J,ps,Bool.not_not]
  let p := turn j (d-1)
  have p2 : turn p 2=j := by
    rw [show p=turn j (d-1) from rfl,turn_add,show d-1+2=d+1 by omega,turn_period]
  have pp : Same p r := (same_step p ev).symm.trans (p2.symm ▸ J)
  have Prev : row T p=true := by
    apply Bool.eq_true_of_not_eq_false
    intro K
    have N := no p pp
    have E := tie p pp (by rw [p2,K,J0])
    rw [p2,ps,E] at N
    cases b <;> contradiction
  have u0 : row U (atS d 0)=false := by rw [row_at_rot,CoprimeThree.turn_zero]; exact J0
  have u1 : row U (atS d 1)=b := by rw [row_at_rot]; exact ps
  have u2 : row U (atS d 2)=false := by rw [row_at_rot]; exact J2
  have u4 : row U (atS d 4)=true := by rw [row_at_rot]; simpa [turn_add] using A4
  have u5 : row U (atS d 5)=b := by rw [row_at_rot]; simpa [row,oppositeRow,turn_add] using B4
  have uP : row U (atS d (d-1))=true := by rw [row_at_rot]; exact Prev
  obtain ⟨X,XC,XL,W,B,G⟩ :=
    uniform_alternating_window_descent P idPerm pivot1 q2 D4 hd m0 U C (fun _ => empty _)
      b chain u0 u1 u2 u4 u5 uP
  have E := CappedBackStep.unrotate P T C j.val
  exact ⟨X,XC,XL,W.trans rank,BackStep.trans P E.1 B,fun c H R => E.2 c (by omega) (G c (by omega) R)⟩

/-- A pure-short 11 at long length two admits a true descent with at most
one unit of temporary rise. No spare long position is assumed. -/
theorem length_two_eleven_descent (P : Spec 1 d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q 1 d=2) (D4 : 4∣d+1) (hd : 3*q 1 d≤d+1)
    (m0 : 0<m) (T : Mask (Pos 1 d m)) (C : CoreOnly T)
    (empty : ∀ x : L 1, T (.long x)=false)
    (E : ∃ x : S d, row T x=true ∧ row T (turn x 2)=true) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧
      BackStep P T X ∧ ∀ cap, canonicalPotential T+1≤cap →
        CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  rcases eleven_descent_or_uniform_barrier P idPerm pivot1 q2 D4 hd m0 T C empty E with H|R
  · exact uniform_alternating_barrier_descent P idPerm pivot1 q2 D4 hd m0 T C empty H
  · exact R

end ReversalFormal.GeneralGates
