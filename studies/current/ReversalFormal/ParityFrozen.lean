import ReversalFormal.ParitySmall

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_period)
open ReversalFormal.TopBand (bitCount)

theorem parity_full_chain_singleton_window_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m) (LL : 4≤l+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (empty : ∀ x : L l, T (.long x)=false)
    (full : ∀ x : Fin m, T (.chain x)=true)
    (m1 : row T (atS d d)=false) (v0 : row T 0=true) (v1 : row T (atS d 1)=false)
    (v3 : row T (atS d 3)=true) (v5 : row T (atS d 5)=false) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧
      BackStep P T X ∧ ∀ cap, canonicalPotential T+1≤cap →
        CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have D : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  have hl : 0<l := by
    by_contra! E
    have Z : l=0 := by omega
    subst l
    simp at evL
  have hg : 6≤d+1 := by omega
  let h : L l := turn 0 1
  let j := atS d d
  let a := atS d 1
  have jd : j.val=d := by simpa [j,atS,turn,Nat.mod_eq_of_lt (show d<d+1 by omega)]
  have one : a.val=1 := by simp [a,atS,turn,Nat.mod_eq_of_lt (show 1<d+1 by omega)]
  have j1 : turn j 1=0 := by unfold j atS; rw [turn_add,turn_period]
  have j2 : turn j 2=a := by
    rw [show (2:Nat)=1+1 by decide,←turn_add,j1]
    rfl
  have va (n : Nat) (N : n<d+1) : (atS d n).val=n := by
    simp [atS,turn,Nat.mod_eq_of_lt N]
  have sep {n : Nat} (x y : Fin (n+1)) (H : x.val≠y.val) : x≠y := fun E => H (congrArg Fin.val E)
  have sh (u v : Nat) : turn (atS d u) v=atS d (u+v) := turn_add _ _ _
  have h1 : h.val=1 := by simp [h,turn,Nat.mod_eq_of_lt (show 1<l+1 by omega)]
  have lmod := Nat.mod_eq_zero_of_dvd evL
  have dmod := Nat.mod_eq_zero_of_dvd D
  have phase1 : h.val≡j.val [MOD q l d] := by rw [q2,h1,jd]; change 1%2=d%2; omega
  have phase2 : h.val≡a.val [MOD q l d] := by rw [h1,one]
  let A := swapInverse T h j false true
  have Al (u : L l) : A (.long u)=false := by
    dsimp only [A]
    by_cases E : turn u 1=h <;> by_cases F : turn u 1=turn h 1 <;>
      simp [swapInverse,E,F,empty,show T (.short j)=false from m1]
  have Ac (u : Fin m) : A (.chain u)=true := by
    dsimp only [A]
    by_cases E : u.val=0 <;> simp [swapInverse,E,j1,full,show T (.short 0)=true from v0]
  have Ar (x : S d) : row A x=if x=a then true else row T x := by
    dsimp only [A]
    unfold row
    rw [swapInverse,j1,j2]
    have dA : a≠j := sep _ _ (by omega)
    by_cases E : x=j
    · rw [E,if_pos rfl,if_neg dA.symm,empty]
      exact m1.symm
    by_cases F : x=a
    · rw [if_neg E,if_pos F,if_pos F]
    · rw [if_neg E,if_neg F,if_neg F]
      by_cases G : x=0
      · rw [G,if_pos rfl,dif_pos m0,full]
        exact v0.symm
      · rw [if_neg G]
  have A1 : row A a=true := by rw [Ar,if_pos rfl]
  have A3 : row A (turn a 2)=true := by
    rw [sh,Ar,if_neg (sep _ _ (by rw [va _ (by omega),one]; decide))]
    exact v3
  have r1 := realize_zero_rows P pivot1 q2 hd T C h j phase1 (empty _) (fun x _ => empty x)
    m1 (by rw [j2]; exact v1) true
  obtain ⟨B,z,r2,BC,w2,zp,Bl,Br,_⟩ := realize_capture_eleven P odd pivot1 q2 hd A
    (swapInverse_core ..) h a phase2 Al A1 A3
  have B0 : row B 0=true := by
    rw [Br]
    unfold row
    rw [swapInverse,if_neg (sep _ _ (by rw [Fin.val_zero,one]; decide)),
      sh,if_neg (sep _ _ (by rw [Fin.val_zero,va _ (by omega)]; decide)),
      sh,if_neg (sep _ _ (by rw [Fin.val_zero,va _ (by omega)]; decide))]
    change row A 0=true
    rw [Ar,if_neg (sep _ _ (by rw [Fin.val_zero,one]; decide))]
    exact v0
  have B2 : row B (turn 0 2)=true := by
    change row B (atS d 2)=true
    rw [Br]
    unfold row
    rw [swapInverse,if_neg (sep _ _ (by rw [va _ (by omega),one]; decide)),
      sh,if_neg (sep _ _ (by rw [va _ (by omega),va _ (by omega)]; decide)),
      sh,if_pos rfl,dif_pos m0,Ac]
  have B3z : row B (atS d 3)=false := by
    rw [Br]
    unfold row
    rw [swapInverse,if_neg (sep _ _ (by rw [va _ (by omega),one]; decide)),sh,if_pos rfl]
  have B5z : row B (atS d 5)=false := by
    rw [Br]
    unfold row
    rw [swapInverse,if_neg (sep _ _ (by rw [va _ (by omega),one]; decide)),
      sh,if_neg (sep _ _ (by rw [va _ (by omega),va _ (by omega)]; decide)),
      sh,if_neg (sep _ _ (by rw [va _ (by omega),va _ (by omega)]; decide))]
    change row A (atS d 5)=false
    rw [Ar,if_neg (sep _ _ (by rw [va _ (by omega),one]; decide))]
    exact v5
  let H := prevLong z
  have H1 : turn H 1=z := prevLong_step z
  have Z0 : B (.long H)=false := by
    rw [Bl]
    have HH : H≠z := fun E => boundary_points_ne hl z (by simpa only [E] using H1)
    simp [HH]
  have Z1 : B (.long (turn H 1))=true := by rw [H1,Bl]; simp
  have pp : H.val≡(0:S d).val [MOD q l d] := by
    rw [q2]
    change H.val%2=0
    have J := mod_turn H 1 evL
    rw [H1,zp,one] at J
    omega
  obtain ⟨k,K,lh,sj⟩ := (phase_iff H (0:S d)).1 pp
  have KK : k≤Nat.lcm (l+1) (d+1) := by omega
  let Z := twistedInverse P B k H 0 false false
  obtain ⟨r3,w3⟩ := twistedInverse_actual P pivot1 q2 hd B BC H 0 k KK lh sj Z0
    (B0.trans B2.symm) false false
  have ss (x : S d) (x0 : x≠0) (x2 : x≠atS d 2) (x1 : x≠atS d 1) : row Z x=row B x := by
    change (swapInverse B H (0:S d) false false) (.short x)=B (.short x)
    rw [swapInverse,if_neg x0,if_neg (show x≠turn (0:S d) 2 from x2),if_neg (show x≠turn (0:S d) 1 from x1)]
  have z3 : row Z (atS d 3)=false := by
    rw [ss _ (sep _ _ (by rw [va _ (by omega),Fin.val_zero]; decide))
      (sep _ _ (by rw [va _ (by omega),va _ (by omega)]; decide))
      (sep _ _ (by rw [va _ (by omega),one]; decide))]
    exact B3z
  have z5 : row Z (atS d 5)=false := by
    rw [ss _ (sep _ _ (by rw [va _ (by omega),Fin.val_zero]; decide))
      (sep _ _ (by rw [va _ (by omega),va _ (by omega)]; decide))
      (sep _ _ (by rw [va _ (by omega),one]; decide))]
    exact B5z
  let x := prevLong H
  let y := (longPullEquiv P k).symm (turn H 1)
  have hx : Z (.long x)=false := by
    change twistedInverse P B k H 0 false false (.long x)=false
    exact twist_free_hole P B H 0 k KK lh false
  have hy : Z (.long y)=true := by
    change twistedInverse P B k H 0 false false (.long y)=true
    rw [twisted_long_formula,show longPullEquiv P k y=turn H 1 from (longPullEquiv P k).apply_symm_apply _,
      if_neg (boundary_points_ne hl H),if_pos rfl,B0]
  have xp : x.val%2=(atS d 3).val%2 := by
    have J := mod_turn (prevLong H) 1 evL
    rw [prevLong_step] at J
    change (prevLong H).val%2=(atS d 3).val%2
    rw [va _ (by omega)]
    rw [q2] at pp
    change H.val%2=0%2 at pp
    omega
  have LZ : HasLocalPhase Z := short_tie_at Z q2 x (atS d 3) xp hx (by rw [sh]; exact z3.trans z5.symm)
  obtain ⟨X,Xc,Xl,N,R,F⟩ := odd_pivot_nonempty_descent P odd pivot1 q2 D4 hd m0
    Z ⟨rfl,rfl⟩ LZ ⟨y,hy⟩
  have w1 := r1.2
  simp [empty,bitCount] at w1
  simp [Z1,bitCount] at w3
  change canonicalPotential T+1=canonicalPotential A at w1
  change canonicalPotential B=canonicalPotential Z+1 at w3
  refine ⟨X,Xc,Xl,by omega,BackStep.trans P
    (BackStep.trans P (BackStep.trans P r1.1.1 r2.1) r3.1) R,?_⟩
  intro cap V Y
  exact r1.1.2 cap (by omega) (r2.2 cap (by omega) (r3.2 cap (by omega) (F cap (by omega) Y)))


/-- A full-chain frozen plateau opposite the empty-chain dimer plateau.
The hypotheses say that there is no short 11 tie, and that every available
00 gate would read a 1 at its splice. -/
theorem parity_full_chain_frozen_plateau_descent (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m) (LL : 4≤l+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (empty : ∀ x : L l, T (.long x)=false)
    (full : ∀ x : Fin m, T (.chain x)=true) (loc : HasLocalPhase T)
    (no11 : ∀ x : S d, row T x=true → row T (turn x 2)=false)
    (freeze : ∀ x : S d, row T x=false → row T (turn x 2)=false → row T (turn x 1)=true) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧
      BackStep P T X ∧ ∀ cap, canonicalPotential T+1≤cap →
        CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  obtain ⟨h,j,_,_,E⟩ := find_tie_at T q2 loc
  have h0 : row T j=false := by
    apply Bool.eq_false_iff.2
    intro H
    rw [no11 j H,H] at E
    contradiction
  have h2 : row T (turn j 2)=false := E.symm.trans h0
  have h1 := freeze j h0 h2
  have h3 := no11 _ h1
  have h4 : row T (turn j 4)=true := by
    apply Bool.eq_true_of_not_eq_false
    intro F
    have H : row T (turn (turn j 2) 2)=false := by rw [turn_add]; exact F
    have G := freeze (turn j 2) h2 H
    rw [turn_add] at G
    rw [turn_add] at h3
    rw [h3] at G
    contradiction
  have h6 := no11 _ h4
  let k := j.val+1
  let U := rotated T k
  have index (n : Nat) : row U (atS d n)=row T (turn j (1+n)) := by
    change row T (turn (turn (0:S d) n) (j.val+1))=_
    rw [←turn_add,turn_plus_comm (0:S d) n j.val,CoprimeThree.turn_start,turn_add,show n+1=1+n by omega]
  have v0 : row U 0=true := by
    have H := index 0
    simpa [atS,h1] using H
  have v1 : row U (atS d 1)=false := by rw [index]; exact h2
  have v3 : row U (atS d 3)=true := by rw [index]; exact h4
  have v5 : row U (atS d 5)=false := by rw [index]; simpa [turn_add] using h6
  have vm : row U (atS d d)=false := by rw [index,Nat.add_comm,turn_period]; exact h0
  have rank : canonicalPotential U=canonicalPotential T := canonical_rotation_conserves T k
  obtain ⟨X,Xc,L,N,B,W⟩ :=
    parity_full_chain_singleton_window_descent P odd pivot1 q2 D4 hd m0 LL U C (fun _ => empty _)
      (fun _ => full _) vm v0 v1 v3 v5
  have K := CappedBackStep.unrotate P T C k
  exact ⟨X,Xc,L,N.trans rank,BackStep.trans P K.1 B,
    fun cap H G => K.2 cap (by omega) (W cap (by omega) G)⟩



end ReversalFormal.GeneralGates
