import ReversalFormal.ParityEmptyShuttle
import ReversalFormal.OddPivotBasic

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_zero turn_period single)
open ReversalFormal.TopBand (bitCount)

theorem realize_zero_rows (P : Spec l d)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d)
    (par : h.val≡j.val [MOD q l d]) (h0 : T (.long h)=false)
    (outside : ∀ x : L l, x≠turn h 1 → T (.long x)=false)
    (j0 : row T j=false) (j2 : row T (turn j 2)=false) (b : Bool) :
    let Y := swapInverse T h j false b
    CappedBackStep P T Y ∧
      canonicalPotential T+bitCount b=canonicalPotential Y+bitCount (T (.long (turn h 1))) := by
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 par
  have B := twistedInverse_actual P pivot1 q2 hd T C h j k (by omega) lh sj h0 (j0.trans j2.symm) false b
  have E : twistedInverse P T k h j false b=swapInverse T h j false b := by
    funext x
    cases x with
    | long x =>
      rw [twisted_long_formula]
      change (if longPullEquiv P k x=h then false else if longPullEquiv P k x=turn h 1 then row T j else
        T (.long (longPullEquiv P k x)))=
        (if turn x 1=h then false else if turn x 1=turn h 1 then row T j else T (.long (turn x 1)))
      by_cases A : longPullEquiv P k x=turn h 1 <;> by_cases D : turn x 1=turn h 1 <;> simp [A,D,j0,outside]
    | short | chain | finish | dead => rfl
  simpa only [E,bitCount,show 2*(if false=true then 1 else 0)=0 by decide,Nat.add_zero] using B

theorem realize_capture_eleven (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d)
    (par : h.val≡j.val [MOD q l d]) (empty : ∀ x : L l, T (.long x)=false)
    (j1 : row T j=true) (j2 : row T (turn j 2)=true) :
    ∃ (Y : Mask (Pos l d m)) (z : L l), CappedBackStep P T Y ∧ CoreOnly Y ∧
      canonicalPotential Y=canonicalPotential T ∧ z.val%2=j.val%2 ∧
      (∀ x : L l, Y (.long x)=decide (x=z)) ∧
      (∀ x : S d, row Y x=row (swapInverse T h j false false) x) ∧
      (∀ x : Fin m, Y (.chain x)=swapInverse T h j false false (.chain x)) := by
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 par
  have K' : k≤Nat.lcm (l+1) (d+1) := by omega
  let Y := twistedInverse P T k h j false false
  obtain ⟨A,E⟩ := twistedInverse_actual P pivot1 q2 hd T C h j k K' lh sj (empty h)
    (j1.trans j2.symm) false false
  have EY : canonicalPotential Y=canonicalPotential T := by simpa [empty,bitCount] using E.symm
  let z := capturedLong P k
  have zpul : longPullEquiv P k z=turn h 1 := pull_at_capture P pivot1 h k K' lh
  have lone (x : L l) : Y (.long x)=decide (x=z) := by
    change twistedInverse P T k h j false false (.long x)=decide (x=z)
    rw [twisted_long_formula]
    have Z : longPullEquiv P k x=turn h 1 ↔ x=z := by
      rw [show turn h 1=longPullEquiv P k z from zpul.symm]
      exact (longPullEquiv P k).injective.eq_iff
    by_cases v : longPullEquiv P k x=turn h 1
    · have n : longPullEquiv P k x≠h := by
        rw [v]
        have hL : 0<l := by
          have EV : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
          obtain ⟨u,U⟩ := EV
          omega
        exact boundary_points_ne hL h
      rw [if_neg n,if_pos v,j1,Z.1 v]
      simp
    · have N : x≠z := fun W => v (Z.2 W)
      simp [v,N,empty]
  have zp : z.val%2=j.val%2 := (capturedLong_phase P odd q2 h k lh).trans (by
    rw [q2] at par
    exact par)
  exact ⟨Y,z,A,⟨rfl,rfl⟩,EY,zp,lone,fun _ => rfl,fun _ => rfl⟩

private theorem atS_val (n : Nat) (N : n<d+1) : (atS d n).val=n := by
  simp [atS,turn,Nat.mod_eq_of_lt N]

theorem parity_pair02_capped (P : Spec l d)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (cap : Nat) (B : 2≤cap) :
    CappedCoreRun P m cap (shortTwo 0 (atS d 2)) := by
  let X : Mask (Pos l d m) := CoprimeThree.single (.long (P.perm.toFun P.pivot))
  have Z := CappedCoreRun.single (P:=P) (m:=m) B
  obtain ⟨k,K⟩ := shift_to (P.perm.toFun P.pivot) 0
  have E : rotated (CoprimeThree.single (.long (0:L l))) k=X := by
    funext x
    cases x with
    | long z =>
      have J : turn z k=0 ↔ z=P.perm.toFun P.pivot :=
        ⟨fun H => turn_inj k (H.trans K.symm),fun H => H.symm ▸ K⟩
      simp [X,rotated,coreTurn,CoprimeThree.single,J]
    | short | chain | finish | dead => rfl
  have H : CappedCoreRun P m cap X := E ▸ Z.spin k
  have G : back P X=shortTwo 0 (atS d 2) := by
    funext x
    cases x with
    | long z =>
      by_cases z0 : z=0 <;> by_cases zp : z=P.pivot <;>
        simp [back,gate,X,CoprimeThree.single,z0,zp,shortTwo,show ∀ z : L l, P.perm.toFun z=P.perm.toFun P.pivot ↔ z=P.pivot from
          fun z => ⟨fun E => by simpa only [P.perm.left_inv] using congrArg P.perm.invFun E,congrArg P.perm.toFun⟩,P.pivot_ne_zero]
    | short z =>
      have Dp : dup l d=(atS d 2 : S d) := by
        change turn 0 (q l d)=turn 0 2
        rw [q2]
      by_cases Z : z=0 ∨ z=dup l d
      · have Z' : z=0 ∨ z=atS d 2 := Dp ▸ Z
        simp [back,gate,X,CoprimeThree.single,Z,Z',shortTwo]
      · have Z' : ¬(z=0 ∨ z=atS d 2) := Dp ▸ Z
        by_cases S : z=splice l d
        · change X (gate P (.short z))=decide (Pos.short (l:=l) (m:=m) z=Pos.short 0 ∨ Pos.short (l:=l) (m:=m) z=Pos.short (atS d 2))
          rw [gate,if_neg Z,if_pos S]
          by_cases M : 0<m <;> simp [X,CoprimeThree.single,Z',chainHead,M]
        · simp [back,gate,X,CoprimeThree.single,Z,Z',S,shortTwo]
    | chain z =>
      by_cases M : z.val+1<m <;> simp [back,gate,X,CoprimeThree.single,shortTwo,nextChain,M]
    | finish | dead => rfl
  have dn : (0:S d)≠atS d 2 := by
    intro E
    have F := congrArg Fin.val E
    simp [atS_val _ (show 2<d+1 by omega)] at F
  have G' : canonicalPotential (back P X)≤cap := by rw [G,shortTwo_potential 0 _ dn]; exact B
  exact G ▸ H.merge G'

private theorem parity_pair13_capped (P : Spec l d)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (cap : Nat) (B : 2≤cap) :
    CappedCoreRun P m cap (shortTwo (atS d 1) (atS d 3)) := by
  have X := parity_pair02_capped P q2 hd cap B (m:=m)
  have E : rotated (shortTwo (0:S d) (atS d 2) : Mask (Pos l d m)) d=
      shortTwo (atS d 1) (atS d 3) := by
    have C (a : Nat) : turn (atS d (a+1)) d=atS d a := by
      unfold atS
      rw [←turn_add,turn_add (turn 0 a),Nat.add_comm 1 d,turn_period]
    funext x
    cases x with
    | short z =>
      have A : turn z d=0 ↔ z=atS d 1 :=
        ⟨fun E => turn_inj d (E.trans (by simpa [atS] using (C 0).symm)),by
          rintro rfl; simpa [atS] using C 0⟩
      have B : turn z d=atS d 2 ↔ z=atS d 3 :=
        ⟨fun E => turn_inj d (E.trans (C 2).symm),by rintro rfl; exact C 2⟩
      simp [rotated,coreTurn,shortTwo,A,B]
    | long | chain | finish | dead => rfl
  exact E ▸ X.spin d

private theorem rotate_short_pair (a b : S d) (k : Nat) :
    rotated (shortTwo (l:=l) (m:=m) (turn a k) (turn b k)) k=shortTwo a b := by
  have e (x y : S d) : turn x k=turn y k ↔ x=y :=
    ⟨turn_inj k,congrArg (fun z => turn z k)⟩
  funext x
  cases x <;> simp [rotated,coreTurn,shortTwo,e]

private theorem rotate_short_single (a : S d) (k : Nat) :
    rotated (single (.short (turn a k)) : Mask (Pos l d m)) k=single (.short a) := by
  have e (x : S d) : turn x k=turn a k ↔ x=a :=
    ⟨turn_inj k,congrArg (fun z => turn z k)⟩
  funext x
  cases x <;> simp [rotated,coreTurn,single,e]

private theorem capped_transport_short (P : Spec l d) (a b : S d) (cap : Nat)
    (R : CappedCoreRun P m cap (single (.short a))) :
    CappedCoreRun P m cap (single (.short b)) := by
  obtain ⟨k,K⟩ := shift_to b a
  have E := rotate_short_single (l:=l) (m:=m) b k
  rw [K] at E
  exact E ▸ R.spin k

theorem parity_short_single_cap_two (P : Spec l d)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (x : S d) :
    CappedCoreRun P m 2 (single (.short x)) := by
  have D6 : 6≤d+1 := by omega
  have t : tau d=1 := by simp [tau,show d+1≠3 by omega]
  have s : splice l d=atS d 1 := by simp [splice,offset,q2,atS]
  have e (a b : Nat) (A : a<d+1) (B : b<d+1) (N : a≠b) : atS d a≠atS d b :=
    fun E => N (by have W := congrArg Fin.val E; rwa [at_val _ A,at_val _ B] at W)
  have dupEq : dup l d=atS d 2 := by simp [dup,q2,atS]
  have in3 (p : Pos l d m) : gate P p≠.short (atS d 3) := by
    have V : turn (dup l d) (tau d)=atS d 3 := by rw [dupEq,t]; exact turn_add _ _ _
    rw [←V]
    exact fun E => ((gate_short_incoming P m hd _ (basic_distinct hd).1 p).1 E).1 rfl
  have in5 (p : Pos l d m) : gate P p=.short (atS d 5) ↔ p=.short (atS d 4) := by
    have V : turn (atS d 4) (tau d)=atS d 5 := by rw [t]; exact turn_add _ _ _
    have Z : atS d 4≠0 := e 4 0 (by omega) (by omega) (by decide)
    have ND : atS d 4≠dup l d := by rw [dupEq]; exact e 4 2 (by omega) (by omega) (by decide)
    have NS : atS d 4≠splice l d := by rw [s]; exact e 4 1 (by omega) (by omega) (by decide)
    rw [←V,gate_short_incoming P m hd _ Z,shortPre,if_neg NS]
    simp [ND]
  let k := d-2
  have K3 : turn (atS d 3) k=0 := by
    unfold atS
    rw [turn_add,show 3+k=d+1 by dsimp [k]; omega,turn_period]
  have K5 : turn (atS d 5) k=atS d 2 := by
    unfold atS
    rw [turn_add,show 5+k=2+(d+1) by dsimp [k]; omega,←turn_add,turn_period]
  have fromPair := parity_pair02_capped P q2 hd 2 (by decide) (m:=m)
  have rotatedPair := rotate_short_pair (l:=l) (m:=m) (atS d 3) (atS d 5) k
  rw [K3,K5] at rotatedPair
  have R := rotatedPair ▸ fromPair.spin k
  have E : back P (shortTwo (atS d 3) (atS d 5) : Mask (Pos l d m))=single (.short (atS d 4)) := by
    funext p
    simp [back,shortTwo,single,in3,in5]
  have Q : canonicalPotential (back P (shortTwo (atS d 3) (atS d 5) : Mask (Pos l d m)))≤2 := by
    rw [E,potential_short_single]
    decide
  exact capped_transport_short P _ x 2 (E ▸ CappedCoreRun.merge R Q)

theorem parity_chain_single_cap_two (P : Spec l d)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (x : Fin m) :
    CappedCoreRun P m 2 (single (.chain x)) := by
  have hm : 0<m := Nat.zero_lt_of_lt x.isLt
  have E : back P (single (.short (turn (splice l d) (tau d))) : Mask (Pos l d m))=
      single (.chain ⟨m-1,by omega⟩) := by
    funext p
    have H := basic_distinct hd
    simp [back,single,gate_short_incoming P m hd _ H.2.2.2.1, shortPre,hm,H.2.2.2.2]
  have Q : canonicalPotential (back P (single (.short (turn (splice l d) (tau d))) : Mask (Pos l d m)))≤2 := by
    rw [E,potential_chain_single]
    decide
  have A := E ▸ CappedCoreRun.merge (parity_short_single_cap_two P q2 hd _) Q
  have B (n : Nat) (H : n<m) : CappedCoreRun P m 2 (single (.chain ⟨m-1-n,by omega⟩)) := by
    induction n with
    | zero => simpa using A
    | succ n ih =>
      let y : Fin m := ⟨m-1-n,by omega⟩
      have Y : 0<y.val := by dsimp [y]; omega
      have J : back P (single (.chain y))=single (.chain ⟨m-1-(n+1),by omega⟩) := by
        rw [back_chain P m hd y,dif_pos Y]
        congr 2
      have W : canonicalPotential (back P (single (.chain y)))≤2 := by
        rw [J,potential_chain_single]
        decide
      exact J ▸ CappedCoreRun.merge (ih (by omega)) W
  have X : (⟨m-1-(m-1-x.val),by have := x.isLt; omega⟩ : Fin m)=x :=
    Fin.ext (by have := x.isLt; simp; omega)
  have W := B (m-1-x.val) (by omega)
  rwa [X] at W



private theorem zero_long_swap (T : Mask (Pos l d m)) (h : L l) (j : S d) (b : Bool)
    (emp : ∀ x, T (.long x)=false) (hl : 0<l) (x : L l) :
    swapInverse T h j false b (.long x)=(if x=h then T (.short j) else false) := by
  by_cases X : x=h
  · subst x
    simp [swapInverse,boundary_points_ne hl h]
  · have N : turn x 1≠turn h 1 := fun E => X (turn_inj _ E)
    by_cases E : turn x 1=h <;> simp [swapInverse,E,N,X,emp]

private theorem clear_long_swap (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (emp : ∀ x, T (.long x)=decide (x=turn h 1)) (t : T (.short j)=false) (x : L l) :
    swapInverse T h j false false (.long x)=false := by
  by_cases H : turn x 1=h
  · simp [swapInverse,H]
  by_cases E : turn x 1=turn h 1
  · simp [swapInverse,H,E,t]
  · simp [swapInverse,H,E,emp]

private theorem zero_chain_swap (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (emp : ∀ x, T (.chain x)=false) (s : T (.short (turn j 1))=false) (x : Fin m) :
    swapInverse T h j false true (.chain x)=false := by
  by_cases E : x.val=0 <;> simp [swapInverse,E,s,emp]

theorem parity_single_dimer_cap_three (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1) :
    CappedCoreRun P m 3 (shortTwo (0:S d) (atS d 1)) := by
  let T : Mask (Pos l d m) := shortTwo (0:S d) (atS d 1)
  let D := d+1
  let a := atS d (D-4)
  let b := atS d (D-2)
  let c := atS d 3
  let h := turn (0:L l) l
  have hl : 0<l := by
    have E := Nat.gcd_dvd_left (l+1) (d+1)
    rw [←q,q2] at E
    by_contra! N
    have W : l=0 := by omega
    subst l
    simp at E
  have eL : (l+1)%2=0 := by
    have E := Nat.gcd_dvd_left (l+1) (d+1)
    rw [←q,q2] at E
    exact Nat.mod_eq_zero_of_dvd E
  have eD : D%2=0 := by
    have E := Nat.gcd_dvd_right (l+1) (d+1)
    rw [←q,q2] at E
    exact Nat.mod_eq_zero_of_dvd E
  have large : 6≤D := by omega
  have sa : a.val=D-4 := atS_val _ (by omega)
  have sb : b.val=D-2 := atS_val _ (by omega)
  have sc : c.val=3 := atS_val _ (by omega)
  have s1 : (atS d 1).val=1 := atS_val _ (by omega)
  have av1 : (turn a 1).val=D-3 := by
    rw [show turn a 1=atS d (D-3) by unfold a atS; rw [turn_add,show D-4+1=D-3 by omega],atS_val _ (by omega)]
  have av2 : turn a 2=b := by unfold a b atS; rw [turn_add,show D-4+2=D-2 by omega]
  have bv1 : (turn b 1).val=D-1 := by
    rw [show turn b 1=atS d (D-1) by unfold b atS; rw [turn_add,show D-2+1=D-1 by omega],atS_val _ (by omega)]
  have bv2 : turn b 2=0 := by unfold b atS; rw [turn_add,show D-2+2=D by omega,turn_period]
  have cv1 : (turn c 1).val=4 := by rw [show turn c 1=atS d 4 from turn_add _ _ _,atS_val _ (by omega)]
  have cv2 : (turn c 2).val=5 := by rw [show turn c 2=atS d 5 from turn_add _ _ _,atS_val _ (by omega)]
  have Tc : CoreOnly T := ⟨rfl,rfl⟩
  have Tlong (x : L l) : T (.long x)=false := rfl
  have Tchain (x : Fin m) : T (.chain x)=false := rfl
  have Tf (x : S d) (a : x.val≠0) (b : x.val≠1) : T (.short x)=false := by
    have N0 : x≠0 := fun E => a (congrArg Fin.val E)
    have N1 : x≠atS d 1 := fun E => b (by rw [E,s1])
    simp [T,shortTwo,N0,N1]
  have T0 : T (.short 0)=true := by simp [T,shortTwo]
  have T1 : T (.short (atS d 1))=true := by simp [T,shortTwo]
  let X := swapInverse T 0 a false true
  have Xlong (u : L l) : X (.long u)=false := by
    dsimp only [X]
    rw [zero_long_swap _ _ _ _ Tlong hl,Tf a (by omega) (by omega)]
    simp
  have Xchain (u : Fin m) : X (.chain u)=false :=
    zero_chain_swap T _ _ Tchain (Tf _ (by omega) (by omega)) u
  have Xrow (x : S d) : X (.short x)=if x=b then true else T (.short x) := by
    dsimp only [X]
    simp only [swapInverse,av2]
    by_cases E : x=a
    · subst x
      have N : a≠b := fun Q => by have W := congrArg Fin.val Q; rw [sa,sb] at W; omega
      simp [N,Tlong,Tf a (by omega) (by omega)]
    · by_cases B : x=b
      · rw [if_neg E,if_pos B,if_pos B]
      · by_cases C : x=turn a 1
        · subst x
          simp [E,B,Tchain,Tf _ (by omega : (turn a 1).val≠0) (by omega : (turn a 1).val≠1)]
        · simp [E,B,C]
  have nb : (0:S d)≠b := fun E => by have H := congrArg Fin.val E; rw [sb,Fin.val_zero] at H; omega
  have Xb : X (.short b)=true := by rw [Xrow,if_pos rfl]
  have X0 : X (.short 0)=true := by rw [Xrow,if_neg nb,T0]
  have B : (0:L l).val≡b.val [MOD q l d] := by
    rw [q2,sb]
    change 0%2=(D-2)%2
    omega
  obtain ⟨Y,z,r2,YC,u2,zp,Yl,Ys,Yc⟩ := realize_capture_eleven P odd pivot1 q2 hd X
    (swapInverse_core ..) 0 b B Xlong Xb (by rwa [bv2])
  let h := prevLong z
  have hpost : turn h 1=z := prevLong_step z
  have hne' : h≠z := fun E => boundary_points_ne hl z (by simpa only [E] using hpost)
  have Ylong (x : L l) : Y (.long x)=decide (x=turn h 1) := by rw [hpost,Yl]
  let Z := swapInverse Y h c false false
  have Xsplice : X (.short (turn b 1))=false := by
    have N : turn b 1≠b := fun E => by have H := congrArg Fin.val E; rw [sb,bv1] at H; omega
    rw [Xrow,if_neg N]
    exact Tf _ (by omega) (by omega)
  have Ychain (u : Fin m) : Y (.chain u)=false := by
    rw [Yc]
    by_cases U : u.val=0 <;> simp [swapInverse,U,Xsplice,Xchain]
  have Yrow (x : S d) : Y (.short x)=decide (x=atS d 1) := by
    change row Y x=_
    rw [Ys]
    change (swapInverse X 0 b false false) (.short x)=_
    simp only [swapInverse,bv2]
    by_cases xb : x=b
    · have N : x≠atS d 1 := fun E => by have H := congrArg Fin.val (xb.symm.trans E); rw [sb,s1] at H; omega
      rw [if_pos xb,Xlong,show decide (x=atS d 1)=false by simp [N]]
    · by_cases x0 : x=0
      · have N : x≠atS d 1 := fun E => by have H := congrArg Fin.val (x0.symm.trans E); rw [Fin.val_zero,s1] at H; omega
        rw [if_neg xb,if_pos x0,show decide (x=atS d 1)=false by simp [N]]
      · by_cases S : x=turn b 1
        · subst x
          have N : turn b 1≠atS d 1 := fun E => by have H := congrArg Fin.val E; rw [bv1,s1] at H; omega
          simp [xb,x0,N,Xsplice,Xchain]
        · simp [xb,x0,S,Xrow,T,shortTwo]
  have Yf (x : S d) (H : x.val≠1) : Y (.short x)=false := by
    rw [Yrow]
    have E : x≠atS d 1 := fun K => H (by rw [K,s1])
    simp [E]
  have Zlong (u : L l) : Z (.long u)=false := by
    apply clear_long_swap
    · simp [Ylong]
    · exact Yf c (by omega)
  have Zchain (u : Fin m) : Z (.chain u)=false := by
    have F := Yf (turn c 1) (by omega)
    by_cases U : u.val=0 <;> simp [Z,swapInverse,U,F,Ychain]
  have Zeq : Z=shortTwo (atS d 1) (atS d 3) := by
    funext x
    cases x with
    | long u => exact Zlong u
    | chain u => exact Zchain u
    | finish | dead => rfl
    | short u =>
      change Z (.short u)=decide (Pos.short (l:=l) (m:=m) u=Pos.short (atS d 1) ∨ Pos.short (l:=l) (m:=m) u=Pos.short c)
      simp only [Pos.short.injEq]
      dsimp only [Z]
      rw [swapInverse]
      by_cases E : u=c
      · simp [E,Ylong]
      · by_cases F : u=turn c 2
        · have N : u≠atS d 1 := fun E => by have W := congrArg Fin.val (F.symm.trans E); rw [cv2,s1] at W; omega
          rw [if_neg E,if_pos F]
          simp [E,N]
        · by_cases G : u=turn c 1
          · have N : u≠atS d 1 := fun E => by have W := congrArg Fin.val (G.symm.trans E); rw [cv1,s1] at W; omega
            rw [if_neg E,if_neg F,if_pos G]
            by_cases M : 0<m <;> simp [M,Yrow,Ychain,E,N]
          · simp [E,F,G,Yrow]
  have A : (0:L l).val≡a.val [MOD q l d] := by
    rw [q2,sa]
    change 0%2=(D-4)%2
    omega
  have phase3 : h.val≡c.val [MOD q l d] := by
    rw [q2]
    change h.val%2=c.val%2
    have E := mod_turn h 1 (show 2∣l+1 from q2 ▸ Nat.gcd_dvd_left _ _)
    rw [hpost,zp,sb] at E
    omega
  have r1 := realize_zero_rows P pivot1 q2 hd T Tc 0 a A (Tlong _) (fun x _ => Tlong x)
    (Tf a (by omega) (by omega)) (by rw [av2]; exact Tf b (by omega) (by omega)) true
  have r3 := realize_zero_rows P pivot1 q2 hd Y YC h c phase3
    (by simp [Ylong,hpost,hne'])
    (fun x N => by simp [Ylong,N])
    (Yf c (by omega)) (Yf _ (by omega : (turn c 2).val≠1)) false
  have P0 : canonicalPotential T=2 := shortTwo_potential _ _ (fun E => by
    have H := congrArg Fin.val E; rw [Fin.val_zero,s1] at H; omega)
  have u1 := r1.2
  simp [bitCount,Tlong] at u1
  change canonicalPotential T+1=canonicalPotential X at u1
  apply r1.1.2 3 (by omega)
  apply r2.2 3 (by omega)
  apply r3.1.2 3 (by omega)
  change CappedCoreRun P m 3 Z
  rw [Zeq]
  exact parity_pair13_capped P q2 hd 3 (by decide)


theorem parity_adjacent_dimer_cap_three (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1) (a : S d) :
    CappedCoreRun P m 3 (shortTwo a (turn a 1)) := by
  obtain ⟨k,K⟩ := shift_to a 0
  have W : turn (turn a 1) k=atS d 1 := by rw [turn_plus_comm,K]; rfl
  have R := rotate_short_pair (l:=l) (m:=m) a (turn a 1) k
  rw [K,W] at R
  exact R ▸ (parity_single_dimer_cap_three P odd pivot1 q2 hd).spin k


end ReversalFormal.GeneralGates
