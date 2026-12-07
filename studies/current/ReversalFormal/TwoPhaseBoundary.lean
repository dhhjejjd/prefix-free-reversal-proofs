import ReversalFormal.TwoPhaseMacro

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_period turn_zero)
open ReversalFormal.TopBand (bitCount)

def Same (a b : Fin (n+1)) : Prop := a.val % 2=b.val % 2

theorem mod_turn (i : Fin (n+1)) (k : Nat) (even : 2∣n+1) :
    (turn i k).val%2=(i.val+k)%2 :=
  Nat.mod_mod_of_dvd _ even

theorem same_step (i : Fin (n+1)) (even : 2∣n+1) : Same (turn i 2) i := by
  unfold Same
  rw [mod_turn _ _ even]
  omega

theorem switch_step (i : Fin (n+1)) (even : 2∣n+1) :
    (turn i 1).val%2≠i.val%2 := by
  rw [mod_turn _ _ even]
  omega

private theorem add_period_many (i : Fin (n+1)) (k : Nat) : turn i ((n+1)*k)=i := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,←turn_add,ih,turn_period]

private theorem even_move {x y : S d} (ev : 2∣d+1) (H : Same x y) :
    ∃ k, turn x (2*k)=y := by
  obtain ⟨k,K⟩ := shift_to x y
  have E := mod_turn x k ev
  rw [K] at E
  unfold Same at H
  have e : k=2*(k/2) := by omega
  exact ⟨k/2,by rwa [←e]⟩

def TiedAt (r : S d) (A : S d → Bool) : Prop :=
  ∃ x : S d, Same x r ∧ A x=A (turn x 2)

def put (A : S d → Bool) (x : S d) (b : Bool) : S d → Bool :=
  fun y => if y=x then b else A y

theorem alt_uniq_on_phase (ev : 2∣d+1) (r : S d) (A B : S d→Bool)
    (na : ¬TiedAt r A) (nb : ¬TiedAt r B)
    (x : S d) (px : Same x r) (eq : A x=B x) :
    ∀ y : S d, Same y r → A y=B y := by
  have recurring (k : Nat) : A (turn x (2*k))=B (turn x (2*k)) := by
    induction k with
    | zero => simpa
    | succ k ih =>
      let z := turn x (2*k)
      have C : Same z r := by
        unfold Same at *
        rw [mod_turn _ _ ev]
        omega
      have H : A z≠A (turn z 2) := fun E => na ⟨z,C,E⟩
      have J : B z≠B (turn z 2) := fun E => nb ⟨z,C,E⟩
      have eqz : A z=B z := ih
      have follow : A (turn z 2)=B (turn z 2) := by
        cases X : A z <;> cases Y : A (turn z 2) <;> cases Z : B (turn z 2) <;> simp_all
      rw [Nat.mul_succ,←turn_add]
      exact follow
  intro y Y
  obtain ⟨k,K⟩ := even_move ev (px.trans Y.symm)
  rw [←K]
  exact recurring k

theorem choose_safe_zero (ev : 2∣d+1) (large : 6≤d+1)
    (r : S d) (A : S d→Bool) (H : ∃ j, Same j r ∧ A j=false ∧ A (turn j 2)=false) :
    ∃ j, Same j r ∧ A j=false ∧ A (turn j 2)=false ∧ TiedAt r (put A j true) := by
  obtain ⟨j,J,J0,J2⟩ := H
  by_cases V : TiedAt r (put A j true)
  · exact ⟨j,J,J0,J2,V⟩
  let p := turn j (d-1)
  have next : turn p 2=j := by
    rw [show p=turn j (d-1) from rfl,turn_add,show d-1+2=d+1 by omega,turn_period]
  have hp : Same p r := (same_step p ev).symm.trans (next.symm ▸ J)
  have dff (x : S d) : turn x 2≠x := by
    intro E
    have eq : turn (turn (0:S d) 2) x.val=turn (0:S d) x.val := by
      rw [turn_plus_comm,CoprimeThree.turn_start,E]
    have W := congrArg Fin.val (turn_inj _ eq)
    simp [turn,Nat.mod_eq_of_lt (by omega : 2<d+1)] at W
  have p_ne : p≠j := by
    intro E
    rw [E] at next
    exact dff j next
  have p_ne2 : turn j 2≠p := by
    intro E
    rw [←E,turn_add] at next
    have C : turn (turn (0:S d) 4) j.val=turn (0:S d) j.val := by
      rw [turn_plus_comm,CoprimeThree.turn_start]
      exact next
    have W := congrArg Fin.val (turn_inj _ C)
    simp [turn,Nat.mod_eq_of_lt (by omega : 4<d+1)] at W
  have p0 : A p=false := by
    apply Bool.eq_false_iff.2
    intro E
    apply V
    refine ⟨p,hp,?_⟩
    simp [put,p_ne,next,E]
  refine ⟨p,hp,p0,next.symm ▸ J0,j,J,?_⟩
  simp [put,p_ne.symm,p_ne2,J0,J2]

theorem alternating_tag (D4 : 4∣d+1) (x : S d) :
    decide ((turn x 2).val%4<2) ≠ decide (x.val%4<2) := by
  have K : (turn x 2).val%4=(x.val+2)%4 := Nat.mod_mod_of_dvd _ D4
  rw [K]
  intro E
  have L := Bool.eq_iff_iff.1 E
  simp only [decide_eq_true_eq] at L
  omega

/-- An alternating tag must take both values on starts of 11 edges of a
nonalternating row with no 00. Otherwise, iterating two steps would force
the start of a 11 pair to be zero. -/
theorem one_pairs_split (ev : 2∣d+1) (r : S d) (A B : S d→Bool)
    (no00 : ∀ x, Same x r → A x=false → A (turn x 2)=true)
    (j : S d) (pj : Same j r) (j0 : A j=true) (j2 : A (turn j 2)=true)
    (alt : ¬TiedAt r B) :
    ∃ y, Same y r ∧ A y=true ∧ A (turn y 2)=true ∧ B y≠B j := by
  by_contra! none
  have flip (x : S d) (H : Same x r) : B (turn x 2)= !B x := by
    have N : B x≠B (turn x 2) := fun E => alt ⟨x,H,E⟩
    cases A : B x <;> cases C : B (turn x 2) <;> simp_all
  have cycle (i : Nat) :
      Same (turn j (4*i)) r ∧ B (turn j (4*i))=B j ∧ A (turn (turn j (4*i)) 2)=true := by
    induction i with
    | zero => simpa using And.intro pj (And.intro (rfl : B j=B j) j2)
    | succ i ih =>
      let x := turn j (4*i)
      have px : Same x r := ih.1
      have p1 : Same (turn x 2) r := (same_step x ev).trans px
      have p2 : Same (turn (turn x 2) 2) r := (same_step _ ev).trans p1
      have f1 := flip x px
      have f2 := flip (turn x 2) p1
      have v : A (turn (turn x 2) 2)=false := by
        apply Bool.eq_false_iff.2
        intro U
        have J := none _ p1 ih.2.2 U
        rw [f1,ih.2.1] at J
        cases E : B j <;> simp [E] at J
      rw [Nat.mul_succ,←turn_add,show (4:Nat)=2+2 by decide,←turn_add]
      exact ⟨p2,by rw [f2,f1,ih.2.1,Bool.not_not],no00 _ p2 v⟩
  have Q := cycle d
  let x := turn j (4*d)
  have px : Same x r := Q.1
  have p1 : Same (turn x 2) r := (same_step x ev).trans px
  have f1 := flip x px
  have v : A (turn (turn x 2) 2)=false := by
    apply Bool.eq_false_iff.2
    intro U
    have J := none _ p1 Q.2.2 U
    rw [f1,Q.2.1] at J
    cases E : B j <;> simp [E] at J
  have E : turn (turn x 2) 2=j := by
    rw [turn_add,show x=turn j (4*d) from rfl, turn_add,
      show 4*d+(2+2)=(d+1)*4 by omega,add_period_many]
  rw [E,j0] at v
  contradiction

/-- When the active phase has 11 but no 00, choose a splice which leaves
an equal pair in the opposite phase, regardless of the bit sent from the chain. -/
theorem splice_retains_eq (D4 : 4∣d+1) (large : 6≤d+1) (r : S d)
    (A B : S d→Bool) (b : Bool)
    (no00 : ∀ x, Same x r → A x=false → A (turn x 2)=true)
    (H : ∃ j, Same j r ∧ A j=true ∧ A (turn j 2)=true) :
    ∃ j, Same j r ∧ A j=true ∧ A (turn j 2)=true ∧ TiedAt r (put B j b) := by
  have ev : 2∣d+1 := (show (2:Nat)∣4 by decide).trans D4
  obtain ⟨x,px,X0,X2⟩ := H
  by_cases alt : ¬TiedAt r B
  · obtain ⟨y,py,Y0,Y2,neq⟩ := one_pairs_split ev r A B no00 x px X0 X2 alt
    have any (z : S d) (P : Same z r) (F : B z≠b) : TiedAt r (put B z b) := by
      have ne : turn z 2≠z := fun E => (alternating_tag D4 z) (by rw [E])
      have A : B z≠B (turn z 2) := fun E => alt ⟨z,P,E⟩
      have other (p q r : Bool) : p≠q → p≠r → q=r := by
        cases p <;> cases q <;> cases r <;> decide
      have C : B (turn z 2)=b := other _ _ _ A F
      exact ⟨z,P,by simp [put,ne,C]⟩
    by_cases Bx : B x=b
    · exact ⟨y,py,Y0,Y2,any y py (fun E => neq (E.trans Bx.symm))⟩
    · exact ⟨x,px,X0,X2,any x px Bx⟩
  · let col (z : S d) : Bool := decide (z.val%4<2)
    have tag : ¬TiedAt r col := fun ⟨z,_,E⟩ => alternating_tag D4 z E.symm
    obtain ⟨y,py,Y0,Y2,neq⟩ := one_pairs_split ev r A col no00 x px X0 X2 tag
    by_cases C : TiedAt r (put B x b)
    · exact ⟨x,px,X0,X2,C⟩
    by_cases D : TiedAt r (put B y b)
    · exact ⟨y,py,Y0,Y2,D⟩
    exfalso
    have xy : x≠y := fun E => neq (congrArg col E.symm)
    let z := turn x 4
    have xz : z≠x := by
      intro E
      have F : turn (turn (0:S d) 4) x.val=turn (0:S d) x.val := by
        rw [turn_plus_comm,CoprimeThree.turn_start]
        exact E
      have J := congrArg Fin.val (turn_inj _ F)
      simp [turn,Nat.mod_eq_of_lt (show 4<d+1 by omega)] at J
    have yz : z≠y := by
      intro E
      have T : col z=col x := by
        unfold col
        have J : z.val%4=x.val%4 := by
          change ((x.val+4)%(d+1))%4=x.val%4
          rw [Nat.mod_mod_of_dvd _ D4]
          omega
        rw [J]
      exact neq (E ▸ T)
    have pz : Same z r := by
      unfold Same at *
      dsimp [z]
      rw [mod_turn _ _ ev]
      omega
    have E : put B x b z=put B y b z := by simp [put,xz,yz]
    have G := alt_uniq_on_phase ev r (put B x b) (put B y b) C D z pz E
    have X : B x=b := by have W := G x px; simpa [put,xy] using W.symm
    apply C
    obtain ⟨p,pp,eq⟩ := not_not.mp alt
    have H : put B x b=B := by
      funext u
      by_cases J : u=x
      · simp [put,J,X]
      · simp [put,J]
    exact H.symm ▸ ⟨p,pp,eq⟩


def row (T : Mask (Pos l d m)) (x : S d) : Bool := T (.short x)
def oppositeRow (T : Mask (Pos l d m)) (x : S d) : Bool := T (.short (turn x 1))
def tailBit (T : Mask (Pos l d m)) (m0 : 0<m) : Bool :=
  T (.chain ⟨m-1,by omega⟩)

def prevLong (h : L l) : L l := turn h l

theorem prevLong_step (h : L l) : turn (prevLong h) 1=h := by
  rw [prevLong,turn_add,turn_period]

private theorem prevLong_ne (h : L l) (hl : 0<l) : prevLong h≠h := fun H =>
  boundary_points_ne hl h (by simpa only [H] using prevLong_step h)

theorem boundary_cycle_exists (T : Mask (Pos l d m))
    (H0 : ∃ h : L l, T (.long h)=false) (H1 : ∃ h : L l, T (.long h)=true) :
    ∃ h : L l, T (.long h)=false ∧ T (.long (turn h 1))=true := by
  obtain ⟨x,X⟩ := H0
  obtain ⟨y,Y⟩ := H1
  by_contra! H
  have invariant (k : Nat) : T (.long (turn x k))=false := by
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [show k+1=k+1 from rfl,←turn_add]
      exact Bool.eq_false_iff.2 (H _ ih)
  obtain ⟨k,K⟩ := shift_to x y
  have J := invariant k
  rw [K,Y] at J
  contradiction

theorem short_tie_at (T : Mask (Pos l d m)) (q2 : q l d=2)
    (h : L l) (j : S d) (par : h.val%2=j.val%2)
    (H : T (.long h)=false) (E : row T j=row T (turn j 2)) :
    HasLocalPhase T := by
  have C : h.val≡j.val [MOD q l d] := by rw [q2]; exact par
  obtain ⟨k,_,L,KS⟩ := (phase_iff h j).1 C
  have D : turn (dup l d) k=turn j 2 := by
    change turn (turn (0:S d) (q l d)) k=_
    rw [q2,turn_plus_comm,KS]
  refine ⟨k,?_⟩
  unfold bothPhase
  rw [L,KS,D]
  exact ⟨H,E⟩

theorem find_tie_at (T : Mask (Pos l d m)) (q2 : q l d=2) (H : HasLocalPhase T) :
    ∃ (h : L l) (j : S d), h.val%2=j.val%2 ∧ T (.long h)=false ∧ row T j=row T (turn j 2) := by
  obtain ⟨k,H,E⟩ := H
  have L : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have D : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  refine ⟨turn 0 k,turn 0 k,by rw [mod_turn _ _ L,mod_turn _ _ D]; rfl,H,?_⟩
  change T (.short (turn 0 k))=T (.short (turn (turn (0:S d) (q l d)) k)) at E
  rw [q2,turn_plus_comm] at E
  exact E

theorem long_new_edge (T : Mask (Pos l d m)) (h : L l) (j : S d) (hl : 0<l) :
    (swapInverse T h j false false) (.long (prevLong h))=false ∧
      (swapInverse T h j false false) (.long h)=row T j := by
  exact ⟨by simp [swapInverse,prevLong_step],by simp [swapInverse,row,boundary_points_ne hl h]⟩

private theorem long_zero_moves (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (A : T (.long h)=false) (B : T (.long (turn h 1))=false) (J : row T j=false) :
    ∀ x : L l, swapInverse T h j false false (.long x)=T (.long (turn x 1)) := by
  intro x
  by_cases E : turn x 1=h
  · simp [swapInverse,E,A]
  · by_cases F : turn x 1=turn h 1
    · rw [swapInverse,if_neg E,if_pos F,F]
      exact J.trans B.symm
    · simp [swapInverse,E,F]

theorem same_row_change (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (ev : 2∣d+1) (r0 : row T (turn j 2)=false)
    (x : S d) (P : Same x j) :
    row (swapInverse T h j false false) x =
      put (row T) j (T (.long (turn h 1))) x := by
  have N : x≠turn j 1 := fun E => switch_step j ev (E ▸ P)
  by_cases A : x=j
  · simp [row,swapInverse,put,A]
  by_cases D : x=turn j 2
  · change T (.short (turn j 2))=false at r0
    unfold row put
    change (if x=j then _ else if x=turn j 2 then _ else if x=turn j 1 then _ else _)=_
    rw [if_neg A,if_pos D,if_neg A,D]
    exact r0.symm
  · simp [row,swapInverse,put,A,D,N]

theorem opposite_row_change (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (ev : 2∣d+1) (m0 : 0<m) (x : S d) (P : Same x j) :
    oppositeRow (swapInverse T h j false false) x =
      put (oppositeRow T) j (tailBit T m0) x := by
  have N0 : turn x 1≠j := fun E => switch_step x ev (E ▸ P.symm)
  have N2 : turn x 1≠turn j 2 := fun E =>
    switch_step x ev (E.symm ▸ (same_step j ev).trans P.symm)
  by_cases E : x=j
  · subst x
    simp [oppositeRow,swapInverse,put,tailBit,m0,N0,N2]
  · have F : turn x 1≠turn j 1 := fun K => E (turn_inj _ K)
    simp [oppositeRow,swapInverse,put,N0,N2,E,F]

theorem keep_active_tie (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (t : T (.long (turn h 1))=false) (D4 : 4∣d+1) :
    row (swapInverse T h j false false) j=
      row (swapInverse T h j false false) (turn j 2) := by
  have U : turn j 2≠j := fun E => alternating_tag D4 j (by rw [E])
  change (swapInverse T h j false false) (.short j)=(swapInverse T h j false false) (.short (turn j 2))
  rw [show (swapInverse T h j false false) (.short j)=false by simp [swapInverse,t],
    show (swapInverse T h j false false) (.short (turn j 2))=false by simp [swapInverse,U]]

theorem splice_pair_actual (T : Mask (Pos l d m)) (h : L l) (j w : S d) (ev : 2∣d+1)
    (m0 : 0<m) (W : Same w j)
    (P : put (oppositeRow T) j (tailBit T m0) w=
      put (oppositeRow T) j (tailBit T m0) (turn w 2)) :
    row (swapInverse T h j false false) (turn w 1)=
      row (swapInverse T h j false false) (turn (turn w 1) 2) := by
  rw [turn_plus_comm w 1 2]
  change oppositeRow (swapInverse T h j false false) w =
    oppositeRow (swapInverse T h j false false) (turn w 2)
  rwa [opposite_row_change _ _ _ ev m0 _ W,
    opposite_row_change _ _ _ ev m0 _ ((same_step w ev).trans W)]

theorem prevLong_parity (h : L l) (w j : S d) (evL : 2∣l+1) (evD : 2∣d+1)
    (Q : h.val%2=j.val%2) (W : Same w j) :
    (prevLong h).val%2=(turn w 1).val%2 := by
  have H := mod_turn (prevLong h) 1 evL
  rw [prevLong_step] at H
  rw [mod_turn _ _ evD]
  unfold Same at W
  omega

/-- A hole followed by a long occupied state whose phase admits a short tie. -/
def AlignedLongBoundary (T : Mask (Pos l d m)) : Prop :=
  ∃ (h : L l) (j : S d), h.val%2=j.val%2 ∧ T (.long h)=false ∧
    T (.long (turn h 1))=true ∧ T (.short j)=T (.short (turn j 2))

/-- An aligned boundary admits a strictly descending genuine inverse gate.
The predecessor still admits a local phase. No weight rise is needed. -/
theorem aligned_long_boundary_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1)
    (hd : 3*q l d≤d+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (H : AlignedLongBoundary T) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  obtain ⟨h,r,Q,h0,h1,tie⟩ := H
  have L : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have D : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  have hl : 0<l := by
    by_contra! E
    have Z : l=0 := by omega
    subst l
    simp at L
  have hg : 6≤d+1 := by omega
  have finish (j : S d) (J : Same j r) (e : row T j=row T (turn j 2))
      (Local : HasLocalPhase (swapInverse T h j false false)) : ∃ X,
      CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T := by
    have pa : h.val≡j.val [MOD q l d] := by rw [q2]; exact Q.trans J.symm
    have R := swapInverse_actual P idPerm pivot1 q2 hd T C h j pa h0 e false false
    have E := R.2
    simp [h1,bitCount] at E
    exact ⟨_,R.1,swapInverse_core ..,Local,E.symm⟩
  by_cases Z : ∃ j, Same j r ∧ row T j=false ∧ row T (turn j 2)=false
  · obtain ⟨j,J,A,B,w,W,E⟩ := choose_safe_zero D hg r (row T) Z
    let Y := swapInverse T h j false false
    have C1 : Same w j := W.trans J.symm
    have C2 : Same (turn w 2) j := (same_step w D).trans C1
    have E1 : row Y w=row Y (turn w 2) := by
      rw [same_row_change _ _ _ D B _ C1,same_row_change _ _ _ D B _ C2,h1]
      exact E
    exact finish j J (A.trans B.symm)
      (short_tie_at Y q2 h w (Q.trans W.symm) ((long_new_edge T h j hl).2.trans A) E1)
  · have N : ∀ x, Same x r → row T x=false → row T (turn x 2)=true := by
      intro x J A
      apply Bool.eq_true_of_not_eq_false
      exact fun B => Z ⟨x,J,A,B⟩
    have R1 : row T r=true := by
      apply Bool.eq_true_of_not_eq_false
      intro F
      exact Z ⟨r,rfl,F,tie.symm.trans F⟩
    obtain ⟨j,J,A,B,w,W,E⟩ := splice_retains_eq D4 hg r (row T) (oppositeRow T) (tailBit T m0)
      N ⟨r,rfl,R1,tie.symm.trans R1⟩
    let Y := swapInverse T h j false false
    exact finish j J (A.trans B.symm)
      (short_tie_at Y q2 (prevLong h) (turn w 1) (prevLong_parity h w j L D (Q.trans J.symm) (W.trans J.symm))
       (long_new_edge T h j hl).1 (splice_pair_actual T h j w D m0 (W.trans J.symm) E))


/-- When the two long bits at every aligned hole are 00, one conservative
inverse rearranges the boundary to a phase which has a short tie. -/
theorem create_aligned_long_boundary (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1)
    (hd : 3*q l d≤d+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (loc : HasLocalPhase T) (nonempty : ∃ x : L l, T (.long x)=true)
    (absent : ¬ AlignedLongBoundary T) :
    ∃ Y, CappedBackStep P T Y ∧ CoreOnly Y ∧ AlignedLongBoundary Y ∧
      canonicalPotential Y=canonicalPotential T := by
  obtain ⟨h,r,Q,h0,tie⟩ := find_tie_at T q2 loc
  have L : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have D : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  have hl : 0<l := by
    by_contra! E
    have Z : l=0 := by omega
    subst l
    simp at L
  have hg : 6≤d+1 := by omega
  have t0 : T (.long (turn h 1))=false := by
    apply Bool.eq_false_iff.2
    exact fun E => absent ⟨h,r,Q,h0,E,tie⟩
  have finish (j : S d) (J : Same j r) (e : row T j=row T (turn j 2))
      (Local : AlignedLongBoundary (swapInverse T h j false false)) :
      ∃ Y, CappedBackStep P T Y ∧ CoreOnly Y ∧ AlignedLongBoundary Y ∧
      canonicalPotential Y=canonicalPotential T := by
    have pa : h.val≡j.val [MOD q l d] := by rw [q2]; exact Q.trans J.symm
    have R := swapInverse_actual P idPerm pivot1 q2 hd T C h j pa h0 e false false
    have E := R.2
    simp [t0,bitCount] at E
    exact ⟨_,R.1,swapInverse_core ..,Local,E.symm⟩
  by_cases Z : ∃ j, Same j r ∧ row T j=false ∧ row T (turn j 2)=false
  · obtain ⟨j,J,A,B⟩ := Z
    obtain ⟨z,z0,z1⟩ := boundary_cycle_exists T ⟨h,h0⟩ nonempty
    have F : z.val%2≠r.val%2 := fun E => absent ⟨z,r,E,z0,z1,tie⟩
    have M := mod_turn (prevLong z) 1 L
    rw [prevLong_step] at M
    have pr : (prevLong z).val%2=j.val%2 := by unfold Same at J; omega
    let Y := swapInverse T h j false false
    have move := long_zero_moves T h j h0 t0 A
    have c0 : Y (.long (prevLong z))=false := by dsimp only [Y]; rw [move,prevLong_step,z0]
    have c1 : Y (.long (turn (prevLong z) 1))=true := by dsimp only [Y]; rw [prevLong_step,move,z1]
    exact finish j J (A.trans B.symm) ⟨prevLong z,j,pr,c0,c1,keep_active_tie T h j t0 D4⟩
  · have N : ∀ x, Same x r → row T x=false → row T (turn x 2)=true := by
      intro x J A
      apply Bool.eq_true_of_not_eq_false
      exact fun B => Z ⟨x,J,A,B⟩
    have R1 : row T r=true := by
      apply Bool.eq_true_of_not_eq_false
      intro F
      exact Z ⟨r,rfl,F,tie.symm.trans F⟩
    obtain ⟨j,J,A,B,w,W,E⟩ := splice_retains_eq D4 hg r (row T) (oppositeRow T) (tailBit T m0)
      N ⟨r,rfl,R1,tie.symm.trans R1⟩
    let Y := swapInverse T h j false false
    have c := long_new_edge T h j hl
    have one : Y (.long (turn (prevLong h) 1))=true := by rw [prevLong_step]; exact c.2.trans A
    exact finish j J (A.trans B.symm)
      ⟨prevLong h,turn w 1,prevLong_parity h w j L D (Q.trans J.symm) (W.trans J.symm),
        c.1,one,splice_pair_actual T h j w D m0 (W.trans J.symm) E⟩

/-- The entire nonempty-long branch reduces by one using at most two
ordinary inverse gates and no temporary increase in weighted potential. -/
theorem nonempty_long_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1)
    (hd : 3*q l d≤d+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (loc : HasLocalPhase T) (nonempty : ∃ x : L l, T (.long x)=true) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  by_cases H : AlignedLongBoundary T
  · exact aligned_long_boundary_descent P idPerm pivot1 q2 D4 hd m0 T C H
  · obtain ⟨Y,B,CY,H,eq⟩ := create_aligned_long_boundary P idPerm pivot1 q2 D4 hd m0 T C loc nonempty H
    obtain ⟨X,A,CX,L,rank⟩ := aligned_long_boundary_descent P idPerm pivot1 q2 D4 hd m0 Y CY H
    exact ⟨X,⟨BackStep.trans P B.1 A.1,fun cap V R => B.2 cap V (A.2 cap (eq.symm ▸ V) R)⟩,
      CX,L,rank.trans eq⟩


theorem occurs_zero_long_single (T : Mask (Pos l d m)) (h : L l) (j : S d)
    (empty : ∀ x, T (.long x)=false) (hl : 0<l) (one : row T j=true) :
    ∀ x : L l, swapInverse T h j false false (.long x)=decide (x=h) := by
  intro x
  by_cases E : x=h
  · subst x
    simp [swapInverse,boundary_points_ne hl h,row] at one ⊢
    exact one
  · have N : turn x 1≠turn h 1 := fun F => E (turn_inj _ F)
    by_cases M : turn x 1=h <;> simp [swapInverse,E,N,M,empty]

/-- A long-empty mask containing a short 11 tie can first create a long
singleton at no cost, then use the nonempty-long descent. -/
theorem empty_long_eleven_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1)
    (hd : 3*q l d≤d+1) (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (eleven : ∃ j : S d, T (.short j)=true ∧ T (.short (turn j 2))=true) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  obtain ⟨j,J0,J2⟩ := eleven
  let h : L l := ⟨j.val%2,by omega⟩
  have Q : h.val≡j.val [MOD q l d] := by
    rw [q2]
    change (j.val%2)%2=j.val%2
    exact Nat.mod_mod _ _
  let Y := swapInverse T h j false false
  have Yb := swapInverse_actual P idPerm pivot1 q2 hd T C h j Q (empty _) (J0.trans J2.symm) false false
  have Yc : CoreOnly Y := swapInverse_core .. 
  have w := Yb.2
  simp [empty,bitCount] at w
  change canonicalPotential T=canonicalPotential Y at w
  have v (u : L l) : Y (.long u)=decide (u=h) :=
    occurs_zero_long_single T h j empty (by omega) J0 u
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have longne : turn h 2≠h := by
    intro E
    have J : turn (turn (0:L l) 2) h.val=turn (0:L l) h.val := by
      rw [turn_plus_comm,CoprimeThree.turn_start,E]
    have H := congrArg Fin.val (turn_inj _ J)
    simp [turn,Nat.mod_eq_of_lt (show 2<l+1 by omega)] at H
  have pp : (turn h 2).val%2=j.val%2 := by
    rw [mod_turn _ _ evL]
    change (j.val%2+2)%2=j.val%2
    omega
  have L0 : Y (.long (turn h 2))=false := by simp [v,longne]
  have L1 : Y (.long h)=true := by simp [v]
  have loc := short_tie_at Y q2 (turn h 2) j pp L0 (keep_active_tie T h j (empty _) D4)
  obtain ⟨X,B,Xc,Xl,rank⟩ :=
    nonempty_long_descent P idPerm pivot1 q2 D4 hd m0 Y Yc loc ⟨h,L1⟩
  exact ⟨X,⟨BackStep.trans P Yb.1.1 B.1,fun cap H R => Yb.1.2 cap H (B.2 cap (w ▸ H) R)⟩,
    Xc,Xl,rank.trans w.symm⟩


/-- Another class of zero-long plateaux: a short singleton followed by
exactly two zeros and the start of a new run, with a full chain. One added
unread short bit starts the descent, independently of the chain length. -/
theorem full_chain_singleton_window_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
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
  let B := swapInverse A h a false false
  let Z := swapInverse B (0:L l) (0:S d) false false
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
  have r1 := swapInverse_actual P idPerm pivot1 q2 hd T C h j phase1 (empty _)
    (by rw [j2]; exact m1.trans v1.symm) false true
  have r2 := swapInverse_actual P idPerm pivot1 q2 hd A (swapInverse_core ..) h a phase2 (Al _)
    (A1.trans A3.symm) false false
  have Bl (u : L l) : B (.long u)=decide (u=h) :=
    occurs_zero_long_single A h a Al hl A1 u
  have B0 : row B 0=true := by
    dsimp only [B]
    unfold row
    rw [swapInverse,if_neg (sep _ _ (by rw [Fin.val_zero,one]; decide)),
      sh,if_neg (sep _ _ (by rw [Fin.val_zero,va _ (by omega)]; decide)),
      sh,if_neg (sep _ _ (by rw [Fin.val_zero,va _ (by omega)]; decide))]
    change row A 0=true
    rw [Ar,if_neg (sep _ _ (by rw [Fin.val_zero,one]; decide))]
    exact v0
  have B2 : row B (turn 0 2)=true := by
    change row B (atS d 2)=true
    dsimp only [B]
    unfold row
    rw [swapInverse,if_neg (sep _ _ (by rw [va _ (by omega),one]; decide)),
      sh,if_neg (sep _ _ (by rw [va _ (by omega),va _ (by omega)]; decide)),
      sh,if_pos rfl,dif_pos m0,Ac]
  have B3z : row B (atS d 3)=false := by
    dsimp only [B]
    unfold row
    rw [swapInverse,if_neg (sep _ _ (by rw [va _ (by omega),one]; decide)),sh,if_pos rfl]
  have B5z : row B (atS d 5)=false := by
    dsimp only [B]
    unfold row
    rw [swapInverse,if_neg (sep _ _ (by rw [va _ (by omega),one]; decide)),
      sh,if_neg (sep _ _ (by rw [va _ (by omega),va _ (by omega)]; decide)),
      sh,if_neg (sep _ _ (by rw [va _ (by omega),va _ (by omega)]; decide))]
    change row A (atS d 5)=false
    rw [Ar,if_neg (sep _ _ (by rw [va _ (by omega),one]; decide))]
    exact v5
  have Bl0 : B (.long 0)=false := by
    rw [Bl]
    have N : (0:L l)≠h := sep _ _ (by rw [Fin.val_zero,h1]; decide)
    simp [N]
  have Bl1 : B (.long (turn 0 1))=true := by change B (.long h)=true; simp [Bl]
  have r3 := swapInverse_actual P idPerm pivot1 q2 hd B (swapInverse_core ..)
    (0:L l) (0:S d) (by rfl) Bl0 (B0.trans B2.symm) false false
  have sl := long_new_edge B (0:L l) (0:S d) hl
  have ss (x : S d) (x0 : x≠0) (x2 : x≠atS d 2) (x1 : x≠atS d 1) : row Z x=row B x := by
    change (swapInverse B (0:L l) (0:S d) false false) (.short x)=B (.short x)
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
  have ps : (prevLong (0:L l)).val%2=(atS d 3).val%2 := by
    have M := mod_turn (prevLong (0:L l)) 1 evL
    rw [prevLong_step,Fin.val_zero] at M
    rw [va _ (by omega)]
    omega
  have al : AlignedLongBoundary Z :=
    ⟨prevLong 0,atS d 3,ps,sl.1,by rw [prevLong_step]; exact sl.2.trans B0,
      by rw [sh]; exact z3.trans z5.symm⟩
  obtain ⟨X,R,Xc,Xl,N⟩ :=
    aligned_long_boundary_descent P idPerm pivot1 q2 D4 hd m0 Z (swapInverse_core ..) al
  have w1 := r1.2
  have w2 := r2.2
  have w3 := r3.2
  simp [empty,bitCount] at w1
  simp [Al,bitCount] at w2
  simp [Bl1,bitCount] at w3
  change canonicalPotential T+1=canonicalPotential A at w1
  change canonicalPotential A=canonicalPotential B at w2
  change canonicalPotential B=canonicalPotential Z+1 at w3
  refine ⟨X,Xc,Xl,by omega,BackStep.trans P
    (BackStep.trans P (BackStep.trans P r1.1.1 r2.1.1) r3.1.1) R.1,?_⟩
  intro cap V Y
  exact r1.1.2 cap (by omega) (r2.1.2 cap (by omega) (r3.1.2 cap (by omega) (R.2 cap (by omega) Y)))


/-- A full-chain frozen plateau opposite the empty-chain dimer plateau.
The hypotheses say that there is no short 11 tie, and that every available
00 gate would read a 1 at its splice. -/
theorem full_chain_frozen_plateau_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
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
    full_chain_singleton_window_descent P idPerm pivot1 q2 D4 hd m0 U C (fun _ => empty _)
      (fun _ => full _) vm v0 v1 v3 v5
  have K := CappedBackStep.unrotate P T C k
  exact ⟨X,Xc,L,N.trans rank,BackStep.trans P K.1 B,
    fun cap H G => K.2 cap (by omega) (W cap (by omega) G)⟩


/-- Repeated conservative 00 gates at one short window rotate just its
middle slot and the fixed-point chain. This can extract any specified chain
bit into the slot without touching any other short bit. -/
theorem zero_long_shuttle (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (j : S d) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (j0 : row T j=false) (j2 : row T (turn j 2)=false) (i : Fin m) :
    ∃ Y, CappedBackStep P T Y ∧ CoreOnly Y ∧ (∀ x : L l, Y (.long x)=false) ∧
      canonicalPotential Y=canonicalPotential T ∧
      row Y (turn j 1)=T (.chain i) ∧
      (∀ x : S d, x≠turn j 1 → row Y x=row T x) := by
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have hl : 0<l := by
    by_contra! E
    have Z : l=0 := by omega
    subst l
    simp at evL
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
    have R := swapInverse_actual P idPerm pivot1 q2 hd U Uc h j par (eu _) (u0.trans u2.symm) false false
    have p := R.2
    simp [eu,bitCount] at p
    refine ⟨R.1,swapInverse_core ..,fun x => (long_zero_moves U h j (eu _) (eu _) u0 x).trans (eu _),
      p.symm,by simp [V,row,swapInverse,non0,non2,m0],?_,?_⟩
    · intro x X
      change (swapInverse U h j false false) (.short x)=U (.short x)
      by_cases J : x=j
      · subst x
        change U (.short j)=false at u0
        simp [swapInverse,eu,u0]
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

/-- An available buffer 1 and a legal receiving site at distance two from
a short 1 suffice for a completely nonincreasing descent. -/
theorem buffered_gap_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (j : S d) (j0 : row T j=false) (j2 : row T (turn j 2)=false)
    (near : row T (turn (turn j 1) 2)=true) (i : Fin m) (fullBit : T (.chain i)=true) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  obtain ⟨Y,B,Yc,ey,rank,chosen,rest⟩ := zero_long_shuttle P idPerm pivot1 q2 D4 hd m0 j T C empty j0 j2 i
  have M : turn (turn j 1) 2≠turn j 1 := fun E => alternating_tag D4 (turn j 1) (by rw [E])
  have H : ∃ x : S d, row Y x=true ∧ row Y (turn x 2)=true :=
    ⟨turn j 1,chosen.trans fullBit,(rest _ M).trans near⟩
  obtain ⟨X,A,Xc,Xl,Xr⟩ := empty_long_eleven_descent P idPerm pivot1 q2 D4 hd L4 m0 Y Yc ey H
  exact ⟨X,⟨BackStep.trans P B.1 A.1,fun cap H R => B.2 cap H (A.2 cap (rank.symm ▸ H) R)⟩,
    Xc,Xl,Xr.trans rank⟩


/-- A triple-zero window and some occupied short site supply a legal
receiving site two positions before a one. -/
theorem receiver_before_short_one (T : Mask (Pos l d m))
    (zeroes : ∃ j : S d, row T j=false ∧ row T (turn j 1)=false ∧ row T (turn j 2)=false)
    (someOne : ∃ x : S d, row T x=true) :
    ∃ j : S d, row T j=false ∧ row T (turn j 2)=false ∧ row T (turn (turn j 1) 2)=true := by
  classical
  obtain ⟨j,A,B,C⟩ := zeroes
  obtain ⟨x,X⟩ := someOne
  obtain ⟨n,N⟩ := shift_to j x
  have H : ∃ n : Nat, row T (turn j n)=true := ⟨n,N.symm ▸ X⟩
  let k := Nat.find H
  have k1 : row T (turn j k)=true := Nat.find_spec H
  have k3 : 3≤k := by
    by_contra! W
    interval_cases k
    · rw [turn_zero,A] at k1
      contradiction
    · rw [B] at k1
      contradiction
    · rw [C] at k1
      contradiction
  have prior (n : Nat) (K : n<k) : row T (turn j n)=false := by
    apply Bool.eq_false_iff.2
    exact fun E => (Nat.not_le_of_lt K) (Nat.find_min' H E)
  refine ⟨turn j (k-3),prior _ (by omega),?_,?_⟩
  · rw [turn_add]
    exact prior _ (by omega)
  · rw [turn_add,turn_add,show k-3+1+2=k by omega]
    exact k1

theorem triple_zero_with_buffer_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (zeroes : ∃ j : S d, row T j=false ∧ row T (turn j 1)=false ∧ row T (turn j 2)=false)
    (someShort : ∃ x : S d, row T x=true) (someChain : ∃ i : Fin m, T (.chain i)=true) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  obtain ⟨j,A,B,Ct⟩ := receiver_before_short_one T zeroes someShort
  obtain ⟨i,I⟩ := someChain
  exact buffered_gap_descent P idPerm pivot1 q2 D4 hd L4 m0 T C empty j A B Ct i I

/-- Move an isolated short one into a chain with a zero, then extract a
buffered one near another occupied short site. Net descent, no overshoot. -/
theorem drain_isolated_short_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (CT : CoreOnly T)
    (empty : ∀ x : L l, T (.long x)=false)
    (j : S d) (j0 : row T j=false) (j1 : row T (turn j 1)=true)
    (j2 : row T (turn j 2)=false) (someOther : ∃ x : S d, x≠turn j 1 ∧ row T x=true)
    (iz : Fin m) (iz0 : T (.chain iz)=false) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  classical
  obtain ⟨Y,B,YC,ey,rank,slot,rest⟩ :=
    zero_long_shuttle P idPerm pivot1 q2 D4 hd m0 j T CT empty j0 j2 iz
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
  obtain ⟨X,A,XC,L,Xr⟩ :=
    triple_zero_with_buffer_descent P idPerm pivot1 q2 D4 hd L4 m0 Y YC ey ⟨j,Y0,Y1,Y2⟩ ⟨x,Yx⟩ Ybuf
  exact ⟨X,⟨BackStep.trans P B.1 A.1,fun cap H R => B.2 cap H (A.2 cap (rank.symm ▸ H) R)⟩,
    XC,L,Xr.trans rank⟩


/-- A unified one-unit-buffered descent for the identity two-phase model:
a nonempty long row or at least three occupied short sites is sufficient.
The lower-potential endpoint is still locally admissible. -/
theorem two_phase_buffered_descent_major_cases (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (L4 : 4≤l+1) (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (loc : HasLocalPhase T)
    (enough : (∃ x : L l, T (.long x)=true) ∨
      ∀ x y : S d, ∃ z : S d, row T z=true ∧ z≠x ∧ z≠y) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧ BackStep P T X ∧
      ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  have D : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  have liftBounds : (∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T) →
      ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧ BackStep P T X ∧
        ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
    rintro ⟨X,B,Xc,Xl,N⟩
    exact ⟨X,Xc,Xl,N,B.1,fun cap H Z => B.2 cap (by omega) Z⟩
  by_cases long : ∃ x : L l, T (.long x)=true
  · exact liftBounds (nonempty_long_descent P idPerm pivot1 q2 D4 hd m0 T C loc long)
  have empty (x : L l) : T (.long x)=false := Bool.eq_false_iff.2 (fun H => long ⟨x,H⟩)
  have more := enough.resolve_left long
  by_cases eleven : ∃ j : S d, row T j=true ∧ row T (turn j 2)=true
  · exact liftBounds (empty_long_eleven_descent P idPerm pivot1 q2 D4 hd L4 m0 T C empty eleven)
  have no11 (x : S d) (A : row T x=true) : row T (turn x 2)=false :=
    Bool.eq_false_iff.2 (fun B => eleven ⟨x,A,B⟩)
  by_cases fullBuffer : ∃ i : Fin m, T (.chain i)=true
  · by_cases zeroes : ∃ j : S d, row T j=false ∧ row T (turn j 1)=false ∧ row T (turn j 2)=false
    · obtain ⟨x,A,_,_⟩ := more 0 0
      exact liftBounds (triple_zero_with_buffer_descent P idPerm pivot1 q2 D4 hd L4 m0 T C empty
        zeroes ⟨x,A⟩ fullBuffer)
    have frozen (x : S d) (A : row T x=false) (B : row T (turn x 2)=false) :
        row T (turn x 1)=true :=
      Bool.eq_true_of_not_eq_false (fun H => zeroes ⟨x,A,H,B⟩)
    by_cases iz : ∃ i : Fin m, T (.chain i)=false
    · obtain ⟨i,I⟩ := iz
      obtain ⟨_,j,_,_,E⟩ := find_tie_at T q2 loc
      have j0 : row T j=false := by
        apply Bool.eq_false_iff.2
        intro J
        rw [no11 j J,J] at E
        contradiction
      obtain ⟨x,H,M,_⟩ := more (turn j 1) (turn j 1)
      exact liftBounds (drain_isolated_short_descent P idPerm pivot1 q2 D4 hd L4 m0 T C empty
        j j0 (frozen j j0 (E.symm.trans j0)) (E.symm.trans j0) ⟨x,M,H⟩ i I)
    · exact full_chain_frozen_plateau_descent P idPerm pivot1 q2 D4 hd m0 T C empty
        (fun x => Bool.eq_true_of_not_eq_false (fun H => iz ⟨x,H⟩)) loc no11 frozen
  · have ec (x : Fin m) : T (.chain x)=false := Bool.eq_false_iff.2 (fun H => fullBuffer ⟨x,H⟩)
    by_cases isolated : ∃ j : S d, row T j=false ∧ row T (turn j 1)=true ∧ row T (turn j 2)=false
    · obtain ⟨j,A,B,F⟩ := isolated
      obtain ⟨x,H,M,_⟩ := more (turn j 1) (turn j 1)
      exact liftBounds (drain_isolated_short_descent P idPerm pivot1 q2 D4 hd L4 m0 T C empty
        j A B F ⟨x,M,H⟩ ⟨0,m0⟩ (ec _))
    · have Z : ZeroTies T := by
        intro x E
        have j0 : row T x=false := by
          apply Bool.eq_false_iff.2
          intro J
          exact eleven ⟨x,J,E.symm.trans J⟩
        exact ⟨j0,Bool.eq_false_iff.2 (fun H => isolated ⟨x,j0,H,E.symm.trans j0⟩)⟩
      exact zeroTies_dimer_descent P idPerm pivot1 q2 hd m0 T C empty ec Z loc more

end ReversalFormal.GeneralGates
