import ReversalFormal.TwoPhaseLengthTwoComplete

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_period turn_zero pp)
open ReversalFormal.TopBand (bitCount)
open scoped BigOperators

def pullLong (P : Spec l d) (k : Nat) (u : L l) : L l :=
  turn (P.perm.invFun (turn u (Nat.lcm (l+1) (d+1)-k))) k

/-- The exact normalized inverse for a unit pivot and arbitrary long permutation.
The difference from the identity table is confined to the conjugated long rows. -/
def twistedInverse (P : Spec l d) (T : Mask (Pos l d m)) (k : Nat)
    (h : L l) (j : S d) (a b : Bool) : Mask (Pos l d m)
  | .long x =>
    let u := pullLong P k (turn x 1)
    if u=h then a else if u=turn h 1 then T (.short j) else T (.long u)
  | x => swapInverse T h j a b x

private theorem swap_phase_turn_ne (x : S d) (d3 : 3≤d+1) :
    turn x 1≠x ∧ turn x 2≠x ∧ turn x 2≠turn x 1 := by
  have N (n : Nat) (H : n<d+1) : (turn (0:S d) n).val=n := by
    simp [turn,Nat.mod_eq_of_lt H]
  have test (a b : Nat) (A : a<d+1) (B : b<d+1) (ab : a≠b) :
      turn x a≠turn x b := by
    intro E
    have J : turn (turn (0:S d) a) x.val=turn (turn (0:S d) b) x.val := by
      rw [turn_plus_comm,turn_plus_comm (a:=b),CoprimeThree.turn_start]
      exact E
    exact ab ((N a A).symm.trans ((congrArg Fin.val (turn_inj _ J)).trans (N b B)))
  exact ⟨by simpa using test 1 0 (by omega) (by omega) (by decide),
    by simpa using test 2 0 (by omega) (by omega) (by decide),
    test 2 1 (by omega) (by omega) (by decide)⟩

theorem twistedInverse_actual_explicit (P : Spec l d)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d)
    (k : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (h0 : T (.long h)=false) (tie : T (.short j)=T (.short (turn j 2))) (a b : Bool) :
    rotated T k = back P (rotated (twistedInverse P T k h j a b) (k+(Nat.lcm (l+1) (d+1)-1))) ∧
    CappedBackStep P T (twistedInverse P T k h j a b) ∧
    canonicalPotential T+2*bitCount a+bitCount b =
      canonicalPotential (twistedInverse P T k h j a b)+bitCount (T (.long (turn h 1))) := by
  let N := Nat.lcm (l+1) (d+1)
  let Z := twistedInverse P T k h j a b
  let Y := rotated Z (k+(N-1))
  let U := rotated T k
  have Zc : CoreOnly Z := ⟨rfl,rfl⟩
  have Yc : CoreOnly Y := Zc
  have t1 : tau d=1 := by unfold tau; rw [if_neg (by omega : d+1≠3)]
  have o1 : offset l d=1 := by simp [offset,q2]
  have neq := swap_phase_turn_ne j (by omega)
  have pivot_ne : turn h 1≠h := by
    rw [←lh, turn_plus_comm]
    exact fun E => P.pivot_ne_zero (pivot1.trans (turn_inj k E))
  have n0 : 0<N := Nat.lcm_pos (by omega) (by omega)
  have move (x : Pos l d m) :
      coreTurn 1 (coreTurn (k+(N-1)) x)=coreTurn k x := by
    rw [coreTurn_add,show k+(N-1)+1=k+N by omega,←coreTurn_add]
    exact coreTurn_period _
  have Lslide (x : L l) : turn (turn x (k+(N-1))) 1=turn x k :=
    Pos.long.inj (move (.long x))
  have Sslide (x : S d) : turn (turn x 1) (k+(N-1))=turn x k := by
    rw [turn_plus_comm]
    exact Pos.short.inj (move (.short x))
  have cancel (x : L l) : turn (turn x k) (N-k)=x := by
    obtain ⟨eq,_⟩ := turn_anchor h (Nat.dvd_lcm_left (l+1) (d+1)) K lh
    exact eq x
  have Long (x : L l) : Y (.long x)=
      if turn (P.perm.invFun x) k=h then a else if turn (P.perm.invFun x) k=turn h 1
        then T (.short j) else T (.long (turn (P.perm.invFun x) k)) := by
    change (if turn (P.perm.invFun (turn (turn (turn x (k+(N-1))) 1) (N-k))) k=h then a
      else if turn (P.perm.invFun (turn (turn (turn x (k+(N-1))) 1) (N-k))) k=turn h 1
        then T (.short j) else T (.long (turn (P.perm.invFun (turn (turn (turn x (k+(N-1))) 1) (N-k))) k)))=_
    rw [Lslide,cancel]
  have Short (x : S d) : Y (.short (turn x 1))=Z (.short (turn x k)) := by
    change Z (.short (turn (turn x 1) (k+(N-1))))=_
    rw [Sslide]
  have x0 : Y (.long 0)=a := by
    have f : P.perm.invFun 0=0 := by
      simpa only [P.fixes_zero] using P.perm.left_inv 0
    rw [Long,f,lh,if_pos rfl]
  have pv (V : L l) (v0 : V≠0) (vp : V≠P.pivot) :
      turn V k≠h ∧ turn V k≠turn h 1 := by
    rw [←lh,turn_plus_comm,←pivot1]
    exact ⟨fun E => v0 (turn_inj _ E),fun E => vp (turn_inj _ E)⟩
  have pvpos : turn P.pivot k=turn h 1 := by rw [pivot1,turn_plus_comm,lh]
  have s0 : Y (tiedShort l d m)=T (.long (turn h 1)) := by
    change Y (.short (turn 0 (tau d)))=_
    rw [t1,Short,sj]
    simp [Z,twistedInverse,swapInverse]
  have dq : turn (dup l d) k=turn j 2 := by
    change turn (turn (0:S d) (q l d)) k=_
    rw [q2,turn_plus_comm,sj]
  have dc : turn (splice l d) k=turn j 1 := by
    change turn (turn (0:S d) (offset l d)) k=_
    rw [o1,turn_plus_comm,sj]
  have f0 : Y (freeShort l d m)=b := by
    change Y (.short (turn (dup l d) (tau d)))=_
    rw [t1,Short,dq]
    simp [Z,twistedInverse,swapInverse,neq.2.1]
  have E : back P Y=U := by
    funext x
    change Y (gate P x)=T (coreTurn k x)
    cases x with
    | finish => exact Yc.2.trans C.1.symm
    | dead => exact Yc.2.trans C.2.symm
    | long u =>
      change Y (gate P (.long u))=T (.long (turn u k))
      by_cases u0 : u=0
      · rw [u0,gate,if_pos rfl,lh,h0]
        exact Yc.1
      by_cases up : u=P.pivot
      · rw [gate,if_neg u0,if_pos up,show Y (.short (turn 0 (tau d)))=T (.long (turn h 1)) from s0,up,pvpos]
      · rw [gate,if_neg u0,if_neg up,Long,P.perm.left_inv,if_neg (pv u u0 up).1,if_neg (pv u u0 up).2]
    | short u =>
      change Y (gate P (.short u))=T (.short (turn u k))
      by_cases uq : u=0 ∨ u=dup l d
      · rw [gate,if_pos uq,Long,P.perm.left_inv,pvpos,if_neg pivot_ne,if_pos rfl]
        rcases uq with rfl|rfl
        · rw [sj]
        · rwa [dq]
      by_cases us : u=splice l d
      · rw [gate,if_neg uq,if_pos us,us,dc,chainHead]
        by_cases M : 0<m
        · rw [dif_pos M]
          change Z (.chain ⟨0,M⟩)=_
          simp [Z,twistedInverse,swapInverse]
        · rw [dif_neg M,←turn_add,t1,Short,dc]
          simp [Z,twistedInverse,swapInverse,neq.1,neq.2.2.symm,M]
      · rw [gate,if_neg uq,if_neg us,t1,Short]
        have u0 : turn u k≠j := fun E => uq (Or.inl (turn_inj _ (E.trans sj.symm)))
        have uD : turn u k≠turn j 2 := fun E => uq (Or.inr (turn_inj _ (E.trans dq.symm)))
        have uS : turn u k≠turn j 1 := fun E => us (turn_inj _ (E.trans dc.symm))
        simp [Z,twistedInverse,swapInverse,u0,uD,uS]
    | chain u =>
      change Y (nextChain l d u)=T (.chain u)
      by_cases H : u.val+1<m
      · rw [nextChain,dif_pos H]
        change Z (.chain ⟨u.val+1,H⟩)=T (.chain u)
        simp [Z,twistedInverse,swapInverse]
      · rw [nextChain,dif_neg H,←turn_add,t1,Short,dc]
        have M : 0<m := by have := u.isLt; omega
        have U : (⟨m-1,by omega⟩ : Fin m)=u := by apply Fin.ext; have := u.isLt; simp; omega
        have F : Z (.short (turn j 1))=T (.chain ⟨m-1,by omega⟩) := by
          simp [Z,twistedInverse,swapInverse,neq.1,neq.2.2.symm,M]
        rw [F,U]
  refine ⟨E.symm,?_⟩
  constructor
  · have endeq : rotated U (N-k)=T := by
      rw [show U=rotated T k from rfl,rotated_comp,show N-k+k=N by omega]
      exact funext (fun x => congrArg T (coreTurn_period x))
    constructor
    · refine ⟨(pp (k+(N-1))++[false])++pp (N-k),?_⟩
      rw [play_append,play_append,spin_play_eq P Z Zc]
      change play (machine P m) (back P Y) (pp (N-k))=T
      rw [E,spin_play_eq P U C]
      exact endeq
    · intro cap bound R
      have M : CappedCoreRun P m cap Y := .spin R (k+(N-1))
      have B : canonicalPotential (back P Y)≤cap := by
        rw [E]
        simpa only [U,canonical_rotation_conserves] using bound
      exact endeq ▸ CappedCoreRun.spin (E ▸ CappedCoreRun.merge M B) (N-k)
  · have F := ordinary_potential_flux P hd Y Yc
    rw [E,x0,f0,s0,canonical_rotation_conserves] at F
    change canonicalPotential T+2*bitCount a+bitCount b=_
      at F
    -- The potential of the rotated predecessor is the normalized one.
    exact F.trans (by rw [canonical_rotation_conserves Z (k+(N-1))])



theorem twistedInverse_actual (P : Spec l d)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d)
    (k : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (h0 : T (.long h)=false) (tie : T (.short j)=T (.short (turn j 2))) (a b : Bool) :
    CappedBackStep P T (twistedInverse P T k h j a b) ∧
    canonicalPotential T+2*bitCount a+bitCount b =
      canonicalPotential (twistedInverse P T k h j a b)+bitCount (T (.long (turn h 1))) := by
  exact (twistedInverse_actual_explicit P pivot1 q2 hd T C h j k K lh sj h0 tie a b).2

def PreservesLongParity (P : Spec l d) : Prop :=
  ∀ x : L l, (P.perm.toFun x).val%2=x.val%2

private noncomputable def turnPerm (n k : Nat) : Equiv.Perm (Fin (n+1)) :=
  Equiv.ofBijective (fun u => turn u k)
    ⟨fun _ _ E => turn_inj k E,Finite.surjective_of_injective (fun _ _ E => turn_inj k E)⟩

noncomputable def longPullEquiv (P : Spec l d) (k : Nat) : Equiv.Perm (L l) :=
  (turnPerm l (1+(Nat.lcm (l+1) (d+1)-k))).trans
    ((Equiv.mk P.perm.toFun P.perm.invFun P.perm.left_inv P.perm.right_inv).symm.trans (turnPerm l k))

theorem longPull_apply (P : Spec l d) (k : Nat) (x : L l) :
    longPullEquiv P k x=pullLong P k (turn x 1) := by
  change turn (P.perm.invFun (turn x (1+(Nat.lcm (l+1) (d+1)-k)))) k=_
  rw [←turn_add]
  rfl

theorem longPull_phase (P : Spec l d) (pres : PreservesLongParity P)
    (q2 : q l d=2) (k : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (x : L l) :
    (longPullEquiv P k x).val%2=(x.val+1)%2 := by
  let N := Nat.lcm (l+1) (d+1)
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have ND : N%2=0 := Nat.mod_eq_zero_of_dvd (evL.trans (Nat.dvd_lcm_left _ _))
  have inv (u : L l) : (P.perm.invFun u).val%2=u.val%2 := by
    simpa [P.perm.right_inv] using (pres (P.perm.invFun u)).symm
  change (turn (P.perm.invFun (turn x (1+(N-k)))) k).val%2=_
  have E := mod_turn (P.perm.invFun (turn x (1+(N-k)))) k evL
  have K' := mod_turn x (1+(N-k)) evL
  rw [E,←Nat.mod_add_mod,inv,K',Nat.mod_add_mod]
  omega

theorem twisted_long_formula (P : Spec l d) (k : Nat) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (a b : Bool) (x : L l) :
    twistedInverse P T k h j a b (.long x)=
      if longPullEquiv P k x=h then a else if longPullEquiv P k x=turn h 1
      then row T j else T (.long (longPullEquiv P k x)) := by
  rw [longPull_apply]
  rfl

/-- Exact long-row balance at an aligned 00 long boundary. The only hole
that may disappear is the old pivot neighbor when the short tie is 11. -/
theorem twisted_hole_iff (P : Spec l d) (k : Nat) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (h0 : T (.long h)=false)
    (h1 : T (.long (turn h 1))=false) (hl : 0<l) (x : L l) :
    twistedInverse P T k h j false false (.long x)=false ↔
      T (.long (longPullEquiv P k x))=false ∧
        (row T j=false ∨ longPullEquiv P k x≠turn h 1) := by
  rw [twisted_long_formula]
  by_cases A : longPullEquiv P k x=h
  · rw [A,if_pos rfl,h0]
    simp [Ne.symm (boundary_points_ne hl h)]
  by_cases B : longPullEquiv P k x=turn h 1
  · rw [if_neg A,if_pos B,B,h1]
    simp
  · rw [if_neg A,if_neg B]
    simp [B]

def longHoles (T : Mask (Pos l d m)) (r : Nat) : Finset (L l) :=
  Finset.univ.filter (fun x => T (.long x)=false ∧ x.val%2=r)

@[simp] theorem mem_longHoles (T : Mask (Pos l d m)) (r : Nat) (x : L l) :
    x∈longHoles T r ↔ T (.long x)=false ∧ x.val%2=r := by
  simp [longHoles]

theorem twisted_hole_image (P : Spec l d) (pres : PreservesLongParity P)
    (q2 : q l d=2) (k : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (h0 : T (.long h)=false) (h1 : T (.long (turn h 1))=false)
    (hl : 0<l) (r : Nat) (hr : r<2) :
    (longHoles (twistedInverse P T k h j false false) r).image (longPullEquiv P k) =
      if row T j=false then longHoles T ((r+1)%2)
      else (longHoles T ((r+1)%2)).erase (turn h 1) := by
  classical
  ext x
  let e := longPullEquiv P k
  have parity (u : L l) : (e u).val%2=(r+1)%2 ↔ u.val%2=r := by
    rw [longPull_phase P pres q2 k K]
    omega
  have index (u : L l) :
      u∈longHoles (twistedInverse P T k h j false false) r ↔
        e u∈(if row T j=false then longHoles T ((r+1)%2)
        else (longHoles T ((r+1)%2)).erase (turn h 1)) := by
    rw [mem_longHoles,twisted_hole_iff P k h j T h0 h1 hl]
    by_cases A : row T j=false
    · rw [if_pos A,mem_longHoles,parity]
      simp [A,e]
    · rw [if_neg A,Finset.mem_erase,mem_longHoles,parity]
      simp [A,e,and_comm,and_left_comm]
  constructor
  · intro H
    obtain ⟨u,U,rfl⟩ := Finset.mem_image.1 H
    exact (index u).1 U
  · intro H
    exact Finset.mem_image.2 ⟨e.symm x,(index _).2 (by simpa only [e.apply_symm_apply] using H),e.apply_symm_apply x⟩

theorem twisted_hole_card (P : Spec l d) (pres : PreservesLongParity P)
    (q2 : q l d=2) (k : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (h0 : T (.long h)=false) (h1 : T (.long (turn h 1))=false)
    (hl : 0<l) (r : Nat) (hr : r<2) :
    (longHoles (twistedInverse P T k h j false false) r).card =
      (if row T j=false then longHoles T ((r+1)%2)
       else (longHoles T ((r+1)%2)).erase (turn h 1)).card := by
  classical
  rw [←twisted_hole_image P pres q2 k K h j T h0 h1 hl r hr,
    Finset.card_image_of_injective _ (longPullEquiv P k).injective]


theorem twisted_short_eq (P : Spec l d) (T : Mask (Pos l d m)) (k : Nat)
    (h : L l) (j : S d) (b : Bool) (x : S d) :
    row (twistedInverse P T k h j false b) x=row (swapInverse T h j false b) x := rfl

private theorem same_after_pull (P : Spec l d) (pres : PreservesLongParity P)
    (q2 : q l d=2) (k : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (u : L l) :
    ((longPullEquiv P k).symm u).val%2=(u.val+1)%2 := by
  have E := longPull_phase P pres q2 k K ((longPullEquiv P k).symm u)
  rw [Equiv.apply_symm_apply] at E
  omega

theorem parity_aligned_boundary_descent (P : Spec l d) (pres : PreservesLongParity P)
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
      ∃ k, k≤Nat.lcm (l+1) (d+1) ∧ let X := twistedInverse P T k h j false false
      CappedBackStep P T X ∧ canonicalPotential X+1=canonicalPotential T := by
    have pa : h.val≡j.val [MOD q l d] := by rw [q2]; exact Q.trans J.symm
    obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 pa
    have B := twistedInverse_actual P pivot1 q2 hd T C h j k (by omega) lh sj h0 E false false
    have R := B.2
    simp [bitCount,h1] at R
    exact ⟨k,by omega,B.1,R.symm⟩
  by_cases Z : ∃ j, Same j r ∧ row T j=false ∧ row T (turn j 2)=false
  · obtain ⟨j,J,A,B,w,W,F⟩ := choose_safe_zero eD hg r (row T) Z
    obtain ⟨k,K,back,wp⟩ := prepare j J (A.trans B.symm)
    let Y := twistedInverse P T k h j false false
    let x := (longPullEquiv P k).symm (turn h 1)
    have hole : Y (.long x)=false := by
      dsimp only [Y,x]
      rw [twisted_long_formula,Equiv.apply_symm_apply,if_neg (boundary_points_ne hl h),if_pos rfl,A]
    have par : x.val%2=w.val%2 := by
      have E := same_after_pull P pres q2 k K (turn h 1)
      have E0 := mod_turn h 1 eL
      unfold Same at W
      change ((longPullEquiv P k).symm (turn h 1)).val%2=w.val%2
      omega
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
    obtain ⟨k,K,back,wp⟩ := prepare j J (A.trans B.symm)
    let Y := twistedInverse P T k h j false false
    let x := (longPullEquiv P k).symm h
    have hole : Y (.long x)=false := by
      dsimp only [Y,x]
      rw [twisted_long_formula,Equiv.apply_symm_apply,if_pos rfl]
    have par : x.val%2=(turn w 1).val%2 := by
      have E := same_after_pull P pres q2 k K h
      change x.val%2=(turn w 1).val%2
      rw [E,mod_turn _ _ eD]
      unfold Same at W
      omega
    have F' : row Y (turn w 1)=row Y (turn (turn w 1) 2) := by
      dsimp only [Y]
      rw [twisted_short_eq,twisted_short_eq]
      exact splice_pair_actual T h j w eD m0 (W.trans J.symm) F
    exact ⟨Y,back,⟨rfl,rfl⟩,short_tie_at Y q2 x (turn w 1) par hole F',wp⟩

/-- A larger hole population than the opposite parity forces a 01
boundary in that phase, independently of the arrangement of the holes. -/
theorem long_boundary_by_count (T : Mask (Pos l d m)) (evL : 2∣l+1)
    (r : Nat) (hr : r<2)
    (count : (longHoles T ((r+1)%2)).card < (longHoles T r).card) :
    ∃ h : L l, h.val%2=r ∧ T (.long h)=false ∧ T (.long (turn h 1))=true := by
  classical
  by_contra! N
  have sub : (longHoles T r).image (fun x => turn x 1) ⊆ longHoles T ((r+1)%2) := by
    intro x V
    obtain ⟨u,U,rfl⟩ := Finset.mem_image.1 V
    obtain ⟨hole,P⟩ := (mem_longHoles T r u).1 U
    refine (mem_longHoles T _ _).2 ⟨Bool.eq_false_iff.2 (N u P hole),?_⟩
    rw [mod_turn _ _ evL,←Nat.mod_add_mod,P]
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ H => turn_inj 1 H)] at le
  omega

private theorem aligned_by_count (T : Mask (Pos l d m)) (evL : 2∣l+1) (j : S d)
    (tie : row T j=row T (turn j 2))
    (N : (longHoles T ((j.val%2+1)%2)).card < (longHoles T (j.val%2)).card) :
    AlignedLongBoundary T := by
  obtain ⟨x,Q,X0,X1⟩ := long_boundary_by_count T evL (j.val%2) (by omega) N
  exact ⟨x,j,Q,X0,X1,tie⟩

theorem both_ties_make_boundary (T : Mask (Pos l d m)) (D : 2∣d+1)
    (j w : S d) (W : Same w j) (t1 : row T j=row T (turn j 2))
    (t2 : row T (turn w 1)=row T (turn (turn w 1) 2))
    (N : ∃ x : L l, T (.long x)=false) (O : ∃ x : L l, T (.long x)=true) :
    AlignedLongBoundary T := by
  obtain ⟨h,H0,H1⟩ := boundary_cycle_exists T N O
  by_cases P : h.val%2=j.val%2
  · exact ⟨h,j,P,H0,H1,t1⟩
  · have Q : h.val%2=(turn w 1).val%2 := by rw [mod_turn _ _ D]; unfold Same at W; omega
    exact ⟨h,turn w 1,Q,H0,H1,t2⟩

/-- A zero-long-successor gate exchanges the two parity hole populations;
if the short pair is 11, one hole vanishes in the active parity after exchange. -/
theorem parity_plateau_step (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d)
    (par : h.val%2=j.val%2) (h0 : T (.long h)=false) (h1 : T (.long (turn h 1))=false)
    (tie : row T j=row T (turn j 2)) :
    ∃ k, k≤Nat.lcm (l+1) (d+1) ∧ let Y := twistedInverse P T k h j false false
      CappedBackStep P T Y ∧ CoreOnly Y ∧ canonicalPotential Y=canonicalPotential T ∧
      row Y j=row Y (turn j 2) ∧
      Y (.long ((longPullEquiv P k).symm h))=false ∧
      ((∃ x : L l, T (.long x)=true) → ∃ x : L l, Y (.long x)=true) ∧
      (longHoles Y (j.val%2)).card+bitCount (row T j)=(longHoles T ((j.val%2+1)%2)).card ∧
      (longHoles Y ((j.val%2+1)%2)).card=(longHoles T (j.val%2)).card := by
  classical
  have eL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have hl : 0<l := by
    by_contra! F
    have z : l=0 := by omega
    subst l
    simp at eL
  have pa : h.val≡j.val [MOD q l d] := by rw [q2]; exact par
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 pa
  let Y := twistedInverse P T k h j false false
  have B := twistedInverse_actual P pivot1 q2 hd T C h j k (by omega) lh sj h0 tie false false
  have W := B.2
  simp [h1,bitCount] at W
  have jt : row Y j=row Y (turn j 2) := by
    dsimp only [Y]
    rw [twisted_short_eq,twisted_short_eq]
    exact keep_active_tie T h j h1 D4
  have hole : Y (.long ((longPullEquiv P k).symm h))=false := by
    dsimp only [Y]
    rw [twisted_long_formula,Equiv.apply_symm_apply,if_pos rfl]
  have occupied : (∃ x : L l, T (.long x)=true) → ∃ x : L l, Y (.long x)=true := by
    rintro ⟨x,X⟩
    refine ⟨(longPullEquiv P k).symm x,?_⟩
    change twistedInverse P T k h j false false (.long ((longPullEquiv P k).symm x))=true
    rw [twisted_long_formula,Equiv.apply_symm_apply]
    have n₀ : x≠h := fun E => by rw [E,h0] at X; contradiction
    have n₁ : x≠turn h 1 := fun E => by rw [E,h1] at X; contradiction
    rwa [if_neg n₀,if_neg n₁]
  have C₁ := twisted_hole_card P pres q2 k (by omega) h j T h0 h1 hl (j.val%2) (by omega)
  have C₂ := twisted_hole_card P pres q2 k (by omega) h j T h0 h1 hl ((j.val%2+1)%2) (by omega)
  have phase : (turn h 1).val%2=(j.val%2+1)%2 := by rw [mod_turn _ _ eL,←Nat.mod_add_mod,par]
  have nphase : (turn h 1).val%2≠j.val%2 := by rw [phase]; omega
  have pos : turn h 1∈longHoles T ((j.val%2+1)%2) := (mem_longHoles _ _ _).2 ⟨h1,phase⟩
  have infold : (((j.val%2+1)%2+1)%2)=j.val%2 := by omega
  rw [infold] at C₂
  have zero : turn h 1∉longHoles T (j.val%2) := fun H => nphase ((mem_longHoles _ _ _).1 H).2
  have out₁ : (longHoles Y (j.val%2)).card+bitCount (row T j)=(longHoles T ((j.val%2+1)%2)).card := by
    cases E : row T j with
    | false => simpa [E,bitCount] using C₁
    | true =>
      have H := Finset.card_pos.2 ⟨turn h 1,pos⟩
      rw [E,if_neg (by decide : ¬true=false),Finset.card_erase_of_mem pos] at C₁
      simp only [E,bitCount,ite_true]
      change (longHoles Y (j.val%2)).card=(longHoles T ((j.val%2+1)%2)).card-1 at C₁
      omega
  have out₂ : (longHoles Y ((j.val%2+1)%2)).card=(longHoles T (j.val%2)).card := by
    by_cases U : row T j=false <;> simpa [U,Finset.erase_eq_of_notMem zero] using C₂
  exact ⟨k,by omega,B.1,⟨rfl,rfl⟩,W.symm,jt,hole,occupied,out₁,out₂⟩


private def EqualAlignment (P : Spec l d) (T : Mask (Pos l d m)) : Prop :=
  ∃ Y, CappedBackStep P T Y ∧ CoreOnly Y ∧ AlignedLongBoundary Y ∧
    canonicalPotential Y=canonicalPotential T

private theorem route_chain (P : Spec l d) {T Y : Mask (Pos l d m)}
    (B : CappedBackStep P T Y) (E : canonicalPotential Y=canonicalPotential T)
    (R : EqualAlignment P Y) : EqualAlignment P T := by
  obtain ⟨X,A,C,L,F⟩ := R
  exact ⟨X,⟨BackStep.trans P B.1 A.1,fun cap H G => B.2 cap H (A.2 cap (E.symm ▸ H) G)⟩,
    C,L,F.trans E⟩

private theorem le_without_aligned (T : Mask (Pos l d m)) (evL : 2∣l+1)
    (j : S d) (tie : row T j=row T (turn j 2)) (no : ¬AlignedLongBoundary T) :
    (longHoles T (j.val%2)).card≤(longHoles T ((j.val%2+1)%2)).card :=
  Nat.le_of_not_gt (fun I => no (aligned_by_count T evL j tie I))

private theorem exchange_zero_excess (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (j : S d)
    (J0 : row T j=false) (J2 : row T (turn j 2)=false)
    (excess : (longHoles T (j.val%2)).card < (longHoles T ((j.val%2+1)%2)).card)
    (hasHole : 0<(longHoles T (j.val%2)).card) : EqualAlignment P T := by
  by_cases yes : AlignedLongBoundary T
  · exact ⟨T,⟨⟨[],rfl⟩,fun _ _ R => R⟩,C,yes,rfl⟩
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  obtain ⟨h,f⟩ := Finset.card_pos.1 hasHole
  obtain ⟨h0,p⟩ := (mem_longHoles T _ _).1 f
  have h1 : T (.long (turn h 1))=false :=
    Bool.eq_false_iff.2 (fun A => yes ⟨h,j,p,h0,A,J0.trans J2.symm⟩)
  obtain ⟨k,_,B,YC,W,JT,_,_,A₁,A₂⟩ :=
    parity_plateau_step P pres pivot1 q2 D4 hd T C h j p h0 h1 (J0.trans J2.symm)
  let Y := twistedInverse P T k h j false false
  simp only [bitCount,J0,Bool.false_eq_true,if_false,Nat.add_zero] at A₁
  have YI : (longHoles Y ((j.val%2+1)%2)).card<(longHoles Y (j.val%2)).card := by
    change (longHoles (twistedInverse P T k h j false false) ((j.val%2+1)%2)).card<
       (longHoles (twistedInverse P T k h j false false) (j.val%2)).card
    rw [A₂,A₁]
    exact excess
  exact ⟨Y,B,YC,aligned_by_count Y evL j JT YI,W⟩

private theorem plateau_two_ties (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (nonempty : ∃ x, T (.long x)=true)
    (h : L l) (j w : S d) (par : h.val%2=j.val%2) (W : Same w j)
    (h0 : T (.long h)=false) (h1 : T (.long (turn h 1))=false)
    (J : row T j=row T (turn j 2))
    (opp : put (oppositeRow T) j (tailBit T m0) w=
      put (oppositeRow T) j (tailBit T m0) (turn w 2)) :
    EqualAlignment P T := by
  have eD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  obtain ⟨k,K,B,YC,W',J',hole,occ,_,_⟩ := parity_plateau_step P pres pivot1 q2 D4 hd T C h j par h0 h1 J
  let Y := twistedInverse P T k h j false false
  have opp' : row Y (turn w 1)=row Y (turn (turn w 1) 2) := by
    dsimp only [Y]
    rw [twisted_short_eq,twisted_short_eq]
    exact splice_pair_actual T h j w eD m0 W opp
  exact ⟨Y,B,YC,both_ties_make_boundary Y eD j w W J' opp' ⟨_,hole⟩ (occ nonempty),W'⟩

/-- With two or more holes in at least one long parity, every locally good
nonempty-long mask reaches an aligned boundary without increasing potential.
This allows genuine long rearrangements, not just identity rotations. -/
theorem parity_create_aligned_many_holes (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (loc : HasLocalPhase T)
    (nonempty : ∃ x : L l, T (.long x)=true)
    (large : 2≤(longHoles T 0).card ∨ 2≤(longHoles T 1).card) :
    EqualAlignment P T := by
  by_cases yes : AlignedLongBoundary T
  · exact ⟨T,⟨⟨[],rfl⟩,fun _ _ R => R⟩,C,yes,rfl⟩
  have eL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have eD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right (l+1) (d+1)
  obtain ⟨h,r,P₀,h0,tie⟩ := find_tie_at T q2 loc
  have h1 (j : S d) (J : Same j r) (E : row T j=row T (turn j 2)) :
      T (.long (turn h 1))=false :=
    Bool.eq_false_iff.2 (fun B => yes ⟨h,j,P₀.trans J.symm,h0,B,E⟩)
  have bound := le_without_aligned T eL r tie yes
  have pos : 0<(longHoles T (r.val%2)).card :=
    Finset.card_pos.2 ⟨h,(mem_longHoles _ _ _).2 ⟨h0,P₀⟩⟩
  have both (j w : S d) (J : Same j r) (W : Same w r) (E : row T j=row T (turn j 2))
      (G : put (oppositeRow T) j (tailBit T m0) w=
        put (oppositeRow T) j (tailBit T m0) (turn w 2)) :
      EqualAlignment P T :=
    plateau_two_ties P pres pivot1 q2 D4 hd m0 T C nonempty h j w (P₀.trans J.symm)
      (W.trans J.symm) h0 (h1 j J E) E G
  by_cases Z : ∃ j, Same j r ∧ row T j=false ∧ row T (turn j 2)=false
  · by_cases I : (longHoles T (r.val%2)).card < (longHoles T ((r.val%2+1)%2)).card
    · obtain ⟨j,J,J0,J2⟩ := Z
      obtain ⟨i,N⟩ := (show ∃ i : L l, i∈longHoles T (r.val%2) from Finset.card_pos.1 pos)
      exact exchange_zero_excess P pres pivot1 q2 D4 hd T C j J0 J2 (by rwa [J]) (by rwa [J])
    · by_cases eleven : ∃ j, Same j r ∧ row T j=true ∧ row T (turn j 2)=true
      · obtain ⟨j,J,J0,J2⟩ := eleven
        change j.val%2=r.val%2 at J
        have before : (longHoles T (j.val%2)).card=(longHoles T ((j.val%2+1)%2)).card := by
          have e : (longHoles T (r.val%2)).card=(longHoles T ((r.val%2+1)%2)).card := by omega
          simpa only [J] using e
        have big : 2≤(longHoles T (j.val%2)).card := by
          have z : j.val%2=0 ∨ j.val%2=1 := by omega
          rcases z with z|z
          · rw [z] at before ⊢
            rcases large with A|B
            · exact A
            · rw [before]; exact B
          · rw [z] at before ⊢
            rcases large with A|B
            · rw [before]; exact A
            · exact B
        obtain ⟨k,K,M,YC,W,jt,_,_,E₁,E₂⟩ := parity_plateau_step P pres pivot1 q2 D4 hd T C h j
          (P₀.trans J.symm) h0 (h1 j J (J0.trans J2.symm)) (J0.trans J2.symm)
        let Y := twistedInverse P T k h j false false
        have jt0 : row Y j=false := by
          dsimp only [Y]
          rw [twisted_short_eq]
          change (swapInverse T h j false false) (.short j)=false
          simpa [swapInverse] using h1 j J (J0.trans J2.symm)
        have jt2 : row Y (turn j 2)=false := jt.symm.trans jt0
        change (longHoles Y (j.val%2)).card+bitCount (row T j)=(longHoles T ((j.val%2+1)%2)).card at E₁
        change (longHoles Y ((j.val%2+1)%2)).card=(longHoles T (j.val%2)).card at E₂
        simp only [J0,bitCount,ite_true] at E₁
        have excess : (longHoles Y (j.val%2)).card < (longHoles Y ((j.val%2+1)%2)).card := by omega
        have has : 0<(longHoles Y (j.val%2)).card := by omega
        exact route_chain P M W (exchange_zero_excess P pres pivot1 q2 D4 hd Y YC j jt0 jt2 excess has)
      · have no (x : S d) (X : Same x r) (A : (!row T x)=false) :
            (!row T (turn x 2))=true := by
          apply Bool.eq_true_of_not_eq_false
          intro B
          have a : row T x=true := by cases E : row T x <;> simp_all
          have b : row T (turn x 2)=true := by cases E : row T (turn x 2) <;> simp_all
          exact eleven ⟨x,X,a,b⟩
        obtain ⟨j,J,A,B⟩ := Z
        obtain ⟨z,X,Q,R,w,W,E⟩ := splice_retains_eq D4 (by omega) r
          (fun z => !row T z) (oppositeRow T) (tailBit T m0) no
          ⟨j,J,by simp [A],by simp [B]⟩
        have Q' : row T z=false := by cases E : row T z <;> simp_all
        have R' : row T (turn z 2)=false := by cases E : row T (turn z 2) <;> simp_all
        exact both z w X W (Q'.trans R'.symm) E
  · have no (x : S d) (X : Same x r) (A : row T x=false) :
        row T (turn x 2)=true := Bool.eq_true_of_not_eq_false (fun B => Z ⟨x,X,A,B⟩)
    have A : row T r=true := Bool.eq_true_of_not_eq_false (fun K => Z ⟨r,rfl,K,tie.symm.trans K⟩)
    obtain ⟨j,J,J0,J2,w,W,E⟩ := splice_retains_eq D4 (by omega) r
      (row T) (oppositeRow T) (tailBit T m0) no ⟨r,rfl,A,tie.symm.trans A⟩
    exact both j w J W (J0.trans J2.symm) E

/-- Main non-increasing branch for parity-preserving rearrangements.
At most two conservative moves are followed by one strict move. -/
theorem parity_nonempty_long_many_holes_descent (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (loc : HasLocalPhase T)
    (nonempty : ∃ x : L l, T (.long x)=true)
    (large : 2≤(longHoles T 0).card ∨ 2≤(longHoles T 1).card) :
    ∃ X, CappedBackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
      canonicalPotential X+1=canonicalPotential T := by
  obtain ⟨Y,B,YC,H,E⟩ := parity_create_aligned_many_holes P pres pivot1 q2 D4 hd m0 T C loc nonempty large
  obtain ⟨X,A,XC,XL,R⟩ := parity_aligned_boundary_descent P pres pivot1 q2 D4 hd m0 Y YC H
  exact ⟨X,⟨BackStep.trans P B.1 A.1,fun cap H R => B.2 cap H (A.2 cap (E.symm ▸ H) R)⟩,XC,XL,R.trans E⟩


/-- Among nonempty-long masks, the alignment and many-hole lemmas leave
only masks with exactly two consecutive long holes. The characterization
itself uses no assumption on the permutation. -/
theorem residual_long_boundary_is_adjacent_pair (q2 : q l d=2) (T : Mask (Pos l d m))
    (loc : HasLocalPhase T) (no : ¬AlignedLongBoundary T)
    (small0 : (longHoles T 0).card≤1) (small1 : (longHoles T 1).card≤1) :
    ∃ (h : L l) (j : S d), h.val%2=j.val%2 ∧ row T j=row T (turn j 2) ∧
      ∀ x : L l, T (.long x)=false ↔ x=h ∨ x=turn h 1 := by
  obtain ⟨h,j,P,A,J⟩ := find_tie_at T q2 loc
  have B : T (.long (turn h 1))=false :=
    Bool.eq_false_iff.2 (fun E => no ⟨h,j,P,A,E,J⟩)
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left (l+1) (d+1)
  have diff := switch_step h evL
  have small (z : L l) : (longHoles T (z.val%2)).card≤1 := by
    have Z : z.val%2=0 ∨ z.val%2=1 := by omega
    rcases Z with Z|Z <;> rw [Z] <;> assumption
  refine ⟨h,j,P,J,fun x => ⟨?_,?_⟩⟩
  · intro Q
    by_cases S : x.val%2=h.val%2
    · left
      exact (Finset.card_le_one_iff.1 (small h)) ((mem_longHoles _ _ _).2 ⟨Q,S⟩)
        ((mem_longHoles _ _ _).2 ⟨A,rfl⟩)
    · right
      have E : x.val%2=(turn h 1).val%2 := by omega
      exact (Finset.card_le_one_iff.1 (small (turn h 1))) ((mem_longHoles _ _ _).2 ⟨Q,E⟩)
        ((mem_longHoles _ _ _).2 ⟨B,rfl⟩)
  · rintro (rfl|rfl)
    · exact A
    · exact B

end ReversalFormal.GeneralGates
