import ReversalFormal.FixedCosetObstruction

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_period turn_zero pp)
open ReversalFormal.TopBand (bitCount)
open scoped BigOperators

def pivotSwap (P : Spec l d) (T : Mask (Pos l d m)) (h : L l) (j : S d) (a b : Bool) : Mask (Pos l d m)
  | .long x =>
    let u := turn x P.pivot.val
    if u=h then a else if u=turn h P.pivot.val then T (.short j) else T (.long u)
  | .short x =>
    if x=j then T (.long (turn h P.pivot.val)) else if x=turn j 2 then b else if x=turn j 1 then
      if H : 0<m then T (.chain ⟨m-1,by omega⟩) else T (.short x)
    else T (.short x)
  | .chain x => if H : x.val=0 then T (.short (turn j 1))
      else T (.chain ⟨x.val-1,by have := x.isLt; omega⟩)
  | _ => false

def pivotInverse (P : Spec l d) (T : Mask (Pos l d m)) (k : Nat)
    (h : L l) (j : S d) (a b : Bool) : Mask (Pos l d m)
  | .long x =>
    let u := pullLong P k (turn x P.pivot.val)
    if u=h then a else if u=turn h P.pivot.val then T (.short j) else T (.long u)
  | x => pivotSwap P T h j a b x

/-- No assertion that t generates the long cycle, or even all rotations. -/
theorem odd_pivot_translation (P : Spec l d) (odd : P.pivot.val%2=1) (q2 : q l d=2)
    (hd : 3*q l d≤d+1) :
    ∃ t<Nat.lcm (l+1) (d+1), turn 0 t=P.pivot ∧ turn (0:S d) t=turn 0 1 := by
  apply (phase_iff _ _).1
  rw [←q,q2]
  have v : (turn (0:S d) 1).val=1 := by
    change (0+1)%(d+1)=1
    simp [Nat.mod_eq_of_lt (show 1<d+1 by omega)]
  rw [v]
  exact odd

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

theorem pivotInverse_actual_explicit (P : Spec l d)
    (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (t : Nat) (tN : t<Nat.lcm (l+1) (d+1))
    (tl : turn (0:L l) t=P.pivot) (ts : turn (0:S d) t=turn 0 1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d)
    (k : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (sj : turn 0 k=j)
    (h0 : T (.long h)=false) (tie : T (.short j)=T (.short (turn j 2))) (a b : Bool) :
    rotated T k = back P (rotated (pivotInverse P T k h j a b) (k+(Nat.lcm (l+1) (d+1)-t))) ∧
    CappedBackStep P T (pivotInverse P T k h j a b) ∧
    canonicalPotential T+2*bitCount a+bitCount b =
      canonicalPotential (pivotInverse P T k h j a b)+bitCount (T (.long (turn h P.pivot.val))) := by
  let N := Nat.lcm (l+1) (d+1)
  let Z := pivotInverse P T k h j a b
  let Y := rotated Z (k+(N-t))
  let U := rotated T k
  have Zc : CoreOnly Z := ⟨rfl,rfl⟩
  have Yc : CoreOnly Y := Zc
  have t1 : tau d=1 := by unfold tau; rw [if_neg (by omega : d+1≠3)]
  have o1 : offset l d=1 := by simp [offset,q2]
  have neq := swap_phase_turn_ne j (by omega)
  have pv0 : turn (0:L l) P.pivot.val=P.pivot := CoprimeThree.turn_start P.pivot
  have pvpos : turn P.pivot k=turn h P.pivot.val := calc
    turn P.pivot k=turn (turn 0 P.pivot.val) k := congrArg (fun x : L l => turn x k) pv0.symm
    _=turn h P.pivot.val := by rw [turn_plus_comm,lh]
  have pivot_ne : turn h P.pivot.val≠h := by
    rw [←pvpos,←lh]
    exact fun E => P.pivot_ne_zero (turn_inj k E)
  have n0 : 0<N := Nat.lcm_pos (by omega) (by omega)
  have move (x : Pos l d m) :
      coreTurn t (coreTurn (k+(N-t)) x)=coreTurn k x := by
    rw [coreTurn_add,show k+(N-t)+t=k+N by omega,←coreTurn_add]
    exact coreTurn_period _
  have tlong (x : L l) : turn x t=turn x P.pivot.val := by
    rw [←CoprimeThree.turn_start x,turn_plus_comm (0:L l) x.val t,
      turn_plus_comm (0:L l) x.val P.pivot.val,tl,pv0]
  have tshort (x : S d) : turn x t=turn x 1 := by
    rw [←CoprimeThree.turn_start x,turn_plus_comm (0:S d) x.val t,
      turn_plus_comm (0:S d) x.val 1,ts]
  have Lslide (x : L l) : turn (turn x (k+(N-t))) P.pivot.val=turn x k := by
    rw [←tlong]
    exact Pos.long.inj (move (.long x))
  have Sslide (x : S d) : turn (turn x 1) (k+(N-t))=turn x k := by
    rw [turn_plus_comm,←tshort]
    exact Pos.short.inj (move (.short x))
  have cancel (x : L l) : turn (turn x k) (N-k)=x := by
    obtain ⟨eq,_⟩ := turn_anchor h (Nat.dvd_lcm_left (l+1) (d+1)) K lh
    exact eq x
  have Long (x : L l) : Y (.long x)=
      if turn (P.perm.invFun x) k=h then a else if turn (P.perm.invFun x) k=turn h P.pivot.val
        then T (.short j) else T (.long (turn (P.perm.invFun x) k)) := by
    change (if turn (P.perm.invFun (turn (turn (turn x (k+(N-t))) P.pivot.val) (N-k))) k=h then a
      else if turn (P.perm.invFun (turn (turn (turn x (k+(N-t))) P.pivot.val) (N-k))) k=turn h P.pivot.val
        then T (.short j) else T (.long (turn (P.perm.invFun (turn (turn (turn x (k+(N-t))) P.pivot.val) (N-k))) k)))=_
    rw [Lslide,cancel]
  have Short (x : S d) : Y (.short (turn x 1))=Z (.short (turn x k)) := by
    change Z (.short (turn (turn x 1) (k+(N-t))))=_
    rw [Sslide]
  have x0 : Y (.long 0)=a := by
    have f : P.perm.invFun 0=0 := by
      simpa only [P.fixes_zero] using P.perm.left_inv 0
    rw [Long,f,lh,if_pos rfl]
  have pv (V : L l) (v0 : V≠0) (vp : V≠P.pivot) :
      turn V k≠h ∧ turn V k≠turn h P.pivot.val := by
    rw [←pvpos,←lh]
    exact ⟨fun E => v0 (turn_inj _ E),fun E => vp (turn_inj _ E)⟩
  have s0 : Y (tiedShort l d m)=T (.long (turn h P.pivot.val)) := by
    change Y (.short (turn 0 (tau d)))=_
    rw [t1,Short,sj]
    simp [Z,pivotInverse,pivotSwap]
  have dq : turn (dup l d) k=turn j 2 := by
    change turn (turn (0:S d) (q l d)) k=_
    rw [q2,turn_plus_comm,sj]
  have dc : turn (splice l d) k=turn j 1 := by
    change turn (turn (0:S d) (offset l d)) k=_
    rw [o1,turn_plus_comm,sj]
  have f0 : Y (freeShort l d m)=b := by
    change Y (.short (turn (dup l d) (tau d)))=_
    rw [t1,Short,dq]
    simp [Z,pivotInverse,pivotSwap,neq.2.1]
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
      · rw [gate,if_neg u0,if_pos up,show Y (.short (turn 0 (tau d)))=T (.long (turn h P.pivot.val)) from s0,up,pvpos]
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
          simp [Z,pivotInverse,pivotSwap]
        · rw [dif_neg M,←turn_add,t1,Short,dc]
          simp [Z,pivotInverse,pivotSwap,neq.1,neq.2.2.symm,M]
      · rw [gate,if_neg uq,if_neg us,t1,Short]
        have u0 : turn u k≠j := fun E => uq (Or.inl (turn_inj _ (E.trans sj.symm)))
        have uD : turn u k≠turn j 2 := fun E => uq (Or.inr (turn_inj _ (E.trans dq.symm)))
        have uS : turn u k≠turn j 1 := fun E => us (turn_inj _ (E.trans dc.symm))
        simp [Z,pivotInverse,pivotSwap,u0,uD,uS]
    | chain u =>
      change Y (nextChain l d u)=T (.chain u)
      by_cases H : u.val+1<m
      · rw [nextChain,dif_pos H]
        change Z (.chain ⟨u.val+1,H⟩)=T (.chain u)
        simp [Z,pivotInverse,pivotSwap]
      · rw [nextChain,dif_neg H,←turn_add,t1,Short,dc]
        have M : 0<m := by have := u.isLt; omega
        have U : (⟨m-1,by omega⟩ : Fin m)=u := by apply Fin.ext; have := u.isLt; simp; omega
        have F : Z (.short (turn j 1))=T (.chain ⟨m-1,by omega⟩) := by
          simp [Z,pivotInverse,pivotSwap,neq.1,neq.2.2.symm,M]
        rw [F,U]
  refine ⟨E.symm,?_⟩
  constructor
  · have endeq : rotated U (N-k)=T := by
      rw [show U=rotated T k from rfl,rotated_comp,show N-k+k=N by omega]
      exact funext (fun x => congrArg T (coreTurn_period x))
    constructor
    · refine ⟨(pp (k+(N-t))++[false])++pp (N-k),?_⟩
      rw [play_append,play_append,spin_play_eq P Z Zc]
      change play (machine P m) (back P Y) (pp (N-k))=T
      rw [E,spin_play_eq P U C]
      exact endeq
    · intro cap bound R
      have M : CappedCoreRun P m cap Y := .spin R (k+(N-t))
      have B : canonicalPotential (back P Y)≤cap := by
        rw [E]
        simpa only [U,canonical_rotation_conserves] using bound
      exact endeq ▸ CappedCoreRun.spin (E ▸ CappedCoreRun.merge M B) (N-k)
  · have F := ordinary_potential_flux P hd Y Yc
    rw [E,x0,f0,s0,canonical_rotation_conserves] at F
    change canonicalPotential T+2*bitCount a+bitCount b=_
      at F
    -- The potential of the rotated predecessor is the normalized one.
    exact F.trans (by rw [canonical_rotation_conserves Z (k+(N-t))])





def prevPivot (P : Spec l d) (u : L l) : L l := turn u (l+1-P.pivot.val)

theorem prevPivot_step (P : Spec l d) (u : L l) : turn (prevPivot P u) P.pivot.val=u := by
  unfold prevPivot
  rw [turn_add,show l+1-P.pivot.val+P.pivot.val=l+1 by have := P.pivot.isLt; omega,turn_period]

theorem pivot_neq_successor (P : Spec l d) (h : L l) : turn h P.pivot.val≠h := by
  intro E
  have F : turn (turn (0:L l) P.pivot.val) h.val=turn (0:L l) h.val := by
    rw [turn_plus_comm, CoprimeThree.turn_start,E]
  exact P.pivot_ne_zero (by simpa only [CoprimeThree.turn_start] using turn_inj _ F)

noncomputable def longPivotEquiv (P : Spec l d) (k : Nat) : Equiv.Perm (L l) :=
  Equiv.ofBijective (fun x => pullLong P k (turn x P.pivot.val)) (by
    have I : Function.Injective (fun x => pullLong P k (turn x P.pivot.val)) := by
      intro x y E
      apply turn_inj P.pivot.val
      apply turn_inj (Nat.lcm (l+1) (d+1)-k)
      have F := congrArg P.perm.toFun (turn_inj k E)
      unfold pullLong at E
      simpa only [P.perm.right_inv] using F
    exact ⟨I,Finite.surjective_of_injective I⟩)

theorem pivot_long_formula (P : Spec l d) (k : Nat) (h : L l) (j : S d)
    (T : Mask (Pos l d m)) (a b : Bool) (x : L l) :
    pivotInverse P T k h j a b (.long x)=
      if longPivotEquiv P k x=h then a else if longPivotEquiv P k x=turn h P.pivot.val
      then row T j else T (.long (longPivotEquiv P k x)) := rfl

theorem pull_at_prevPivot (P : Spec l d) (h : L l) (k : Nat)
    (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) (z : L l) :
    longPivotEquiv P k (prevPivot P (turn (P.perm.toFun z) k))=turn z k := by
  change pullLong P k (turn (prevPivot P (turn (P.perm.toFun z) k)) P.pivot.val)=_
  rw [prevPivot_step,pullLong,
    (turn_anchor h (Nat.dvd_lcm_left (l+1) (d+1)) K lh).1,P.perm.left_inv]

theorem pull_pivot_free (P : Spec l d) (h : L l) (k : Nat)
    (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) :
    longPivotEquiv P k (prevPivot P h)=h := by
  simpa only [P.fixes_zero,lh] using pull_at_prevPivot P h k K lh 0

def pivotCapture (P : Spec l d) (k : Nat) : L l :=
  prevPivot P (turn (P.perm.toFun P.pivot) k)

theorem pull_pivot_captured (P : Spec l d) (h : L l) (k : Nat)
    (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h) :
    longPivotEquiv P k (pivotCapture P k)=turn h P.pivot.val := by
  unfold pivotCapture
  rw [pull_at_prevPivot P h k K lh]
  calc
    turn P.pivot k=turn (turn 0 P.pivot.val) k :=
      congrArg (fun z : L l => turn z k) (CoprimeThree.turn_start P.pivot).symm
    _=turn h P.pivot.val := by rw [turn_plus_comm,lh]

theorem pivotInverse_keeps_all_block_holes (P : Spec l d) (g : Nat) (gL : g∣l+1) (gp : g∣P.pivot.val)
    (perm : PermutesLongCosets P g) (T : Mask (Pos l d m))
    (precondition : AllLongCosetsHaveHole g T)
    (h : L l) (j : S d) (k : Nat) (K : k≤Nat.lcm (l+1) (d+1)) (lh : turn 0 k=h)
    (b : Bool) : AllLongCosetsHaveHole g (pivotInverse P T k h j false b) := by
  have mv (x y : L l) (s : Nat) :
      (turn x s).val%g=(turn y s).val%g ↔ x.val%g=y.val%g := by
    rw [show (turn x s).val%g=(x.val+s)%g from Nat.mod_mod_of_dvd _ gL,
      show (turn y s).val%g=(y.val+s)%g from Nat.mod_mod_of_dvd _ gL]
    exact ⟨fun E => Nat.ModEq.add_right_cancel' s E,fun E => Nat.ModEq.add_right s E⟩
  have mr (x y : L l) :
      (longPivotEquiv P k x).val%g=(longPivotEquiv P k y).val%g ↔ x.val%g=y.val%g := by
    change (turn (P.perm.invFun (turn (turn x P.pivot.val) _)) k).val%g=
      (turn (P.perm.invFun (turn (turn y P.pivot.val) _)) k).val%g ↔ _
    rw [mv,←perm,P.perm.right_inv,P.perm.right_inv,mv,mv]
  intro r
  by_cases E : h.val%g=r.val
  · have V : (prevPivot P h).val%g=r.val := by
      have H : (turn (prevPivot P h) P.pivot.val).val%g=((prevPivot P h).val+P.pivot.val)%g :=
        Nat.mod_mod_of_dvd _ gL
      rw [prevPivot_step,←Nat.add_mod_mod, Nat.mod_eq_zero_of_dvd gp] at H
      simp only [Nat.add_zero,Nat.mod_mod] at H
      exact H.symm.trans E
    refine ⟨prevPivot P h,V,?_⟩
    rw [pivot_long_formula,pull_pivot_free P h k K lh,if_pos rfl]
  · have gg : g≤l+1 := Nat.le_of_dvd (by omega) gL
    let x0 : L l := ⟨r.val,r.isLt.trans_le gg⟩
    let target : Fin g := ⟨(longPivotEquiv P k x0).val%g,Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
    obtain ⟨u,U,U0⟩ := precondition target
    obtain ⟨x,X⟩ := (longPivotEquiv P k).surjective u
    have phase : x.val%g=r.val := ((mr x x0).1 (by rw [X]; exact U)).trans (Nat.mod_eq_of_lt r.isLt)
    have prevRes : (prevPivot P h).val%g=h.val%g := by
      have J : (turn (prevPivot P h) P.pivot.val).val%g=((prevPivot P h).val+P.pivot.val)%g :=
        Nat.mod_mod_of_dvd _ gL
      rw [prevPivot_step,←Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd gp] at J
      simp only [Nat.add_zero,Nat.mod_mod] at J
      exact J.symm
    have nh : longPivotEquiv P k x≠h := by
      intro V
      have J := (mr (prevPivot P h) x).1 (by rw [pull_pivot_free P h k K lh,V])
      exact E (prevRes.symm.trans (J.trans phase))
    have nh' : longPivotEquiv P k x≠turn h P.pivot.val := by
      intro A
      have B : (turn h P.pivot.val).val%g=h.val%g := by
        rw [show (turn h P.pivot.val).val%g=(h.val+P.pivot.val)%g from Nat.mod_mod_of_dvd _ gL,
          ←Nat.add_mod_mod,Nat.mod_eq_zero_of_dvd gp]
        simp only [Nat.add_zero,Nat.mod_mod]
      have J := (mr (prevPivot P h) x).1 (by rw [pull_pivot_free P h k K lh,A,B])
      exact E (prevRes.symm.trans (J.trans phase))
    exact ⟨x,phase,by rw [pivot_long_formula,if_neg nh,if_neg nh',X,U0]⟩

end ReversalFormal.GeneralGates
