import ReversalFormal.CanonicalPotential

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_period turn_zero pp)
open ReversalFormal.TopBand (bitCount)

def swapInverse (T : Mask (Pos l d m)) (h : L l) (j : S d) (a b : Bool) :
    Mask (Pos l d m)
  | .long x =>
      let u := turn x 1
      if u=h then a else if u=turn h 1 then T (.short j) else T (.long u)
  | .short x =>
      if x=j then T (.long (turn h 1))
      else if x=turn j 2 then b
      else if x=turn j 1 then
        if H : 0<m then T (.chain ⟨m-1,by omega⟩) else T (.short x)
      else T (.short x)
  | .chain x =>
      if H : x.val=0 then T (.short (turn j 1))
      else T (.chain ⟨x.val-1,by have := x.isLt; omega⟩)
  | _ => false

theorem swapInverse_core (T : Mask (Pos l d m)) (h : L l) (j : S d) (a b : Bool) :
    CoreOnly (swapInverse T h j a b) := ⟨rfl,rfl⟩

private theorem phase_turn_ne (x : S d) (d3 : 3≤d+1) :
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

theorem spin_play_eq (P : Spec l d) (Y : Mask (Pos l d m)) (C : CoreOnly Y) (k : ℕ) :
    play (machine P m) Y (pp k)=rotated Y k := by
  induction k with
  | zero =>
    funext x
    cases x <;> simp [pp,rotated,coreTurn] <;> rfl
  | succ k ih =>
    rw [show pp (k+1)=pp k++[true] from List.replicate_succ',
      play_append,ih]
    change pre (machine P m) true (rotated Y k)=rotated Y (k+1)
    rw [pre_spin_is_rotated _ _ (show CoreOnly (rotated Y k) from C),rotated_comp,Nat.add_comm]

/-- A genuine inverse program whose internal rotations and gate can be
run at any cap bounding its endpoints. -/
def CappedBackStep (P : Spec l d) (T X : Mask (Pos l d m)) : Prop :=
  BackStep P T X ∧ ∀ cap, canonicalPotential T≤cap →
    CappedCoreRun P m cap X → CappedCoreRun P m cap T

private theorem rotate_period_cancel (T : Mask (Pos l d m)) (k : Nat) :
    rotated (rotated T k) (Nat.lcm (l+1) (d+1)-k%Nat.lcm (l+1) (d+1))=T := by
  rw [rotated_mod T k,rotated_comp]
  let N := Nat.lcm (l+1) (d+1)
  have np : 0<N := Nat.lcm_pos (by omega) (by omega)
  have E : N-k%N+k%N=N := Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ np))
  change rotated T (N-k%N+k%N)=T
  rw [E]
  exact funext (fun x => congrArg T (coreTurn_period x))

theorem CappedBackStep.unrotate (P : Spec l d) (T : Mask (Pos l d m)) (C : CoreOnly T) (k : Nat) :
    CappedBackStep P T (rotated T k) := by
  let k' := Nat.lcm (l+1) (d+1)-k%Nat.lcm (l+1) (d+1)
  have E := rotate_period_cancel T k
  exact ⟨⟨pp k',by rw [spin_play_eq P (rotated T k) C]; exact E⟩,
    fun _ _ R => E ▸ CappedCoreRun.spin R k'⟩

/-- The completely explicit normalized inverse for the two-phase identity model.
Both independent unread bits are accounted for, together with the exact potential flux. -/
theorem swapInverse_actual (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (h : L l) (j : S d)
    (par : h.val≡j.val [MOD q l d])
    (h0 : T (.long h)=false) (tie : T (.short j)=T (.short (turn j 2))) (a b : Bool) :
    CappedBackStep P T (swapInverse T h j a b) ∧
    canonicalPotential T+2*bitCount a+bitCount b =
      canonicalPotential (swapInverse T h j a b)+bitCount (T (.long (turn h 1))) := by
  let N := Nat.lcm (l+1) (d+1)
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 par
  let Z := swapInverse T h j a b
  let Y := rotated Z (k+(N-1))
  let U := rotated T k
  have Zc : CoreOnly Z := swapInverse_core _ _ _ _ _
  have Yc : CoreOnly Y := Zc
  have t1 : tau d=1 := by unfold tau; rw [if_neg (by omega : d+1≠3)]
  have o1 : offset l d=1 := by simp [offset,q2]
  have neq := phase_turn_ne j (by omega)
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
  have Long (x : L l) : Y (.long x)=
      if turn x k=h then a else if turn x k=turn h 1 then T (.short j) else T (.long (turn x k)) := by
    unfold Y rotated
    change (if turn (turn x (k+(N-1))) 1=h then a else
      if turn (turn x (k+(N-1))) 1=turn h 1 then T (.short j) else
      T (.long (turn (turn x (k+(N-1))) 1)))=_
    rw [Lslide]
  have Short (x : S d) : Y (.short (turn x 1))=Z (.short (turn x k)) := by
    change Z (.short (turn (turn x 1) (k+(N-1))))=_
    rw [Sslide]
  have x0 : Y (.long 0)=a := by rw [Long,lh,if_pos rfl]
  have pv (V : L l) (v0 : V≠0) (vp : V≠P.pivot) :
      turn V k≠h ∧ turn V k≠turn h 1 := by
    rw [←lh,turn_plus_comm,←pivot1]
    exact ⟨fun E => v0 (turn_inj _ E),fun E => vp (turn_inj _ E)⟩
  have pvpos : turn P.pivot k=turn h 1 := by rw [pivot1,turn_plus_comm,lh]
  have s0 : Y (tiedShort l d m)=T (.long (turn h 1)) := by
    change Y (.short (turn 0 (tau d)))=_
    rw [t1,Short,sj]
    simp [Z,swapInverse]
  have dq : turn (dup l d) k=turn j 2 := by
    change turn (turn (0:S d) (q l d)) k=_
    rw [q2,turn_plus_comm,sj]
  have dc : turn (splice l d) k=turn j 1 := by
    change turn (turn (0:S d) (offset l d)) k=_
    rw [o1,turn_plus_comm,sj]
  have f0 : Y (freeShort l d m)=b := by
    change Y (.short (turn (dup l d) (tau d)))=_
    rw [t1,Short,dq]
    simp [Z,swapInverse,neq.2.1]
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
      · rw [gate,if_neg u0,if_neg up,idPerm,Long,if_neg (pv u u0 up).1,if_neg (pv u u0 up).2]
    | short u =>
      change Y (gate P (.short u))=T (.short (turn u k))
      by_cases uq : u=0 ∨ u=dup l d
      · rw [gate,if_pos uq,idPerm,Long,pvpos,if_neg pivot_ne,if_pos rfl]
        rcases uq with rfl|rfl
        · rw [sj]
        · rwa [dq]
      by_cases us : u=splice l d
      · rw [gate,if_neg uq,if_pos us,us,dc,chainHead]
        by_cases M : 0<m
        · rw [dif_pos M]
          change Z (.chain ⟨0,M⟩)=_
          simp [Z,swapInverse]
        · rw [dif_neg M,←turn_add,t1,Short,dc]
          simp [Z,swapInverse,neq.1,neq.2.2.symm,M]
      · rw [gate,if_neg uq,if_neg us,t1,Short]
        have u0 : turn u k≠j := fun E => uq (Or.inl (turn_inj _ (E.trans sj.symm)))
        have uD : turn u k≠turn j 2 := fun E => uq (Or.inr (turn_inj _ (E.trans dq.symm)))
        have uS : turn u k≠turn j 1 := fun E => us (turn_inj _ (E.trans dc.symm))
        simp [Z,swapInverse,u0,uD,uS]
    | chain u =>
      change Y (nextChain l d u)=T (.chain u)
      by_cases H : u.val+1<m
      · rw [nextChain,dif_pos H]
        change Z (.chain ⟨u.val+1,H⟩)=T (.chain u)
        simp [Z,swapInverse]
      · rw [nextChain,dif_neg H,←turn_add,t1,Short,dc]
        have M : 0<m := by have := u.isLt; omega
        have U : (⟨m-1,by omega⟩ : Fin m)=u := by apply Fin.ext; have := u.isLt; simp; omega
        have F : Z (.short (turn j 1))=T (.chain ⟨m-1,by omega⟩) := by
          simp [Z,swapInverse,neq.1,neq.2.2.symm,M]
        rw [F,U]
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


def atS (d n : Nat) : S d := turn 0 n

private theorem atS_val (n : Nat) (N : n<d+1) : (atS d n).val=n := by
  simp [atS,turn,Nat.mod_eq_of_lt N]

theorem short_swap_at (T : Mask (Pos l d m)) (h : L l)
    (j n : Nat) (J : j+2<d+1) (N : n<d+1) (b : Bool) :
    swapInverse T h (atS d j) false b (.short (atS d n))=
      if n=j then T (.long (turn h 1)) else if n=j+2 then b else if n=j+1 then
        (if H : 0<m then T (.chain ⟨m-1,by omega⟩) else T (.short (atS d n)))
      else T (.short (atS d n)) := by
  have I (z : Nat) (H : z<d+1) : atS d n=atS d z ↔ n=z := by
    constructor
    · intro E
      have Q := congrArg Fin.val E
      rwa [atS_val _ N,atS_val _ H] at Q
    · exact fun E => congrArg (atS d) E
  simp [swapInverse,atS,turn_add,
    show turn (0:S d) n=turn 0 j ↔ n=j from I j (by omega),
    show turn (0:S d) n=turn 0 (j+2) ↔ n=j+2 from I _ J,
    show turn (0:S d) n=turn 0 (j+1) ↔ n=j+1 from I _ (by omega)]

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

/-- Five backward gates: one temporary +1, two strict drops, and two
conservative transfers. The window is between the preceding dimer at 0,1
and the dimer at s,s+1; s+2 and s+3 are also zero. No assumption is made
on the rest of the short circle. -/
theorem five_step_dimer_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (m0 : 0<m)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (s : ℕ) (s5 : 5≤s) (ds : s+3<d+1)
    (el : ∀ x : L l, T (.long x)=false) (ec : ∀ x : Fin m, T (.chain x)=false)
    (left : T (.short (atS d 0))=true ∧ T (.short (atS d 1))=true)
    (right : T (.short (atS d s))=true ∧ T (.short (atS d (s+1)))=true)
    (gap : ∀ n, (2≤n ∧ n<s) ∨ (s+2≤n ∧ n≤s+3) → T (.short (atS d n))=false) :
    ∃ X₁ X₂ X₃ X₄ X₅ : Mask (Pos l d m),
      CappedBackStep P T X₁ ∧ CappedBackStep P X₁ X₂ ∧ CappedBackStep P X₂ X₃ ∧
      CappedBackStep P X₃ X₄ ∧ CappedBackStep P X₄ X₅ ∧
      canonicalPotential X₁=canonicalPotential T+1 ∧
      canonicalPotential X₂=canonicalPotential T+1 ∧
      canonicalPotential X₃=canonicalPotential T ∧
      canonicalPotential X₄=canonicalPotential T ∧
      canonicalPotential X₅+1=canonicalPotential T ∧ CoreOnly X₅ ∧ HasLocalPhase X₅ := by
  have hl : 0<l := by
    have E := Nat.gcd_dvd_left (l+1) (d+1)
    rw [←q,q2] at E
    by_contra! N
    have F : l=0 := by omega
    subst l
    simp at E
  have evenL : (l+1)%2=0 := by
    have E := Nat.gcd_dvd_left (l+1) (d+1)
    rw [←q,q2] at E
    exact Nat.mod_eq_zero_of_dvd E
  have hd : 3*q l d≤d+1 := by omega
  let c (n : Nat) : L l := ⟨n%2,by omega⟩
  let p (x : L l) : L l := turn x l
  have post (x : L l) : turn (p x) 1=x := by simp [p,turn_add,turn_period]
  have before_ne (x : L l) : p x≠x := fun E =>
    boundary_points_ne hl x (by simpa [E] using post x)
  have congrA (i j : Nat) (J : j<d+1) (E : i%2=j%2) :
      (c i).val≡(atS d j).val [MOD q l d] := by
    rw [q2,atS_val _ J]
    change (i%2)%2=j%2
    rw [Nat.mod_mod,E]
  have congrP (i j : Nat) (J : j<d+1) (E : (i+1)%2=j%2) :
      (p (c i)).val≡(atS d j).val [MOD q l d] := by
    rw [q2,atS_val _ J]
    change ((i%2+l)%(l+1))%2=j%2
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero evenL),←Nat.mod_add_mod]
    omega
  have ss (u v : Nat) : turn (atS d u) v=atS d (u+v) := turn_add _ _ _
  let r := s%2
  have rBound : r≤1 := by dsimp [r]; omega
  let j₁ := s-3
  let j₂ := s-1
  let j₃ := r+2
  let j₄ := r
  let j₅ := r+5
  have j1 : j₁+2=s-1 := by dsimp [j₁]; omega
  have j2 : j₂+2=s+1 := by dsimp [j₂]; omega
  have j2m : j₂+1=s := by dsimp [j₂]; omega
  have j3 : j₃=j₄+2 := rfl
  have j2h : j₂+2<d+1 := by omega
  have j1h : j₁+2<d+1 := by omega
  have j3h : j₃+2<d+1 := by dsimp [j₃]; omega
  have j4h : j₄+2<d+1 := by dsimp [j₄]; omega
  have j5h : j₅+2<d+1 := by dsimp [j₅]; omega
  let h₂ := c j₂
  let h₃ := p h₂
  let h₄ := c j₄
  let h₅ := p h₄
  let X₁ := swapInverse T (c j₁) (atS d j₁) false true
  let X₂ := swapInverse X₁ h₂ (atS d j₂) false false
  let X₃ := swapInverse X₂ h₃ (atS d j₃) false false
  let X₄ := swapInverse X₃ h₄ (atS d j₄) false false
  let X₅ := swapInverse X₄ h₅ (atS d j₅) false false
  have Tj1 : T (.short (atS d j₁))=false := gap _ (Or.inl (by dsimp [j₁]; omega))
  have Tj1m : T (.short (atS d (j₁+1)))=false := gap _ (Or.inl (by dsimp [j₁]; omega))
  have Tj1p : T (.short (atS d (j₁+2)))=false := gap _ (Or.inl (by dsimp [j₁]; omega))
  have X1row (n : Nat) (N : n<d+1) :
      X₁ (.short (atS d n))=if n=j₂ then true else T (.short (atS d n)) := by
    dsimp only [X₁]
    rw [short_swap_at T _ _ _ j1h N]
    by_cases A : n=j₁
    · subst n
      simp [if_pos rfl,show j₁≠j₂ by dsimp [j₁,j₂]; omega,el,Tj1]
    by_cases B : n=j₂
    · subst n
      simp [A,j1,j₂]
    by_cases D : n=j₁+1
    · subst n
      have NE : j₁+1≠j₂ := by dsimp [j₁,j₂]; omega
      simp [A,NE,show j₁+1≠j₁+2 by omega,m0,ec,Tj1m]
    · simp [A,B,D,j1,j₂] at *
  have X1long (x : L l) : X₁ (.long x)=false := by
    rw [show X₁=swapInverse T (c j₁) (atS d j₁) false true from rfl,zero_long_swap _ _ _ _ el hl,Tj1]
    simp
  have X1chain (x : Fin m) : X₁ (.chain x)=false := by
    apply zero_chain_swap T _ _ ec
    rwa [ss]
  have X1j2 : X₁ (.short (atS d j₂))=true := by rw [X1row _ (by omega),if_pos rfl]
  have X1j2p : X₁ (.short (atS d (j₂+2)))=true := by
    rw [X1row _ j2h,if_neg (by omega),j2]
    exact right.2
  have X2row (n : Nat) (N : n<d+1) :
      X₂ (.short (atS d n))=if j₂≤n ∧ n≤j₂+2 then false else T (.short (atS d n)) := by
    dsimp only [X₂]
    rw [short_swap_at X₁ _ _ _ j2h N,X1row _ N]
    by_cases A : n=j₂
    · subst n
      simp [X1long]
    by_cases B : n=j₂+2
    · subst n
      simp [A]
    by_cases D : n=j₂+1
    · subst n
      simp [A,show j₂+1≠j₂+2 by omega,m0,X1chain]
    · have E : ¬(j₂≤n ∧ n≤j₂+2) := by omega
      simp [A,B,D,E]
  have X2L (x : L l) : X₂ (.long x)=decide (x=h₂) := by
    dsimp only [X₂]
    rw [zero_long_swap _ _ _ _ X1long hl,X1j2]
    by_cases E : x=h₂ <;> simp [E]
  have X2zero (n : Nat) (a : 2≤n) (b : n≤8) : X₂ (.short (atS d n))=false := by
    rw [X2row _ (by omega)]
    split
    · rfl
    · apply gap
      dsimp [j₂] at *
      omega
  have X2one (n : Nat) (b : n≤1) : X₂ (.short (atS d n))=true := by
    rw [X2row _ (by omega),if_neg (by dsimp [j₂]; omega)]
    interval_cases n
    · exact left.1
    · exact left.2
  have X3L (x : L l) : X₃ (.long x)=false := by
    apply clear_long_swap
    · intro z
      rw [X2L,post]
    · exact X2zero _ (by dsimp [j₃]; omega) (by dsimp [j₃]; omega)
  have X3J : X₃ (.short (atS d j₃))=true := by
    dsimp only [X₃]
    rw [short_swap_at _ _ _ _ j3h (by omega),if_pos rfl,X2L,post]
    simp
  have X3K : X₃ (.short (atS d j₄))=true := by
    dsimp only [X₃]
    rw [short_swap_at _ _ _ _ j3h (by omega)]
    have one := X2one j₄ rBound
    have E : j₄<j₃ := by omega
    simp [show j₄≠j₃ by omega,show j₄≠j₃+2 by omega,show j₄≠j₃+1 by omega,one]
  have X3zero (n : Nat) (a : 5≤n) (b : n≤8) : X₃ (.short (atS d n))=false := by
    dsimp only [X₃]
    rw [short_swap_at _ _ _ _ j3h (by omega)]
    have e : j₃≤3 := by dsimp [j₃]; omega
    simp [show n≠j₃ by omega,show n≠j₃+1 by omega,X2zero n (by omega) b]
  have X4L (x : L l) : X₄ (.long x)=decide (x=h₄) := by
    dsimp only [X₄]
    rw [zero_long_swap _ _ _ _ X3L hl,X3K]
    by_cases E : x=h₄ <;> simp [E]
  have X4eq (n : Nat) (N : n<d+1) (A : n=j₄ ∨ n=j₄+2 ∨ 5≤n ∧ n≤8) :
      X₄ (.short (atS d n))=false := by
    dsimp only [X₄]
    rw [short_swap_at _ _ _ _ j4h N]
    rcases A with rfl|rfl|⟨a,b⟩
    · simp [X3L]
    · simp
    · have e : j₄≤1 := rBound
      simp [show n≠j₄ by omega,show n≠j₄+1 by omega,show n≠j₄+2 by omega,X3zero n a b]
  have j5b : 5≤j₅ ∧ j₅+2≤8 := by dsimp [j₅]; omega
  have X5L (x : L l) : X₅ (.long x)=false := by
    apply clear_long_swap
    · intro z
      rw [X4L,post]
    · exact X4eq _ (by omega) (Or.inr (Or.inr ⟨j5b.1,by omega⟩))
  have endL (n : Nat) (A : n=j₄ ∨ n=j₄+2) :
      X₅ (.short (atS d n))=false := by
    have e : n≤3 := by rcases A with rfl|rfl <;> dsimp [j₄] <;> omega
    dsimp only [X₅]
    rw [short_swap_at _ _ _ _ j5h (by omega)]
    simp [show n≠j₅ by omega,show n≠j₅+1 by omega,show n≠j₅+2 by omega,
      X4eq n (by omega) (A.imp id Or.inl)]
  have S₁ := swapInverse_actual P idPerm pivot1 q2 hd T C (c j₁) (atS d j₁)
    (congrA _ _ (by omega) rfl) (el _) (by rw [ss,Tj1,Tj1p]) false true
  have S₂ := swapInverse_actual P idPerm pivot1 q2 hd X₁ (swapInverse_core ..) h₂ (atS d j₂)
    (congrA _ _ (by omega) rfl) (X1long _) (by rw [ss,X1j2,X1j2p]) false false
  have S₃ := swapInverse_actual P idPerm pivot1 q2 hd X₂ (swapInverse_core ..) h₃ (atS d j₃)
    (congrP _ _ (by omega) (by dsimp [j₂,j₃,r]; omega))
    (by simp [X2L,h₃,before_ne])
    (by rw [ss,X2zero _ (by dsimp [j₃]; omega) (by dsimp [j₃]; omega),
      X2zero _ (by dsimp [j₃]; omega) (by dsimp [j₃]; omega)])
    false false
  have S₄ := swapInverse_actual P idPerm pivot1 q2 hd X₃ (swapInverse_core ..) h₄ (atS d j₄)
    (congrA _ _ (by omega) rfl) (X3L _) (by rw [ss,←j3,X3K,X3J]) false false
  have S₅ := swapInverse_actual P idPerm pivot1 q2 hd X₄ (swapInverse_core ..) h₅ (atS d j₅)
    (congrP _ _ (by omega) (by dsimp [j₄,j₅]; omega))
    (by simp [X4L,h₅,before_ne])
    (by rw [ss,X4eq _ (by omega) (Or.inr (Or.inr ⟨j5b.1,by omega⟩)),
      X4eq _ (by omega) (Or.inr (Or.inr ⟨by omega,j5b.2⟩))])
    false false
  have w1 := S₁.2
  have w2 := S₂.2
  have w3 := S₃.2
  have w4 := S₄.2
  have w5 := S₅.2
  simp [el,bitCount] at w1
  simp [X1long,bitCount] at w2
  simp [X2L,h₃,post,bitCount] at w3
  simp [X3L,bitCount] at w4
  simp [X4L,h₅,post,bitCount] at w5
  change canonicalPotential T+1=canonicalPotential X₁ at w1
  change canonicalPotential X₁=canonicalPotential X₂ at w2
  change canonicalPotential X₂=canonicalPotential X₃+1 at w3
  change canonicalPotential X₃=canonicalPotential X₄ at w4
  change canonicalPotential X₄=canonicalPotential X₅+1 at w5
  refine ⟨X₁,X₂,X₃,X₄,X₅,S₁.1,S₂.1,S₃.1,S₄.1,S₅.1,by omega,by omega,
    by omega,by omega,by omega,swapInverse_core ..,?_⟩
  refine ⟨j₄,?_⟩
  unfold bothPhase
  refine ⟨X5L _,?_⟩
  change X₅ (.short (atS d j₄))=X₅ (.short (turn (turn 0 (q l d)) j₄))
  rw [q2,turn_plus_comm]
  rw [turn_add]
  change X₅ (.short (atS d j₄))=X₅ (.short (atS d (j₄+2)))
  rw [endL _ (Or.inl rfl),endL _ (Or.inr rfl)]

/-- The intrinsic rotation-invariant form of the two-dimer window. -/
def HasDimerWindow (T : Mask (Pos l d m)) : Prop :=
  ∃ k s : ℕ, 5≤s ∧ s+3<d+1 ∧
    let U := rotated T k
    (U (.short (atS d 0))=true ∧ U (.short (atS d 1))=true) ∧
    (U (.short (atS d s))=true ∧ U (.short (atS d (s+1)))=true) ∧
    ∀ n, (2≤n ∧ n<s) ∨ (s+2≤n ∧ n≤s+3) → U (.short (atS d n))=false

/-- The five-gate macro reduces potential by one using at most a one-unit
excursion. It is an actual word construction, not a search of the mask graph. -/
theorem dimer_window_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (m0 : 0<m) (T : Mask (Pos l d m))
    (C : CoreOnly T) (el : ∀ x : L l, T (.long x)=false)
    (ec : ∀ x : Fin m, T (.chain x)=false) (pattern : HasDimerWindow T) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧ BackStep P T X ∧
      ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T := by
  obtain ⟨k,s,s5,ds,left,right,gap⟩ := pattern
  let U := rotated T k
  have rank : canonicalPotential U=canonicalPotential T := canonical_rotation_conserves T k
  obtain ⟨X₁,X₂,X₃,X₄,X₅,B₁,B₂,B₃,B₄,B₅,w₁,w₂,w₃,w₄,w₅,XC,H⟩ :=
    five_step_dimer_descent P idPerm pivot1 q2 m0 U C s s5 ds (fun _ => el _)
      (fun _ => ec _) left right gap
  have rot := CappedBackStep.unrotate P T C k
  have all := BackStep.trans P (BackStep.trans P (BackStep.trans P
    (BackStep.trans P (BackStep.trans P rot.1 B₁.1) B₂.1) B₃.1) B₄.1) B₅.1
  refine ⟨X₅,XC,H,w₅.trans rank,all,?_⟩
  intro cap V R
  apply rot.2 cap (by omega)
  apply B₁.2 cap (by omega)
  apply B₂.2 cap (by omega)
  apply B₃.2 cap (by omega)
  apply B₄.2 cap (by omega)
  exact B₅.2 cap (by omega) R


/-- A locally admissible dimer row with more than one dimer necessarily
contains the window required by the five-gate macro, up to rotation. -/
theorem dimer_window_of_zeroTies (T : Mask (Pos l d m)) (q2 : q l d=2)
    (hd : 3*q l d≤d+1) (zt : ZeroTies T) (phase : HasLocalPhase T)
    (more : ∀ x y : S d, ∃ z : S d, T (.short z)=true ∧ z≠x ∧ z≠y) :
    HasDimerWindow T := by
  let D := d+1
  obtain ⟨k,_,E⟩ := phase
  have step : ∀ u v, turn (atS d u) v=atS d (u+v) := fun _ _ => turn_add _ _ _
  let V := rotated T (k+3)
  have rotate_short (x : S d) : V (.short x)=T (.short (turn x (k+3))) := rfl
  have Tie0 : T (.short (atS d k))=T (.short (turn (atS d k) 2)) := by
    change T (.short (atS d k))=T (.short (turn (turn (0:S d) (q l d)) k)) at E
    rwa [q2,turn_plus_comm] at E
  obtain ⟨Z0,Z1⟩ := zt (atS d k) Tie0
  have Z2 := Tie0.symm.trans Z0
  have late (i : Nat) (I : i≤2) : V (.short (atS d (D-3+i)))=false := by
    have Q : (D-3+i)+(k+3)=k+i+D := by dsimp [D] at *; omega
    rw [rotate_short,step,Q,←step,turn_period]
    interval_cases i
    · simpa using Z0
    · simpa only [step] using Z1
    · simpa only [step] using Z2
  let f (n : Nat) : Bool := V (.short (atS d n))
  have Zlate (n : Nat) (N : n<D) (A : D-3≤n) : f n=false := by
    let i := n-(D-3)
    have I : i≤2 := by dsimp [i]; omega
    convert late i I using 3 <;> dsimp [i] <;> omega
  have tiesV (x : S d) (H : V (.short x)=V (.short (turn x 2))) :
      V (.short x)=false ∧ V (.short (turn x 1))=false := by
    rw [rotate_short,rotate_short,turn_plus_comm] at H
    obtain ⟨A,B⟩ := zt (turn x (k+3)) H
    rw [rotate_short,rotate_short,turn_plus_comm (d:=d) x 1 (k+3)]
    exact ⟨A,B⟩
  have ties (n : Nat) (H : f n=f (n+2)) : f n=false ∧ f (n+1)=false := by
    simpa only [f,step] using tiesV (atS d n) (by simpa only [f,step] using H)
  have cyc : f D=f 0 := by
    change V (.short (turn 0 (d+1)))=V (.short (turn 0 0))
    rw [turn_period,turn_zero]
  have moreV (x y : S d) : ∃ z : S d, V (.short z)=true ∧ z≠x ∧ z≠y := by
    obtain ⟨u,U,X,Y⟩ := more (turn x (k+3)) (turn y (k+3))
    obtain ⟨z,Z⟩ := (Finite.surjective_of_injective
      (fun _ _ E => turn_inj (k+3) E) : Function.Surjective (fun z : S d => turn z (k+3))) u
    change turn z (k+3)=u at Z
    refine ⟨z,by rwa [rotate_short,Z],?_ ,?_⟩
    · exact fun E => X (Z.symm.trans (congrArg (fun z => turn z (k+3)) E))
    · exact fun E => Y (Z.symm.trans (congrArg (fun z => turn z (k+3)) E))
  let F := (Finset.range D).filter (fun n => f n = true)
  have memF (n : Nat) : n∈F ↔ n<D ∧ f n=true := by simp [F]
  have fn : F.Nonempty := by
    obtain ⟨z,Z,_,_⟩ := moreV 0 0
    exact ⟨z.val,(memF _).2 ⟨z.isLt,by simpa [f,atS,CoprimeThree.turn_start] using Z⟩⟩
  let a := F.min' fn
  let b := F.max' fn
  obtain ⟨ad,fa⟩ := (memF _).1 (Finset.min'_mem F fn)
  obtain ⟨bd,fb⟩ := (memF _).1 (Finset.max'_mem F fn)
  have low (n : Nat) (N : n<a) : f n=false := by
    apply Bool.eq_false_iff.2
    intro E
    exact (Nat.not_le_of_lt N) (Finset.min'_le _ _ ((memF _).2 ⟨by omega,E⟩))
  have high (n : Nat) (N : b<n) (I : n<D) : f n=false := by
    apply Bool.eq_false_iff.2
    intro E
    exact (Nat.not_le_of_lt N) (Finset.le_max' _ _ ((memF _).2 ⟨I,E⟩))
  have bcut : b<D-3 := by
    by_contra! A
    have C := Zlate b bd A
    rw [fb] at C
    contradiction
  have a_le_b : a≤b := Finset.min'_le _ _ (Finset.max'_mem F fn)
  have nearFirst : f (a+1)=true := by
    apply Bool.eq_true_of_not_eq_false
    intro Z
    by_cases A : a=0
    · have prev : f (D-1)=false := Zlate _ (by dsimp [D] at *; omega) (by omega)
      have q : f (D-1+2)=f 1 := by
        have B : D-1+2=1+D := by dsimp [D] at *; omega
        change V (.short (atS d (D-1+2)))=_
        rw [B,←step,turn_period]
      have Z' : f (D-1+2)=false := by rw [q,←show a+1=1 by omega,Z]
      have h := (ties (D-1) (prev.trans Z'.symm)).2
      rw [show D-1+1=D by dsimp [D] <;> omega,cyc,←A,fa] at h <;> contradiction
    · have prev : f (a-1)=false := low _ (by omega)
      have Z' : f (a-1+2)=false := by rw [show a-1+2=a+1 by omega,Z]
      have h := (ties (a-1) (prev.trans Z'.symm)).2
      rw [show a-1+1=a by omega,fa] at h
      contradiction
  have afterFirst : f (a+2)=false := by
    apply Bool.eq_false_iff.2
    intro Q
    have h := (ties a (fa.trans Q.symm)).1
    rw [fa] at h
    contradiction
  have afterFirst' : f (a+3)=false := by
    apply Bool.eq_false_iff.2
    intro Q
    have h := (ties (a+1) (nearFirst.trans Q.symm)).1
    rw [nearFirst] at h
    contradiction
  have bpos : 0<b := by
    have H := Finset.le_max' F (a+1) ((memF _).2 ⟨by omega,nearFirst⟩)
    change a+1≤b at H
    omega
  have nearLast : f (b-1)=true := by
    apply Bool.eq_true_of_not_eq_false
    intro Q
    have Z : f (b-1+2)=false := high _ (by omega) (by omega)
    have h := (ties (b-1) (Q.trans Z.symm)).2
    rw [show b-1+1=b by omega,fb] at h
    contradiction
  have far : a+4≤b-1 := by
    obtain ⟨z,Z,N0,N1⟩ := moreV (atS d a) (atS d (a+1))
    have H : f z.val=true := by simpa [f,atS,CoprimeThree.turn_start] using Z
    have ne0 : z.val≠a := fun E => N0 (by rw [←E]; exact (CoprimeThree.turn_start z).symm)
    have ne1 : z.val≠a+1 := fun E => N1 (by rw [←E]; exact (CoprimeThree.turn_start z).symm)
    have lo : a≤z.val := Finset.min'_le _ _ ((memF _).2 ⟨z.isLt,H⟩)
    have hi : z.val≤b := Finset.le_max' _ _ ((memF _).2 ⟨z.isLt,H⟩)
    have z2 : z.val≠a+2 := fun E => by rw [E,afterFirst] at H; contradiction
    have z3 : z.val≠a+3 := fun E => by rw [E,afterFirst'] at H; contradiction
    have b4 : b≠a+4 := by
      intro E
      rw [show b-1=a+3 by omega,afterFirst'] at nearLast
      contradiction
    omega
  let p := b-1
  let s := D-p+a
  have s5 : 5≤s := by dsimp [s,p]; omega
  have ds : s+3<D := by dsimp [s,p]; omega
  refine ⟨p+(k+3),s,s5,ds,?_⟩
  have shifts : rotated T (p+(k+3))=rotated V p := (rotated_comp T (k+3) p).symm
  rw [shifts]
  have eval (n : Nat) : rotated V p (.short (atS d n))=f ((n+p)%D) := by
    change V (.short (turn (atS d n) p))=V (.short (atS d ((n+p)%D)))
    rw [step]
    congr 2
    exact Fin.ext (by simp [atS,turn,D])
  have putLeft (n : Nat) (I : n≤1) : (n+p)%D=n+p :=
    Nat.mod_eq_of_lt (by dsimp [p]; omega)
  have putRight (i : Nat) (I : i≤3) : (s+i+p)%D=a+i := by
    have E : s+i+p=(a+i)+D := by dsimp [s,p]; omega
    rw [E,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega : a+i<D)]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_⟩
  · rw [eval,putLeft 0 (by decide),Nat.zero_add]
    exact nearLast
  · rw [eval,putLeft 1 (by decide),show 1+p=b by dsimp [p]; omega]
    exact fb
  · rw [eval,show s=s+0 by omega,putRight 0 (by decide),Nat.add_zero]
    exact fa
  · rw [eval,putRight 1 (by decide)]
    exact nearFirst
  · intro n W
    rw [eval]
    rcases W with ⟨A,B⟩|⟨A,B⟩
    · by_cases N : n+p<D
      · rw [Nat.mod_eq_of_lt N]
        exact high _ (by dsimp [p]; omega) N
      · have Q : n+p=(n+p-D)+D := by omega
        rw [Q,Nat.add_mod_right,Nat.mod_eq_of_lt (by dsimp [s,p] at *; omega)]
        exact low _ (by dsimp [s,p] at *; omega)
    · let i := n-s
      have I : i≤3 := by dsimp [i]; omega
      rw [show n=s+i by dsimp [i]; omega,putRight i I]
      have E : i=2 ∨ i=3 := by dsimp [i]; omega
      rcases E with E|E <;> rw [E]
      · exact afterFirst
      · exact afterFirst'


/-- Every locally admissible pure dimer row with at least two dimers admits
a one-unit buffered descent in the identity, unit-pivot, two-phase model. -/
theorem zeroTies_dimer_descent (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (C : CoreOnly T)
    (el : ∀ x : L l, T (.long x)=false)
    (ec : ∀ x : Fin m, T (.chain x)=false)
    (zt : ZeroTies T) (phase : HasLocalPhase T)
    (more : ∀ x y : S d, ∃ z : S d, T (.short z)=true ∧ z≠x ∧ z≠y) :
    ∃ X, CoreOnly X ∧ HasLocalPhase X ∧ canonicalPotential X+1=canonicalPotential T ∧ BackStep P T X ∧
      ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T :=
  dimer_window_descent P idPerm pivot1 q2 m0 T C el ec
    (dimer_window_of_zeroTies T q2 hd zt phase more)


/-- The short-only mask supported on two specified short sites. -/
def shortTwo (u v : S d) : Mask (Pos l d m) :=
  fun x => decide (x=.short u ∨ x=.short v)

theorem shortTwo_potential (u v : S d) (N : u≠v) :
    canonicalPotential (shortTwo (l:=l) (m:=m) u v)=2 := by
  classical
  have O : ExitObstructions.occupied (shortTwo (l:=l) (m:=m) u v)=
      ({.short u,.short v} : Finset (Pos l d m)) := by ext x; simp [shortTwo]
  unfold canonicalPotential totalWeight longMass
  rw [O]
  simp [N,shortTwo,bitCount]

theorem CappedCoreRun.hit {P : Spec l d} {m cap : Nat} {X : Mask (Pos l d m)}
    (R : CappedCoreRun P m cap X) : Hit P m X := by
  induction R with
  | empty =>
    refine ⟨[true],?_⟩
    funext x
    cases x <;> rfl
  | single _ => exact long_zero_hit P m
  | spin R k IH =>
    have E := spin_play_eq P _ R.inv.1 k
    rw [←E]
    exact IH.more _
  | merge _ _ IH => exact IH.b

theorem pair02_capped (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (cap : Nat) (B : 2≤cap) :
    CappedCoreRun P m cap (shortTwo 0 (atS d 2)) := by
  let X : Mask (Pos l d m) := CoprimeThree.single (.long P.pivot)
  have Z := CappedCoreRun.single (P:=P) (m:=m) B
  obtain ⟨k,K⟩ := shift_to P.pivot 0
  have E : rotated (CoprimeThree.single (.long (0:L l))) k=X := by
    funext x
    cases x with
    | long z =>
      have J : turn z k=0 ↔ z=P.pivot :=
        ⟨fun H => turn_inj k (H.trans K.symm),fun H => H.symm ▸ K⟩
      simp [X,rotated,coreTurn,CoprimeThree.single,J]
    | short | chain | finish | dead => rfl
  have H : CappedCoreRun P m cap X := E ▸ Z.spin k
  have G : back P X=shortTwo 0 (atS d 2) := by
    funext x
    cases x with
    | long z =>
      by_cases z0 : z=0 <;> by_cases zp : z=P.pivot <;>
        simp [back,gate,X,CoprimeThree.single,z0,zp,idPerm,shortTwo,P.pivot_ne_zero]
    | short z =>
      have Dp : dup l d=(atS d 2 : S d) := by
        change turn 0 (q l d)=turn 0 2
        rw [q2]
      by_cases Z : z=0 ∨ z=dup l d
      · have Z' : z=0 ∨ z=atS d 2 := Dp ▸ Z
        simp [back,gate,X,CoprimeThree.single,Z,Z',idPerm,shortTwo]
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

private theorem pair13_capped (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (cap : Nat) (B : 2≤cap) :
    CappedCoreRun P m cap (shortTwo (atS d 1) (atS d 3)) := by
  have X := pair02_capped P idPerm q2 hd cap B (m:=m)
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

/-- The one-dimer base case: actual construction at cap three for every
two-phase identity model with a valid short gate. -/
theorem single_dimer_cap_three (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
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
  have hv : h.val=l := by simp [h,turn]
  have hpost : turn h 1=0 := by simp [h,turn_add,turn_period]
  have hne : h≠0 := fun E => by have K := congrArg Fin.val E; rw [hv,Fin.val_zero] at K; omega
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
  let Y := swapInverse X 0 b false false
  let Z := swapInverse Y h c false false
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
  have Ylong (u : L l) : Y (.long u)=decide (u=0) := by
    dsimp only [Y]
    rw [zero_long_swap _ _ _ _ Xlong hl,Xb]
    by_cases N : u=0 <;> simp [N]
  have Xsplice : X (.short (turn b 1))=false := by
    have N : turn b 1≠b := fun E => by have H := congrArg Fin.val E; rw [sb,bv1] at H; omega
    rw [Xrow,if_neg N]
    exact Tf _ (by omega) (by omega)
  have Ychain (u : Fin m) : Y (.chain u)=false := by
    by_cases U : u.val=0 <;> simp [Y,swapInverse,U,Xsplice,Xchain]
  have Yrow (x : S d) : Y (.short x)=decide (x=atS d 1) := by
    dsimp only [Y]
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
    · simp [Ylong,hpost]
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
      · simp [E,Ylong,hpost]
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
  have B : (0:L l).val≡b.val [MOD q l d] := by
    rw [q2,sb]
    change 0%2=(D-2)%2
    omega
  have C : h.val≡c.val [MOD q l d] := by
    rw [q2,hv,sc]
    change l%2=3%2
    omega
  have r1 := swapInverse_actual P idPerm pivot1 q2 hd T Tc 0 a A (Tlong _)
    (by rw [av2,Tf a (by omega) (by omega),Tf b (by omega) (by omega)]) false true
  have r2 := swapInverse_actual P idPerm pivot1 q2 hd X (swapInverse_core ..) 0 b B (Xlong _)
    (by rw [bv2,Xb,X0]) false false
  have r3 := swapInverse_actual P idPerm pivot1 q2 hd Y (swapInverse_core ..) h c C
    (by simpa [Ylong,hne]) (by rw [Yf c (by omega),Yf _ (by omega : (turn c 2).val≠1)])
    false false
  have P0 : canonicalPotential T=2 := shortTwo_potential _ _ (fun E => by
    have H := congrArg Fin.val E; rw [Fin.val_zero,s1] at H; omega)
  have u1 := r1.2
  have u2 := r2.2
  simp [bitCount,Tlong] at u1
  simp [bitCount,Xlong] at u2
  change canonicalPotential T+1=canonicalPotential X at u1
  change canonicalPotential X=canonicalPotential Y at u2
  apply r1.1.2 3 (by omega)
  apply r2.1.2 3 (by omega)
  apply r3.1.2 3 (by omega)
  change CappedCoreRun P m 3 Z
  rw [Zeq]
  exact pair13_capped P idPerm q2 hd 3 (by decide)


private theorem single_dimer_zeroTies (d : Nat) (hd : 6≤d+1) :
    ZeroTies (shortTwo (l:=l) (m:=m) (0:S d) (atS d 1)) := by
  let T := shortTwo (l:=l) (m:=m) (0:S d) (atS d 1)
  have point (x : S d) : T (.short x)=true ↔ x=0 ∨ x=atS d 1 := by simp [T,shortTwo]
  have IsOne (x : S d) (N : x.val≠0) (I : x.val≠1) : T (.short x)=false := by
    apply Bool.eq_false_iff.2
    intro H
    rcases (point x).1 H with rfl|rfl
    · exact N rfl
    · exact I (atS_val _ (by omega))
  intro x E
  change T (.short x)=T (.short (turn x 2)) at E
  have z0 : T (.short x)=false := by
    apply Bool.eq_false_iff.2
    intro W
    have Q : T (.short (turn x 2))=false := by
      rcases (point x).1 W with rfl|rfl
      · apply IsOne (atS d 2) <;> rw [atS_val _ (by omega)] <;> decide
      · rw [show turn (atS d 1) 2=atS d 3 from turn_add _ _ _]
        apply IsOne <;> rw [atS_val _ (by omega)] <;> decide
    rw [W,Q] at E
    contradiction
  refine ⟨z0,?_⟩
  apply Bool.eq_false_iff.2
  intro H
  rcases (point (turn x 1)).1 H with A|A
  · have B : turn x 2=atS d 1 := by rw [show 2=1+1 by decide,←turn_add,A]; rfl
    have D : T (.short (turn x 2))=true := (point _).2 (Or.inr B)
    rw [z0,D] at E
    contradiction
  · have B : x=0 := turn_inj 1 A
    have D : T (.short x)=true := (point _).2 (Or.inl B)
    rw [z0] at D
    contradiction

/-- The one-dimer case really needs the extra unit when a chain is present. -/
theorem single_dimer_not_cap_two (P : Spec l d) (q2 : q l d=2)
    (hd : 3*q l d≤d+1) (m0 : 0<m) :
    ¬CappedCoreRun P m 2 (shortTwo (0:S d) (atS d 1)) := by
  let T : Mask (Pos l d m) := shortTwo (0:S d) (atS d 1)
  have closed := (zeroTies_iff_inverse_orbit_closed P q2 hd m0 T
    ⟨rfl,rfl⟩ (fun _ => rfl) (fun _ => rfl)).1 (single_dimer_zeroTies d (by omega))
  have D : (0:S d)≠atS d 1 := fun E => by
    have S := congrArg Fin.val E
    simp [atS_val _ (show 1<d+1 by omega)] at S
  have rank : canonicalPotential T=2 := shortTwo_potential _ _ D
  have none (X : Mask (Pos l d m)) (R : CappedCoreRun P m 2 X) : ¬RotationOrbit T X := by
    induction R with
    | empty =>
      rintro ⟨k,K⟩
      have B := congrArg canonicalPotential K
      rw [canonical_rotation_conserves,rank] at B
      have Z : canonicalPotential (CoprimeThree.emptyMask : Mask (Pos l d m))=0 := by
        simp [canonicalPotential,totalWeight,longMass,CoprimeThree.emptyMask,ExitObstructions.occupied,bitCount]
      rw [Z] at B
      contradiction
    | single _ =>
      rintro ⟨k,K⟩
      have B := congrFun K (.long (0:L l))
      change true=T (.long (turn (0:L l) k)) at B
      contradiction
    | spin _ j IH => exact fun O => IH (rotationOrbit_cancel T _ j O)
    | merge R _ IH =>
      intro O
      have V := R.inv
      apply IH (closed _ V.1 ?_ O)
      obtain ⟨k,K⟩ := O
      rw [K,canonical_rotation_conserves,rank]
      exact V.2
  intro H
  exact none T H ⟨0,by funext x; cases x <;> simp [rotated,coreTurn]⟩

end ReversalFormal.GeneralGates
