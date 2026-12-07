import ReversalFormal.Escape

namespace ReversalFormal.CoprimeThree
open ReversalFormal
open scoped BigOperators

def BackProgram (P : Spec m) (T X : Tape m) : Prop :=
  ∃ w, play (machine P) X.asMask w=T.asMask

theorem back_composes (P : Spec m) {T X Y : Tape m}
    (a : BackProgram P T X) (b : BackProgram P X Y) : BackProgram P T Y := by
  obtain ⟨u,hu⟩:=a
  obtain ⟨v,hv⟩:=b
  exact ⟨v++u,by rw [play_append,hv,hu]⟩

theorem turn_equal (x : Fin (m+1)) {k l : Nat} (h : (turn 0 k : Fin (m+1))=turn 0 l) :
    turn x k=turn x l := by
  apply turn_eq_of_mod x
  simpa [turn] using congrArg Fin.val h

theorem turn_next (k : Nat) (j : Short) (he : turn 0 k=j) :
    turn 1 k=turn j 1 := by
  rw [←he,turn_add]
  have e : (1:Short)=turn 0 1 := by rfl
  conv => lhs; rw [e,turn_add,Nat.add_comm 1 k]

theorem short_diff (j : Short) : turn j 1≠j := by
  rcases short_cases j with h|h|h <;> subst j <;> decide

theorem equal_short_pair (s : Short→Bool) :
    (∃ j, s j=true ∧ s (turn j 1)=true) ∨
      (∃ j, s j=false ∧ s (turn j 1)=false) := by
  have e0 : (turn (0:Short) 1)=1 := rfl
  have e1 : (turn (1:Short) 1)=2 := rfl
  have e2 : (turn (2:Short) 1)=0 := rfl
  cases s0 : s 0 <;> cases s1 : s 1 <;> cases s2 : s 2 <;>
    (first | exact Or.inl ⟨0,s0,by simpa only [e0] using s1⟩
           | exact Or.inl ⟨1,s1,by simpa only [e1] using s2⟩
           | exact Or.inl ⟨2,s2,by simpa only [e2] using s0⟩
           | exact Or.inr ⟨0,s0,by simpa only [e0] using s1⟩
           | exact Or.inr ⟨1,s1,by simpa only [e1] using s2⟩
           | exact Or.inr ⟨2,s2,by simpa only [e2] using s0⟩)

theorem short_sparse (s : Short→Bool)
    (no : ¬ ∃ j, s j=true ∧ s (turn j 1)=true) :
    (∀ j, s j=false) ∨ ∃ r, ∀ j, s j=decide (j=r) := by
  have e0 : (turn (0:Short) 1)=1 := rfl
  have e1 : (turn (1:Short) 1)=2 := rfl
  have e2 : (turn (2:Short) 1)=0 := rfl
  by_cases h : s 0=true
  · have h1 : s 1=false := by
      cases e:s 1
      · rfl
      · exact False.elim (no ⟨0,h,by rw [e0,e]⟩)
    have h2 : s 2=false := by
      cases e:s 2
      · rfl
      · exact False.elim (no ⟨2,e,by rw [e2,h]⟩)
    exact Or.inr ⟨0, fun i => by rcases short_cases i with q|q|q <;> subst i <;> simp [h,h1,h2]⟩
  · have h0 : s 0=false := Bool.eq_false_iff.mpr h
    by_cases h : s 1=true
    · have h2 : s 2=false := by
        cases e:s 2
        · rfl
        · exact False.elim (no ⟨1,h,by rw [e1,e]⟩)
      exact Or.inr ⟨1, fun i => by rcases short_cases i with q|q|q <;> subst i <;> simp [h,h0,h2]⟩
    · have h1 : s 1=false := Bool.eq_false_iff.mpr h
      by_cases h : s 2=true
      · exact Or.inr ⟨2, fun i => by rcases short_cases i with q|q|q <;> subst i <;> simp [h,h0,h1]⟩
      · have h2 : s 2=false := Bool.eq_false_iff.mpr h
        exact Or.inl (fun i => by rcases short_cases i with q|q|q <;> subst i <;> assumption)

theorem back_gate_program (P : Spec m) (T : Tape m) {k : Nat} (hk : k≤3*(m+1))
    (zero : T.long (turn 0 k)=false) (eq : T.short (turn 0 k)=T.short (turn 1 k)) :
    BackProgram P T (inverseTape T (localizedPerm P hk) (turn P.pivot k) (turn 0 k) (turn 1 k)) := by
  refine ⟨_,localGate_program P k _ |>.trans ?_⟩
  rw [localGate_inverse P hk T zero eq]

theorem choose_repair (P : Spec m) (hc : (m+1)%3≠0)
    (T : Tape m) (good : Good P T.asMask) (h : Long m) (j : Short)
    (hole : T.long h=false) (same : T.short j=T.short (turn j 1)) :
    ∃ X, BackProgram P T X ∧ Good P X.asMask ∧
      weight X+onBit (T.short j)=weight T ∧
      longWeight X+onBit (T.long (turn h P.pivot.val))=longWeight T+onBit (T.short j) := by
  obtain ⟨k,hk,lh,sj⟩ := select_phase hc h j
  have kh := Nat.le_of_lt hk
  have y : turn P.pivot k=turn h P.pivot.val := by
    rw [←lh,turn_add]
    have e : P.pivot=turn 0 P.pivot.val := (turn_start _).symm
    calc
      turn P.pivot k = turn (turn 0 P.pivot.val) k := congrArg (fun l=>turn l k) e
      _ = _ := by
        rw [turn_add]
        exact congrArg (turn (0 : Long m)) (Nat.add_comm _ _)
  have next := turn_next k j sj
  have zero : T.long (turn 0 k)=false := lh ▸ hole
  have eq : T.short (turn 0 k)=T.short (turn 1 k) := by simpa [sj,next] using same
  let X := inverseTape T (localizedPerm P kh) (turn P.pivot k) (turn 0 k) (turn 1 k)
  refine ⟨X,back_gate_program P T kh zero eq,inverse_good P kh T zero good,?_⟩
  have diff : (turn (1:Short) k) ≠ turn 0 k := by rw [sj,next]; exact short_diff j
  have w := inverseWeight T (localizedPerm P kh) (turn P.pivot k) _ _ diff eq
  simpa only [X,sj,y] using w

theorem spin_back (P : Spec m) (hc : (m+1)%3≠0) (T : Tape m) (good : Good P T.asMask) :
    let X : Tape m := ⟨moveLong (spinEquiv m) T.long,T.short⟩
    BackProgram P T X ∧ Good P X.asMask ∧ weight X=weight T ∧ longWeight X=longWeight T := by
  dsimp
  let X : Tape m := ⟨moveLong (spinEquiv m) T.long,T.short⟩
  obtain ⟨k,hk,hl,hs⟩ := select_phase hc (turn 0 1 : Long m) (0:Short)
  have el (x : Long m) : turn x k=spinEquiv m x := turn_equal x hl
  have es (x : Short) : turn x k=x := by
    simpa using turn_equal x (l:=0) (by simpa using hs)
  have prog : BackProgram P T X := by
    refine ⟨pp k,?_⟩
    rw [Tape.rotate_asMask]
    funext p
    cases p with
    | long x =>
      change T.long ((spinEquiv m).symm (turn x k))=T.long x
      rw [el,(spinEquiv m).symm_apply_apply]
    | short x =>
      change T.short (turn x k)=T.short x
      rw [es]
    | finish => rfl
    | dead => rfl
  have gd : Good P X.asMask := by
    rintro ⟨F,tr,U,hu,cov⟩
    apply good
    refine ⟨F,tr,push (spinEquiv m).symm U,trap_turnEquiv_inverse P tr hu (k:=1) (by omega),?_⟩
    intro x hx
    change U (spinEquiv m x)
    apply cov
    change T.long ((spinEquiv m).symm (spinEquiv m x))=false
    rwa [(spinEquiv m).symm_apply_apply]
  have lw : longWeight X=longWeight T :=
    (spinEquiv m).symm.sum_comp (fun x=>onBit (T.long x))
  exact ⟨prog,gd,congrArg (fun n=>n+shortWeight T) lw,lw⟩

theorem anchored_zero_back (P : Spec m) (hc : (m+1)%3≠0) (T : Tape m)
    (good : Good P T.asMask) (h0 : T.long 0=false) (ha : T.long P.pivot=false)
    (j : Short) (j0 : T.short j=false) (j1 : T.short (turn j 1)=false) :
    let X : Tape m := ⟨moveLong (eOfIso P.perm) T.long,T.short⟩
    BackProgram P T X ∧ Good P X.asMask ∧ weight X=weight T ∧ longWeight X=longWeight T := by
  dsimp
  obtain ⟨k,hk,lh,sj⟩ := select_phase hc (0:Long m) j
  have kh := Nat.le_of_lt hk
  have el (x : Long m) : turn x k=x := by
    simpa using turn_equal x (l:=0) (by simpa using lh)
  have ep (x : Long m) : localizedPerm P kh x = P.perm.toFun x := by
    rw [localizedPerm_value]
    have z : turn x (3*(m+1)-k)=x := by
      simpa only [el] using back_front_long x kh
    simp [relabelLong,z,el]
  have ee : localizedPerm P kh=eOfIso P.perm := Equiv.ext ep
  have next := turn_next k j sj
  have zero : T.long (turn 0 k)=false := by simpa only [lh] using h0
  have eq : T.short (turn 0 k)=T.short (turn 1 k) := by rw [sj,next,j0,j1]
  let X := inverseTape T (localizedPerm P kh) (turn P.pivot k) (turn 0 k) (turn 1 k)
  have eqX : X = (⟨moveLong (eOfIso P.perm) T.long,T.short⟩ : Tape m) := by
    apply Tape.asMask_inj
    funext b
    cases b with
    | long x =>
      change X.long x=moveLong (eOfIso P.perm) T.long x
      change Function.update (fun z => T.long ((localizedPerm P kh).symm z))
        (localizedPerm P kh (turn P.pivot k)) (T.short (turn 0 k)) x =
        T.long ((eOfIso P.perm).symm x)
      rw [ee,el,sj,j0]
      by_cases hx : x=(eOfIso P.perm) P.pivot
      · rw [hx,Function.update_self,Equiv.symm_apply_apply,ha]
      · rw [Function.update_of_ne hx]
    | short x =>
      change X.short x=T.short x
      dsimp [X,inverseTape]
      rw [el,sj,next,ha]
      have u0 : Function.update T.short j false = T.short := by
        nth_rw 1 [←j0]
        exact Function.update_eq_self _ _
      have u1 : Function.update T.short (turn j 1) false = T.short := by
        nth_rw 1 [←j1]
        exact Function.update_eq_self _ _
      rw [u0,u1]
    | finish => rfl
    | dead => rfl
  have pr := back_gate_program P T kh zero eq
  have g := inverse_good P kh T zero good
  rw [show inverseTape T (localizedPerm P kh) (turn P.pivot k) (turn 0 k) (turn 1 k) = X from rfl,eqX] at pr g
  have lw : longWeight (⟨moveLong (eOfIso P.perm) T.long,T.short⟩:Tape m)=longWeight T :=
    (eOfIso P.perm).symm.sum_comp (fun x=>onBit (T.long x))
  exact ⟨pr,g,congrArg (fun n=>n+shortWeight T) lw,lw⟩

/-- Realize the escape path backwards, stopping as soon as a boundary
appears. The program runs forwards on the inverse-image subsets. -/
theorem escape_realization (P : Spec m) (hc : (m+1)%3≠0) (T : Tape m)
    (good : Good P T.asMask) (j : Short) (j0 : T.short j=false) (j1 : T.short (turn j 1)=false)
    (L : LongMask m) (path : LongPath P T.long L) :
    ∃ X, BackProgram P T X ∧ Good P X.asMask ∧ weight X=weight T ∧
      longWeight X=longWeight T ∧ X.short=T.short ∧ (boundary P X.long ∨ X.long=L) := by
  classical
  induction path with
  | here => exact ⟨T,⟨[],rfl⟩,good,rfl,rfl,rfl,Or.inr rfl⟩
  | @step M N _ move ih =>
    obtain ⟨X,px,gx,wx,lx,sx,done | eq⟩ := ih
    · exact ⟨X,px,gx,wx,lx,sx,Or.inl done⟩
    by_cases b : boundary P X.long
    · exact ⟨X,px,gx,wx,lx,sx,Or.inl b⟩
    cases move with
    | spin =>
      obtain ⟨pr,gr,wr,lr⟩ := spin_back P hc X gx
      exact ⟨_,back_composes P px pr,gr,wr.trans wx,lr.trans lx,sx,Or.inr (congrArg (moveLong (spinEquiv m)) eq)⟩
    | atZero h =>
      have hz : X.long 0=false := by rw [eq]; exact h
      have ha : X.long P.pivot=false := by
        cases val : X.long P.pivot
        · rfl
        · exact False.elim (b ⟨0,hz,by simpa only [turn_start] using val⟩)
      have xj0 : X.short j=false := sx ▸ j0
      have xj1 : X.short (turn j 1)=false := sx ▸ j1
      obtain ⟨pr,gr,wr,lr⟩ := anchored_zero_back P hc X gx hz ha j xj0 xj1
      exact ⟨_,back_composes P px pr,gr,wr.trans wx,lr.trans lx,sx,Or.inr (congrArg (moveLong (eOfIso P.perm)) eq)⟩

#print axioms escape_realization
end ReversalFormal.CoprimeThree
