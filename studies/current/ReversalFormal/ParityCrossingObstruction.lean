import ReversalFormal.ParityComplete

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_zero turn_inj emptyMask single)

private theorem shifted_gate_anchor (P : Spec l d) (T Y : Mask (Pos l d m))
    (v : Nat) (E : T=rotated (pre (machine P m) false Y) v) :
    ∃ k ≤ Nat.lcm (l+1) (d+1), rotated T k=pre (machine P m) false Y := by
  let N := Nat.lcm (l+1) (d+1)
  let k := N-v%N
  refine ⟨k,by dsimp [k]; omega,?_⟩
  rw [E,rotated_comp,rotated_mod (pre (machine P m) false Y) (k+v)]
  have np : 0<N := Nat.lcm_pos (by omega) (by omega)
  have R : (k+v)%N=0 := by
    rw [←Nat.add_mod_mod k v N]
    have J : k+v%N=N := by dsimp [k]; have := Nat.mod_lt v np; omega
    rw [J,Nat.mod_self]
  change rotated (pre (machine P m) false Y) ((k+v)%N)=_
  rw [R]
  funext x
  cases x <;> simp [rotated,coreTurn,turn_zero]

/-- Even pivot image and a synchronized single-hole necklace forbid
every locally admissible ordinary gate predecessor. -/
theorem crossing_no_local_predecessor (P : Spec l d)
    (cross : (P.perm.toFun P.pivot).val%2=0)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (h : L l)
    (holes : ∀ z : L l, T (.long z)=false ↔ z=h)
    (alt : ∀ j : S d, j.val%2≠h.val%2 → row T j≠row T (turn j 2))
    (spliceMatch : ∀ j : S d, j.val%2=h.val%2 → row T j=row T (turn j 2) →
      row T (turn j 1)=tailBit T m0)
    (Y : Mask (Pos l d m)) (YC : CoreOnly Y) (v : Nat) (E : T=rotated (back P Y) v) :
    ¬HasLocalPhase Y := by
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have evD : 2∣d+1 := q2 ▸ Nat.gcd_dvd_right _ _
  have tau1 : tau d=1 := by simp [tau,show d+1≠3 by omega]
  have sp1 : splice l d=turn (0:S d) 1 := by simp [splice,offset,q2]
  have dup2 : dup l d=turn (0:S d) 2 := by simp [dup,q2]
  intro loc
  obtain ⟨k,K,eq⟩ := shifted_gate_anchor P T Y v E
  have eqL (x : L l) : Y (gate P (.long x))=T (.long (turn x k)) :=
    (congrFun eq (.long x)).symm
  have eqS (x : S d) : Y (gate P (.short x))=row T (turn x k) :=
    (congrFun eq (.short x)).symm
  have hEq : turn 0 k=h := by
    apply (holes _).1
    have H := eqL 0
    rw [gate,if_pos rfl,YC.1] at H
    exact H.symm
  have jEq : (turn (0:S d) k).val%2=h.val%2 := by
    have J := mod_turn (0:L l) k evL
    rw [hEq] at J
    rw [mod_turn _ _ evD]
    simpa using J.symm
  have jt : row T (turn (0:S d) k)=row T (turn (turn 0 k) 2) := by
    have V := eqS 0
    have U := eqS (dup l d)
    rw [gate,if_pos (Or.inl rfl)] at V
    rw [gate,if_pos (Or.inr rfl),dup2,turn_plus_comm] at U
    exact V.symm.trans U
  have longEven (x : L l) (F : Y (.long x)=false) : x.val%2=0 := by
    let z := P.perm.invFun x
    have p : P.perm.toFun z=x := P.perm.right_inv x
    by_cases Z : z=0
    · rw [Z,P.fixes_zero] at p
      rw [←p,Fin.val_zero]
    by_cases V : z=P.pivot
    · rw [V] at p
      exact p ▸ cross
    have u := eqL z
    rw [gate,if_neg Z,if_neg V,p,F] at u
    exact (Z (turn_inj k (((holes _).1 u.symm).trans hEq.symm))).elim
  have tail : Y (.short (turn (turn 0 1) 1))=tailBit T m0 := by
    let i : Fin m := ⟨m-1,by omega⟩
    have Kc := (congrFun eq (.chain i)).symm
    change Y (gate P (.chain i))=T (.chain i) at Kc
    rw [gate,nextChain,dif_neg (by dsimp [i]; omega),show offset l d=1 by simp [offset,q2],tau1,←turn_add] at Kc
    exact Kc
  have evenrow (y : S d) (even : y.val%2=0) :
      row Y y=row T (turn (turn y d) k) := by
    let x := turn y d
    have xy : turn x 1=y := by rw [show x=turn y d from rfl,turn_add,CoprimeThree.turn_period]
    have odd : x.val%2=1 := by
      have G := mod_turn x 1 evD
      rw [xy,even] at G
      omega
    have n0 : x≠0 := fun H => by simp [H] at odd
    have n2 : x≠dup l d := by
      intro H
      rw [H,dup2,mod_turn _ _ evD] at odd
      simp at odd
    have J := eqS x
    rw [gate,if_neg (fun E => E.elim n0 n2)] at J
    by_cases sp : x=splice l d
    · have xy2 : y=turn (turn 0 1) 1 := by rw [←xy,sp,sp1]
      have R := spliceMatch (turn 0 k) jEq jt
      have sh : turn x k=turn (turn 0 k) 1 := by rw [sp,sp1,turn_plus_comm]
      change row Y y=row T (turn x k)
      rw [xy2,sh,R]
      exact tail
    · rw [if_neg sp,tau1,xy] at J
      exact J
  obtain ⟨i,I⟩ := loc
  have il : (turn (0:L l) i).val%2=0 := longEven _ I.1
  have is : (turn (0:S d) i).val%2=0 := by
    rw [mod_turn _ _ evL] at il
    rw [mod_turn _ _ evD]
    simpa using il
  have sh : turn (dup l d) i=turn (turn (0:S d) i) 2 := by rw [dup2,turn_plus_comm]
  have Talt : row T (turn (turn (turn (0:S d) i) d) k) ≠
      row T (turn (turn (turn (turn (0:S d) i) d) k) 2) := by
    apply alt
    have Ak := mod_turn (0:L l) k evL
    rw [hEq] at Ak
    rw [turn_add,mod_turn _ _ evD]
    rw [Fin.val_zero,Nat.zero_add] at Ak
    obtain ⟨x,E⟩ := evD
    have O : d%2=1 := by omega
    omega
  have J := I.2
  change row Y (turn 0 i)=row Y (turn (dup l d) i) at J
  rw [sh,evenrow _ is,evenrow _ ((same_step _ evD).trans is)] at J
  rw [turn_plus_comm _ 2 d,turn_plus_comm _ 2 k] at J
  exact Talt J


/-- A last-gate obstruction in the genuine two-phase model. The long
permutation can be arbitrary except that it sends the pivot to the
even phase. Opposite short alternation is not enough by itself: every
available splice must also agree with the chain tail. -/
theorem crossing_pivot_single_hole_obstruction (P : Spec l d)
    (cross : (P.perm.toFun P.pivot).val%2=0)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (h : L l)
    (holes : ∀ z : L l, T (.long z)=false ↔ z=h)
    (ones : ∃ j : S d, row T j=true)
    (alt : ∀ j : S d, j.val%2≠h.val%2 → row T j≠row T (turn j 2))
    (spliceMatch : ∀ j : S d, j.val%2=h.val%2 → row T j=row T (turn j 2) →
      row T (turn j 1)=tailBit T m0) :
    ¬Hit P m T := by
  have hl : 0<l := by
    have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
    obtain ⟨x,E⟩ := evL
    omega
  obtain ⟨s,sone⟩ := ones
  rintro ⟨w,W⟩
  have nw : w≠[] := by
    rintro rfl
    have E := congrFun W (.short s)
    change false=row T s at E
    rw [sone] at E
    contradiction
  rcases general_last_gate P w nw with E|⟨v,E⟩|⟨Y,v,bw,hw,Yeq,E⟩
  · have J := congrFun (W.symm.trans E) (.short s)
    rw [show T (.short s)=true from sone] at J
    contradiction
  · have J := congrFun (W.symm.trans E) (.short s)
    have zero : rotated (single (.long 0)) v (.short s : Pos l d m)=false := rfl
    rw [show T (.short s)=true from sone,zero] at J
    contradiction
  have YC : CoreOnly Y := Yeq.symm ▸ nonempty_reverse_core P bw hw
  have loc : HasLocalPhase Y := Yeq.symm ▸ reachable_has_local_phase hl P bw hw
  exact crossing_no_local_predecessor P cross q2 hd m0 T h holes alt spliceMatch Y YC v
    (W.symm.trans E) loc

/-- A lifted cyclic word of period 8. Both possible equal-pair starts in its
active phase have the same splice color, unlike a single flipped bit. -/
def crossingPattern (n : Nat) : Bool := decide (n%8=0 ∨ n%8=1 ∨ n%8=2 ∨ n%8=5)

private theorem pattern_osc (n : Nat) (odd : n%2=1) :
    crossingPattern n≠crossingPattern (n+2) := by
  intro E
  have I := Bool.eq_iff_iff.1 E
  simp only [crossingPattern,decide_eq_true_eq] at I
  omega

private theorem pattern_splice (n : Nat) (even : n%2=0)
    (tie : crossingPattern n=crossingPattern (n+2)) : crossingPattern (n+1)=true := by
  have I := Bool.eq_iff_iff.1 tie
  simp only [crossingPattern,decide_eq_true_eq] at I ⊢
  omega

private theorem pattern_eleven (n : Nat) (even : n%2=0) :
    crossingPattern n=true ∧ crossingPattern (n+2)=true ↔ n%8=0 := by
  simp only [crossingPattern,decide_eq_true_eq]
  omega

def crossingMask (h : L l) (a : Fin 4) (C : Fin (m-1) → Bool) : Mask (Pos l d m)
  | .long u => decide (u≠h)
  | .short j => crossingPattern (j.val+(h.val%2+2*a.val))
  | .chain i => if I : i.val<m-1 then C ⟨i.val,I⟩ else true
  | _ => false

private theorem crossing_step (h : L l) (a : Fin 4) (C : Fin (m-1) → Bool)
    (D8 : 8∣d+1) (j : S d) (k : Nat) :
    row (crossingMask h a C) (turn j k)=crossingPattern (j.val+(h.val%2+2*a.val)+k) := by
  change crossingPattern (((j.val+k)%(d+1))+(h.val%2+2*a.val))=_
  simp only [crossingPattern]
  have E : (((j.val+k)%(d+1))+(h.val%2+2*a.val))%8=
      (j.val+(h.val%2+2*a.val)+k)%8 := by
    rw [←Nat.mod_add_mod, Nat.mod_mod_of_dvd _ D8, Nat.mod_add_mod]
    congr 1
    omega
  rw [E]

private theorem anchor_for_crossing (h : L l) (a : Fin 4) (D8 : 8∣d+1) :
    ∃ j : S d, j.val%2=h.val%2 ∧ (j.val+(h.val%2+2*a.val))%8=0 := by
  have d8 : 8≤d+1 := Nat.le_of_dvd (by omega) D8
  let b := h.val%2+2*a.val
  let j : S d := ⟨(8-b)%8,by omega⟩
  have ah := a.isLt
  refine ⟨j,?_,?_⟩ <;> dsimp [j,b] <;> omega

theorem crossingMask_diagnostics (P : Spec l d) (cross : (P.perm.toFun P.pivot).val%2=0)
    (q2 : q l d=2) (D8 : 8∣d+1) (m0 : 0<m) (h : L l) (a : Fin 4)
    (C : Fin (m-1) → Bool) :
    CoreOnly (crossingMask (d:=d) h a C) ∧ HasLocalPhase (crossingMask (d:=d) h a C) ∧
      (¬Hit P m (crossingMask h a C)) ∧
      (∀ (Y : Mask (Pos l d m)) (k : Nat), CoreOnly Y →
        crossingMask h a C=rotated (back P Y) k → ¬HasLocalPhase Y) := by
  let T : Mask (Pos l d m) := crossingMask h a C
  have d8 : 8≤d+1 := Nat.le_of_dvd (by omega) D8
  obtain ⟨j,par,V⟩ := anchor_for_crossing (d:=d) h a D8
  have pair := (pattern_eleven (j.val+(h.val%2+2*a.val)) (by omega)).2 V
  have J : row T j=true := pair.1
  have D : row T (turn j 2)=true := (crossing_step h a C D8 j 2).trans pair.2
  have H (z : L l) : T (.long z)=false ↔ z=h := by simp [T,crossingMask]
  have Ctail : tailBit T m0=true := by simp [tailBit,T,crossingMask]
  have Alt (z : S d) (parity : z.val%2≠h.val%2) : row T z≠row T (turn z 2) := by
    rw [show row T z=crossingPattern (z.val+(h.val%2+2*a.val)) from rfl,crossing_step h a C D8]
    exact pattern_osc _ (by omega)
  have Sp (z : S d) (parity : z.val%2=h.val%2) (eq : row T z=row T (turn z 2)) :
      row T (turn z 1)=tailBit T m0 := by
    have ep : crossingPattern (z.val+(h.val%2+2*a.val))=crossingPattern (z.val+(h.val%2+2*a.val)+2) :=
      eq.trans (crossing_step h a C D8 z 2)
    rw [Ctail,show row T (turn z 1)=_ from crossing_step h a C D8 z 1]
    exact pattern_splice _ (by omega) ep
  refine ⟨⟨rfl,rfl⟩,short_tie_at T q2 h j par.symm ((H h).2 rfl) (J.trans D.symm),?_,?_⟩
  · exact crossing_pivot_single_hole_obstruction P cross q2 (by omega) m0 T h H ⟨j,J⟩ Alt Sp
  · intro Y k YC E
    exact crossing_no_local_predecessor P cross q2 (by omega) m0 T h H Alt Sp Y YC k E

theorem crossingMask_good_blocked (P : Spec l d) (cross : (P.perm.toFun P.pivot).val%2=0)
    (q2 : q l d=2) (D8 : 8∣d+1) (m0 : 0<m) (h : L l) (a : Fin 4)
    (C : Fin (m-1) → Bool) :
    CoreOnly (crossingMask (d:=d) h a C) ∧ HasLocalPhase (crossingMask (d:=d) h a C) ∧
      ¬Hit P m (crossingMask h a C) := by
  obtain ⟨A,B,C',_⟩ := crossingMask_diagnostics P cross q2 D8 m0 h a C
  exact ⟨A,B,C'⟩

/-- Symbolic lower bound, not a table search: independently select the hole,
one of four phases of the period-eight word, and m−1 arbitrary chain bits. -/
theorem crossing_missing_local_count (P : Spec l d) (cross : (P.perm.toFun P.pivot).val%2=0)
    (q2 : q l d=2) (D8 : 8∣d+1) (m0 : 0<m) :
    (l+1)*4*2^(m-1) ≤ Nat.card {T : Mask (Pos l d m) // CoreOnly T ∧ HasLocalPhase T ∧ ¬Hit P m T} := by
  classical
  let F (x : (L l × Fin 4) × (Fin (m-1)→Bool)) :
      {T : Mask (Pos l d m) // CoreOnly T ∧ HasLocalPhase T ∧ ¬Hit P m T} :=
    ⟨crossingMask x.1.1 x.1.2 x.2,crossingMask_good_blocked P cross q2 D8 m0 x.1.1 x.1.2 x.2⟩
  have I : Function.Injective F := by
    rintro ⟨⟨h,a⟩,C⟩ ⟨⟨g,b⟩,B⟩ eq
    have V : (crossingMask h a C : Mask (Pos l d m))=crossingMask g b B := congrArg Subtype.val eq
    have hg : h=g := by
      have E := congrFun V (.long h)
      simpa [crossingMask] using E
    subst g
    have ab : a=b := by
      obtain ⟨j,W,T⟩ := anchor_for_crossing (d:=d) h a D8
      have H := (pattern_eleven (j.val+(h.val%2+2*a.val)) (by omega)).2 T
      have J : row (crossingMask h a C : Mask (Pos l d m)) j=true := H.1
      have K : row (crossingMask h a C : Mask (Pos l d m)) (turn j 2)=true :=
        (crossing_step h a C D8 j 2).trans H.2
      rw [V] at J K
      have R := (pattern_eleven (j.val+(h.val%2+2*b.val)) (by omega)).1
        ⟨J,(crossing_step h b B D8 j 2).symm.trans K⟩
      exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
    subst b
    have CB : C=B := by
      funext z
      let i : Fin m := ⟨z.val,by have := z.isLt; omega⟩
      have E := congrFun V (.chain i)
      simpa [crossingMask,i,z.isLt] using E
    subst B
    rfl
  simpa [Nat.card_prod,Nat.card_fun,Nat.card_eq_fintype_card (α:=Bool)] using Nat.card_le_card_of_injective F I


/-- Exact accounting identity for the two-phase family, valid even when
the long permutation does not preserve phases. Every local-but-unreachable
core mask subtracts exactly one distinct residual. -/
theorem reverse_card_add_missing_local (P : Spec l d) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (LE : l+1=h*2) (SE : d+1=(e+1)*2) (ev : Even (e+1)) (m : Nat) :
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) +
      Nat.card {T : Mask (Pos l d m) // CoreOnly T ∧ HasLocalPhase T ∧ ¬Hit P m T} =
        1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  classical
  have hl : 0<l := by omega
  let Missing := {T : Mask (Pos l d m) // CoreOnly T ∧ HasLocalPhase T ∧ ¬Hit P m T}
  let Good := {T : LocalCore l d m // Hit P m T.val}
  let NonHit := {T : LocalCore l d m // ¬Hit P m T.val}
  have HN : Nat.card NonHit=Nat.card Missing := Nat.card_congr
    (show NonHit ≃ Missing from
      ⟨fun T => ⟨T.val.val,T.val.prop.1,T.val.prop.2,T.prop⟩,
        fun T => ⟨⟨T.val,T.prop.1,T.prop.2.1⟩,T.prop.2.2⟩,fun _ => rfl,fun _ => rfl⟩)
  have Split : Nat.card Good+Nat.card Missing=Nat.card (LocalCore l d m) := by
    have E := Nat.card_congr (Equiv.sumCompl (fun T : LocalCore l d m => Hit P m T.val))
    rw [Nat.card_sum] at E
    change Nat.card Good+Nat.card NonHit=_ at E
    rwa [HN] at E
  let R (u : Unit ⊕ Good) : Reached (machine P m) :=
    match u with
    | .inl _ => ⟨(machine P m).final,⟨[],rfl⟩⟩
    | .inr X => ⟨X.val.val,X.prop⟩
  have I : Function.Injective R := by
    intro u v E
    have H := congrArg Subtype.val E
    cases u with
    | inl u =>
      cases v with
      | inl v => cases u; cases v; rfl
      | inr v =>
        have K := congrFun H (.finish : Pos l d m)
        change true=v.val.val .finish at K
        rw [v.val.prop.1.1] at K
        contradiction
    | inr u =>
      cases v with
      | inl v =>
        have K := congrFun H (.finish : Pos l d m)
        change u.val.val .finish=true at K
        rw [u.val.prop.1.1] at K
        contradiction
      | inr v => exact congrArg Sum.inr (Subtype.ext (Subtype.ext H))
  have Sur : Function.Surjective R := by
    intro Y
    obtain ⟨w,W⟩ := Y.prop
    by_cases N : w=[]
    · subst w
      exact ⟨.inl (),Subtype.ext W⟩
    · have C : CoreOnly Y.val := W ▸ nonempty_reverse_core P w N
      have L : HasLocalPhase Y.val := W ▸ reachable_has_local_phase hl P w N
      exact ⟨.inr ⟨⟨Y.val,C,L⟩,Y.prop⟩,Subtype.ext rfl⟩
  let Er := reverseResiduals P m hd
  have E := Nat.card_congr ((Equiv.ofBijective R ⟨I,Sur⟩).trans
    ⟨Er.toFun,Er.invFun,Er.left_inv,Er.right_inv⟩)
  rw [Nat.card_sum,show Nat.card Unit=1 by simp [Nat.card_eq_fintype_card]] at E
  change _+Nat.card Missing=_ 
  rw [←E, Nat.add_assoc, Split, Nat.card_congr (localProfileEquiv LE SE q2),good_rows_count h e m ev]

theorem crossing_reversal_count_strict (P : Spec l d) (cross : (P.perm.toFun P.pivot).val%2=0)
    (q2 : q l d=2) (D8 : 8∣d+1) (m0 : 0<m)
    (LE : l+1=h*2) (SE : d+1=(e+1)*2) (ev : Even (e+1)) :
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) +(l+1)*4*2^(m-1) ≤
        1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  have d8 : 8≤d+1 := Nat.le_of_dvd (by omega) D8
  rw [←reverse_card_add_missing_local P q2 (by omega) LE SE ev m]
  exact Nat.add_le_add_left (crossing_missing_local_count P cross q2 D8 m0) _

/-- Explicit infinite family of crossed permutations: swap 1 and 2. -/
def swapPivotSpec (l d : Nat) (LL : 3≤l+1) : Spec l d := by
  let x : L l := ⟨1,by omega⟩
  let y : L l := ⟨2,by omega⟩
  let p := Equiv.swap x y
  exact ⟨x,by intro E; have H := congrArg Fin.val E; contradiction,
    ⟨p,p.symm,p.left_inv,p.right_inv⟩,Equiv.swap_apply_of_ne_of_ne (by
      intro E; have H := congrArg Fin.val E; contradiction) (by
      intro E; have H := congrArg Fin.val E; contradiction)⟩

theorem swapPivotSpec_crosses (l d : Nat) (LL : 3≤l+1) :
    ((swapPivotSpec l d LL).perm.toFun (swapPivotSpec l d LL).pivot).val%2=0 := by
  change (Equiv.swap (⟨1,by omega⟩ : L l) ⟨2,by omega⟩ ⟨1,by omega⟩).val%2=0
  rw [Equiv.swap_apply_left]
  change (2:Nat)%2=0
  decide

theorem infinite_crossed_two_phase_gap (u m : Nat) (up : 0<u) (m0 : 0<m) :
    let l := 4*u+1
    let P := swapPivotSpec l 7 (by dsimp [l]; omega)
    prefixFree (accepts (machine P m)) ∧
      Nat.card (Residuals (accepts (machine P m)))=4*u+2+8+m+2 ∧
      Nat.card (Residuals (reverseLang (accepts (machine P m))))+(4*u+2)*4*2^(m-1) ≤
        1+2^m*(2^(4*u+2+8)-(2^(2*u+2)+14)^2) := by
  dsimp only
  let l := 4*u+1
  let P := swapPivotSpec l 7 (by dsimp [l]; omega)
  have H : q l 7=2 := by
    have E : (l+1)%8=2 ∨ (l+1)%8=6 := by dsimp [l]; omega
    change (l+1).gcd 8=2
    rw [Nat.gcd_comm (l+1) 8,Nat.gcd_rec]
    -- Euclidean reduction leaves only the two fixed residues 2 and 6.
    rcases E with E|E <;> rw [E] <;> decide
  refine ⟨isPrefixFree P m,?_,?_⟩
  · rw [source_card P m (by rw [H]; decide)]
  · have res := crossing_reversal_count_strict P (swapPivotSpec_crosses ..) H (by decide) m0
      (h:=2*u+1) (e:=3) (by dsimp [l]; omega) (by decide) (by decide)
    have E : 2*(2*u+1)=4*u+2 := by omega
    rw [E] at res
    simpa [l,show 2*u+1+1=2*u+2 by omega] using res


theorem crossed_6_8_1_is_not_parity_preserving_count :
    Nat.card (Residuals (reverseLang (accepts (machine (swapPivotSpec 5 7 (by decide)) 1))))≤30945 := by
  have E := (infinite_crossed_two_phase_gap 1 1 (by decide) (by decide)).2.2
  change Nat.card (Residuals (reverseLang (accepts (machine (swapPivotSpec 5 7 (by decide)) 1))))+24≤30969 at E
  omega

end ReversalFormal.GeneralGates
