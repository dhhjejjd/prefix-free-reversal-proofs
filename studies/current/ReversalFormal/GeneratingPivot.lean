import ReversalFormal.ArbitraryEvenPhaseObstruction

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_zero pp)

private theorem mul_pos_coprime_inverse (p N : Nat) (cp : Nat.Coprime p N) (hn : 1<N) :
    ∃ z : Fin N, (p*z.val) ≡ 1 [MOD N] := by
  let f (x : Fin N) : Fin N := ⟨(p*x.val)%N,Nat.mod_lt _ (by omega)⟩
  have I : Function.Injective f := by
    intro a b H
    have E : p*a.val≡p*b.val [MOD N] := congrArg Fin.val H
    have J := Nat.ModEq.cancel_left_of_coprime cp.symm E
    exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using J)
  obtain ⟨z,H⟩ := (Finite.surjective_of_injective I) ⟨1,hn⟩
  exact ⟨z,by
    have E := congrArg Fin.val H
    change (p*z.val)%N=1 at E
    simpa [Nat.ModEq,Nat.mod_eq_of_lt hn] using E⟩

noncomputable def mulScale (p : Nat) (cp : Nat.Coprime p (l+1)) : Equiv.Perm (L l) :=
  Equiv.ofBijective (fun x => ⟨(p*x.val)%(l+1),Nat.mod_lt _ (by omega)⟩) (by
    have I : Function.Injective (fun x : L l => (⟨(p*x.val)%(l+1),Nat.mod_lt _ (by omega)⟩ : L l)) := by
      intro a b H
      have E : p*a.val≡p*b.val [MOD l+1] := congrArg Fin.val H
      have J := Nat.ModEq.cancel_left_of_coprime cp.symm E
      exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] using J)
    exact ⟨I,Finite.surjective_of_injective I⟩)

theorem mulScale_val (p : Nat) (cp : Nat.Coprime p (l+1)) (x : L l) :
    (mulScale p cp x).val=(p*x.val)%(l+1) := rfl

private theorem mulScale_zero (p : Nat) (cp : Nat.Coprime p (l+1)) : mulScale p cp 0=0 := by
  apply Fin.ext
  simp [mulScale_val]

private theorem mulScale_one (p : L l) (cp : Nat.Coprime p.val (l+1)) (hl : 0<l) :
    mulScale p.val cp (turn 0 1)=p := by
  apply Fin.ext
  rw [mulScale_val]
  have E : (turn (0:L l) 1).val=1 := by
    change (0+1)%(l+1)=1
    simp [Nat.mod_eq_of_lt (show 1<l+1 by omega)]
  rw [E,Nat.mul_one,Nat.mod_eq_of_lt p.isLt]

private theorem mulScale_turn (p : Nat) (cp : Nat.Coprime p (l+1)) (x : L l) (a : Nat) :
    mulScale p cp (turn x a)=turn (mulScale p cp x) (p*a) := by
  apply Fin.ext
  simp only [mulScale_val,turn]
  rw [Nat.mul_mod_mod,Nat.mod_add_mod,Nat.mul_add]

private theorem turn_modEq (x : Fin (l+1)) {a b : Nat} (E : a≡b [MOD l+1]) :
    turn x a=turn x b := Fin.ext ((Nat.ModEq.refl x.val).add E)

private theorem odd_of_coprime_two (p : Nat) (cp : Nat.Coprime p (l+1)) (E : 2∣l+1) :
    p%2=1 := by
  by_contra! H
  have D : 2∣p := Nat.dvd_of_mod_eq_zero (by omega)
  have F := Nat.dvd_gcd D E
  rw [cp] at F
  exact (by decide : ¬2∣1) F

private theorem scale_keeps_parity (p : Nat) (cp : Nat.Coprime p (l+1)) (E : 2∣l+1) (x : L l) :
    (mulScale p cp x).val%2=x.val%2 := by
  rw [mulScale_val,Nat.mod_mod_of_dvd _ E,Nat.mul_mod,odd_of_coprime_two p cp E,Nat.one_mul,Nat.mod_mod]

private theorem generating_exponents (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1))
    (q2 : q l d=2) (hd : 3*q l d≤d+1) :
    ∃ t s : Nat, 0<t ∧ 0<s ∧ t≡P.pivot.val [MOD l+1] ∧ t≡1 [MOD d+1] ∧
      (P.pivot.val*s)≡1 [MOD l+1] ∧ s≡1 [MOD d+1] := by
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have L2 : 1<l+1 := by obtain ⟨k,H⟩ := evL; omega
  obtain ⟨z,Z⟩ := mul_pos_coprime_inverse P.pivot.val (l+1) cp L2
  have o : P.pivot.val%2=1 := odd_of_coprime_two _ cp evL
  have oz : z.val%2=1 := by
    have F := Z.of_dvd evL
    change (P.pivot.val*z.val)%2=1 at F
    rw [Nat.mul_mod,o,Nat.one_mul,Nat.mod_mod] at F
    exact F
  have A : P.pivot.val≡1 [MOD (l+1).gcd (d+1)] := by rw [←q,q2]; exact o
  have B : z.val≡1 [MOD (l+1).gcd (d+1)] := by rw [←q,q2]; exact oz
  let t := Nat.chineseRemainder' A
  let s := Nat.chineseRemainder' B
  have t0 : 0<t.val := by
    have E := t.prop.2
    change t.val%(d+1)=1%(d+1) at E
    rw [show 1%(d+1)=1 from Nat.mod_eq_of_lt (by omega)] at E
    by_contra! H
    have Z : t.val=0 := by omega
    simp [Z] at E
  have s0 : 0<s.val := by
    have E := s.prop.2
    change s.val%(d+1)=1%(d+1) at E
    rw [show 1%(d+1)=1 from Nat.mod_eq_of_lt (by omega)] at E
    by_contra! H
    have Z : s.val=0 := by omega
    simp [Z] at E
  exact ⟨t.val,s.val,t0,s0,t.prop.1,t.prop.2,(s.prop.1.mul_left _).trans Z,s.prop.2⟩

private noncomputable def unitPivot (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1))
    (hl : 0<l) : Spec l d :=
  let e := mulScale P.pivot.val cp
  let f := Equiv.mk P.perm.toFun P.perm.invFun P.perm.left_inv P.perm.right_inv
  let g := e.trans (f.trans e.symm)
  ⟨turn 0 1, by
    intro H
    have E := congrArg e H
    rw [mulScale_one _ _ hl,mulScale_zero] at E
    exact P.pivot_ne_zero E,
    ⟨g,g.symm,g.left_inv,g.right_inv⟩,
    by change e.symm (P.perm.toFun (e 0))=0
       rw [show e 0=0 from mulScale_zero _ _,P.fixes_zero]
       exact (congrArg e.symm (show e 0=0 from mulScale_zero _ _)).symm.trans (e.symm_apply_apply 0)⟩

private def scalePos (e : Equiv.Perm (L l)) (d m : Nat) : Equiv.Perm (Pos l d m) where
  toFun
    | .long x => .long (e x)
    | .short x => .short x
    | .chain x => .chain x
    | .finish => .finish
    | .dead => .dead
  invFun
    | .long x => .long (e.symm x)
    | .short x => .short x
    | .chain x => .chain x
    | .finish => .finish
    | .dead => .dead
  left_inv := by intro x; cases x <;> simp
  right_inv := by intro x; cases x <;> simp

private theorem gate_scale (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1)) (hl : 0<l)
    (x : Pos l d m) :
    let e := mulScale P.pivot.val cp
    scalePos e d m (gate (unitPivot P cp hl) x)=gate P (scalePos e d m x) := by
  let e := mulScale P.pivot.val cp
  let U := unitPivot P cp hl
  change scalePos e d m (gate U x)=gate P (scalePos e d m x)
  have E0 : e 0=0 := mulScale_zero _ _
  have E1 : e U.pivot=P.pivot := mulScale_one _ _ hl
  have step (x : L l) : e (U.perm.toFun x)=P.perm.toFun (e x) := by
    change e (e.symm (P.perm.toFun (e x)))=_
    exact e.apply_symm_apply _
  cases x with
  | long x =>
    have z : e x=0 ↔ x=0 := by rw [←E0]; exact e.injective.eq_iff
    have p : e x=P.pivot ↔ x=U.pivot := by rw [←E1]; exact e.injective.eq_iff
    change scalePos e d m (gate U (.long x))=gate P (.long (e x))
    simp only [gate,z,p]
    split
    · rfl
    · split
      · rfl
      · change Pos.long (e (U.perm.toFun x))=Pos.long (P.perm.toFun (e x))
        rw [step]
  | short x =>
    change scalePos e d m (gate U (.short x))=gate P (.short x)
    simp only [gate]
    by_cases E : x=0 ∨ x=turn 0 (q l d)
    · rw [if_pos E,if_pos E]
      change Pos.long (e (U.perm.toFun U.pivot))=Pos.long (P.perm.toFun P.pivot)
      rw [step,E1]
    · rw [if_neg E,if_neg E]
      by_cases H : x=turn 0 (offset l d)
      · simp only [if_pos H]
        unfold chainHead
        split <;> rfl
      · simp only [if_neg H]
        rfl
  | chain x =>
    change scalePos e d m (nextChain l d x)=nextChain l d x
    unfold nextChain
    split <;> rfl
  | finish | dead => rfl


private theorem forward_spin_scale (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1))
    (t : Nat) (T : 0<t) (EqL : t≡P.pivot.val [MOD l+1]) (EqD : t≡1 [MOD d+1])
    (x : Pos l d m) :
    let e := scalePos (mulScale P.pivot.val cp) d m
    run (machine P m) (e x) (pp t)=e (spin x) := by
  let e := scalePos (mulScale P.pivot.val cp) d m
  change run (machine P m) (e x) (pp t)=e (spin x)
  cases x with
  | long x =>
    change run (machine P m) (.long (mulScale P.pivot.val cp x)) (pp t)=
      .long (mulScale P.pivot.val cp (turn x 1))
    rw [run_spin P _ (by simp [Core])]
    simp only [coreTurn,mulScale_turn,Nat.mul_one]
    exact congrArg Pos.long (turn_modEq _ EqL)
  | short x =>
    change run (machine P m) (.short x) (pp t)=.short (turn x 1)
    rw [run_spin P _ (by simp [Core])]
    exact congrArg Pos.short (turn_modEq _ EqD)
  | chain x =>
    change run (machine P m) (.chain x) (pp t)=.chain x
    rw [run_spin P _ (by simp [Core])]
    rfl
  | finish =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    change run (machine P m) .finish (true::pp n)=.dead
    exact dead_absorb P m _
  | dead => exact dead_absorb P m _

private theorem backward_spin_scale (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1)) (hl : 0<l)
    (s : Nat) (S : 0<s) (EqL : P.pivot.val*s≡1 [MOD l+1]) (EqD : s≡1 [MOD d+1])
    (x : Pos l d m) :
    let e := scalePos (mulScale P.pivot.val cp) d m
    e (run (machine (unitPivot P cp hl) m) x (pp s))=spin (e x) := by
  let e := scalePos (mulScale P.pivot.val cp) d m
  let U := unitPivot P cp hl
  change e (run (machine U m) x (pp s))=spin (e x)
  cases x with
  | long x =>
    rw [run_spin U _ (by simp [Core])]
    change Pos.long (mulScale P.pivot.val cp (turn x s))=Pos.long (turn (mulScale P.pivot.val cp x) 1)
    rw [mulScale_turn]
    exact congrArg Pos.long (turn_modEq _ EqL)
  | short x =>
    rw [run_spin U _ (by simp [Core])]
    exact congrArg Pos.short (turn_modEq _ EqD)
  | chain x =>
    rw [run_spin U _ (by simp [Core])]
    rfl
  | finish =>
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s≠0)
    change e (run (machine U m) .dead (pp n))=.dead
    rw [dead_absorb]
    rfl
  | dead =>
    rw [dead_absorb]
    rfl

def stretchSpin (n : Nat) : Word → Word
  | [] => []
  | a::w => (if a then pp n else [false]) ++ stretchSpin n w

private theorem forward_word_scale (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1)) (hl : 0<l)
    (t : Nat) (T : 0<t) (EqL : t≡P.pivot.val [MOD l+1]) (EqD : t≡1 [MOD d+1])
    (x : Pos l d m) (w : Word) :
    let e := scalePos (mulScale P.pivot.val cp) d m
    run (machine P m) (e x) (stretchSpin t w)=e (run (machine (unitPivot P cp hl) m) x w) := by
  let e := scalePos (mulScale P.pivot.val cp) d m
  let U := unitPivot P cp hl
  change run (machine P m) (e x) (stretchSpin t w)=e (run (machine U m) x w)
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [stretchSpin,run_append,run_cons]
    cases a
    · have E : run (machine P m) (e x) (if false then pp t else [false])=e (gate U x) :=
        (gate_scale P cp hl x).symm
      rw [E,ih]
      rfl
    · have E : run (machine P m) (e x) (if true then pp t else [false])=e (spin x) :=
        forward_spin_scale P cp t T EqL EqD x
      rw [E,ih]
      rfl

private theorem backward_word_scale (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1)) (hl : 0<l)
    (s : Nat) (S : 0<s) (EqL : P.pivot.val*s≡1 [MOD l+1]) (EqD : s≡1 [MOD d+1])
    (x : Pos l d m) (w : Word) :
    let e := scalePos (mulScale P.pivot.val cp) d m
    e (run (machine (unitPivot P cp hl) m) x (stretchSpin s w))=run (machine P m) (e x) w := by
  let e := scalePos (mulScale P.pivot.val cp) d m
  let U := unitPivot P cp hl
  change e (run (machine U m) x (stretchSpin s w))=run (machine P m) (e x) w
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [stretchSpin,run_append,run_cons,ih]
    cases a
    · exact congrArg (fun y => run (machine P m) y w) (gate_scale P cp hl x)
    · exact congrArg (fun y => run (machine P m) y w) (backward_spin_scale P cp hl s S EqL EqD x)

private theorem scale_final (P U : Spec l d) (e : Equiv.Perm (L l)) (x : Pos l d m) :
    (machine P m).final (scalePos e d m x)=(machine U m).final x := by
  cases x <;> rfl

private def pullScale (e : Equiv.Perm (L l)) (X : Mask (Pos l d m)) : Mask (Pos l d m) :=
  fun x => X (scalePos e d m x)

private theorem scale_local (e : Equiv.Perm (L l)) (ep : ∀ z, (e z).val%2=z.val%2)
    (q2 : q l d=2) (T : Mask (Pos l d m)) :
    HasLocalPhase (pullScale e T) ↔ HasLocalPhase T := by
  have move (U : Mask (Pos l d m)) (g : Equiv.Perm (L l)) (pg : ∀ z, (g z).val%2=z.val%2)
      (H : HasLocalPhase (pullScale g U)) : HasLocalPhase U := by
    obtain ⟨h,j,pc,h0,eq⟩ := find_tie_at (pullScale g U) q2 H
    exact short_tie_at U q2 (g h) j ((pg h).trans pc) h0 eq
  constructor
  · exact move T e ep
  · intro H
    apply move (pullScale e T) e.symm (fun x => by simpa using (ep (e.symm x)).symm)
    have E : pullScale e.symm (pullScale e T)=T := by
      funext x
      cases x <;> simp [pullScale,scalePos]
    rwa [E]

private theorem normalized_odd_iff (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1)) (hl : 0<l)
    (q2 : q l d=2) : OddPivotImage (unitPivot P cp hl) ↔ OddPivotImage P := by
  let e := mulScale P.pivot.val cp
  let U := unitPivot P cp hl
  have E : e (U.perm.toFun U.pivot)=P.perm.toFun P.pivot := by
    change e (e.symm (P.perm.toFun (e (turn 0 1))))=_
    rw [e.apply_symm_apply,mulScale_one _ _ hl]
  have F := scale_keeps_parity P.pivot.val cp (show 2∣l+1 from q2 ▸ Nat.gcd_dvd_left _ _) (U.perm.toFun U.pivot)
  change (e (U.perm.toFun U.pivot)).val%2=(U.perm.toFun U.pivot).val%2 at F
  rw [E] at F
  unfold OddPivotImage
  exact ⟨fun X => F.trans X,fun X => F.symm.trans X⟩

private theorem pullScale_hit_iff (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1)) (hl : 0<l)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (T : Mask (Pos l d m)) :
    Hit P m T ↔ Hit (unitPivot P cp hl) m (pullScale (mulScale P.pivot.val cp) T) := by
  let e := mulScale P.pivot.val cp
  let U := unitPivot P cp hl
  obtain ⟨t,s,t0,s0,tl,td,sl,sd⟩ := generating_exponents P cp q2 hd
  constructor
  · rintro ⟨w,W⟩
    refine ⟨(stretchSpin s w.reverse).reverse,funext (fun x => ?_)⟩
    rw [play_spec,List.reverse_reverse]
    change (machine U m).final (run (machine U m) x (stretchSpin s w.reverse))=
      T (scalePos e d m x)
    rw [←scale_final P U e,backward_word_scale P cp hl s s0 sl sd]
    exact (play_spec (machine P m) _ w (scalePos e d m x)).symm.trans (congrFun W (scalePos e d m x))
  · rintro ⟨w,W⟩
    refine ⟨(stretchSpin t w.reverse).reverse,funext (fun y => ?_)⟩
    obtain ⟨x,rfl⟩ := (scalePos e d m).surjective y
    rw [play_spec,List.reverse_reverse,forward_word_scale P cp hl t t0 tl td,scale_final]
    exact (play_spec (machine U m) _ w x).symm.trans (congrFun W x)


private theorem pullScale_inv (e : Equiv.Perm (L l)) (T : Mask (Pos l d m)) :
    pullScale e.symm (pullScale e T)=T := by
  funext x
  cases x <;> simp [pullScale,scalePos]

private theorem pullScale_inv' (e : Equiv.Perm (L l)) (T : Mask (Pos l d m)) :
    pullScale e (pullScale e.symm T)=T := by
  funext x
  cases x <;> simp [pullScale,scalePos]

private theorem scale_pos_inverse (e : Equiv.Perm (L l)) (x : Pos l d m) :
    scalePos e.symm d m (scalePos e d m x)=x := by
  cases x <;> simp [scalePos]

private theorem scale_pos_inverse' (e : Equiv.Perm (L l)) (x : Pos l d m) :
    scalePos e d m (scalePos e.symm d m x)=x := by
  cases x <;> simp [scalePos]

private theorem pushScale_rank (e : Equiv.Perm (L l)) (T : Mask (Pos l d m)) :
    canonicalPotential (pullScale e T)=canonicalPotential T := by
  classical
  let E := scalePos e d m
  have b : (ExitObstructions.occupied (pullScale e T)).image E=ExitObstructions.occupied T := by
    ext z
    simp only [Finset.mem_image,ExitObstructions.mem_occupied]
    constructor
    · rintro ⟨x,X,rfl⟩
      exact X
    · intro Z
      refine ⟨E.symm z,?_,E.apply_symm_apply _⟩
      change T (E (E.symm z))=true
      rwa [E.apply_symm_apply]
  have W : totalWeight (pullScale e T)=totalWeight T := by
    unfold totalWeight
    rw [←b,Finset.card_image_of_injective _ E.injective]
  have L : longMass (pullScale e T)=longMass T :=
    Equiv.sum_comp e (fun x => TopBand.bitCount (T (.long x)))
  unfold canonicalPotential
  rw [W,L]

private theorem pullScale_spin (U P : Spec l d) (e : Equiv.Perm (L l)) (s : Nat)
    (G : ∀ x : Pos l d m, scalePos e d m (gate U x)=gate P (scalePos e d m x))
    (Z : e 0=0)
    (H : ∀ k (x : Pos l d m), scalePos e d m (coreTurn k x)=coreTurn (s*k) (scalePos e d m x))
    (cap : Nat) (X : Mask (Pos l d m)) (R : CappedCoreRun U m cap X) :
    CappedCoreRun P m cap (pullScale e.symm X) := by
  induction R with
  | empty =>
    have E : pullScale e.symm (CoprimeThree.emptyMask : Mask (Pos l d m))=CoprimeThree.emptyMask := rfl
    rw [E]
    exact .empty
  | single H0 =>
    have E : pullScale e.symm (CoprimeThree.single (.long 0) : Mask (Pos l d m))=
        CoprimeThree.single (.long 0) := by
      funext x
      cases x with
      | long x =>
        have K : e.symm x=0 ↔ x=0 := by
          constructor
          · intro J
            simpa [Z] using congrArg e J
          · rintro rfl
            exact (congrArg e.symm Z).symm.trans (e.symm_apply_apply 0)
        simp [pullScale,scalePos,CoprimeThree.single,K]
      | short | chain | finish | dead => rfl
    rw [E]
    exact .single H0
  | @spin Y R k ih =>
    have E : pullScale e.symm (rotated Y k)=rotated (pullScale e.symm Y) (s*k) := by
      funext x
      have F := congrArg (scalePos e.symm d m) (H k (scalePos e.symm d m x))
      rw [scale_pos_inverse,scale_pos_inverse'] at F
      exact congrArg Y F
    rw [E]
    exact .spin ih _
  | @merge Y R K ih =>
    have E : pullScale e.symm (back U Y)=back P (pullScale e.symm Y) := by
      funext x
      have F := congrArg (scalePos e.symm d m) (G (scalePos e.symm d m x))
      rw [scale_pos_inverse,scale_pos_inverse'] at F
      exact congrArg Y F
    rw [E]
    apply CappedCoreRun.merge ih
    rw [←E,pushScale_rank]
    exact K

private theorem scale_rotate_forward (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1)) (t : Nat)
    (tl : t≡P.pivot.val [MOD l+1]) (td : t≡1 [MOD d+1]) (k : Nat) (x : Pos l d m) :
    let e := mulScale P.pivot.val cp
    scalePos e d m (coreTurn k x)=coreTurn (t*k) (scalePos e d m x) := by
  cases x with
  | long x =>
    change Pos.long (mulScale P.pivot.val cp (turn x k))=Pos.long (turn (mulScale P.pivot.val cp x) (t*k))
    rw [mulScale_turn,turn_modEq _ (tl.mul_right k)]
  | short x =>
    exact congrArg Pos.short (turn_modEq x (by simpa using (td.mul_right k).symm))
  | chain | finish | dead => rfl

private theorem scale_rotate_backward (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1)) (s : Nat)
    (sl : P.pivot.val*s≡1 [MOD l+1]) (sd : s≡1 [MOD d+1]) (k : Nat) (x : Pos l d m) :
    let e := mulScale P.pivot.val cp
    scalePos e.symm d m (coreTurn k x)=coreTurn (s*k) (scalePos e.symm d m x) := by
  let e := mulScale P.pivot.val cp
  apply (scalePos e d m).injective
  rw [scale_pos_inverse']
  cases x with
  | long x =>
    change Pos.long (turn x k)=Pos.long (e (turn (e.symm x) (s*k)))
    rw [mulScale_turn,e.apply_symm_apply]
    apply congrArg Pos.long
    apply turn_modEq
    rw [←Nat.mul_assoc]
    simpa using (sl.mul_right k).symm
  | short x => exact congrArg Pos.short (turn_modEq x (by simpa using (sd.mul_right k).symm))
  | chain | finish | dead => rfl

private theorem unitPivot_capped_iff (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1)) (hl : 0<l)
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (X : Mask (Pos l d m)) (b : Nat) :
    CappedCoreRun P m b X ↔
      CappedCoreRun (unitPivot P cp hl) m b (pullScale (mulScale P.pivot.val cp) X) := by
  let e := mulScale P.pivot.val cp
  let U := unitPivot P cp hl
  have z : e 0=0 := mulScale_zero _ _
  have zr : e.symm 0=0 := (congrArg e.symm z).symm.trans (e.symm_apply_apply 0)
  obtain ⟨t,s,_,_,tl,td,sl,sd⟩ := generating_exponents P cp q2 hd
  have rg (x : Pos l d m) : scalePos e.symm d m (gate P x)=gate U (scalePos e.symm d m x) := by
    have F := congrArg (scalePos e.symm d m) (gate_scale P cp hl (scalePos e.symm d m x))
    change scalePos e.symm d m (scalePos e d m (gate U (scalePos e.symm d m x)))=_
      at F
    rw [scale_pos_inverse,scale_pos_inverse'] at F
    exact F.symm
  constructor
  · intro R
    have E := pullScale_spin P U e.symm s rg zr (scale_rotate_backward P cp s sl sd) b X R
    exact E
  · intro R
    have E := pullScale_spin U P e t (gate_scale P cp hl) z (scale_rotate_forward P cp t tl td) b _ R
    rwa [pullScale_inv] at E


private theorem generating_reverse_count_transport (P : Spec l d)
    (cp : Nat.Coprime P.pivot.val (l+1)) (hl : 0<l) (q2 : q l d=2)
    (hd : 3*q l d≤d+1) (m : Nat) :
    Nat.card (Residuals (reverseLang (accepts (machine P m))))=
      Nat.card (Residuals (reverseLang (accepts (machine (unitPivot P cp hl) m)))) := by
  let U := unitPivot P cp hl
  let e := mulScale P.pivot.val cp
  have H (T : Mask (Pos l d m)) : Hit P m T ↔ Hit U m (pullScale e T) :=
    pullScale_hit_iff P cp hl q2 hd T
  let E : Reached (machine P m) ≃ Reached (machine U m) :=
    ⟨fun X => ⟨pullScale e X.val,(H X.val).1 X.prop⟩,
     fun X => ⟨pullScale e.symm X.val,(H _).2 (by rw [pullScale_inv']; exact X.prop)⟩,
     fun X => Subtype.ext (pullScale_inv e X.val),
     fun X => Subtype.ext (pullScale_inv e.symm X.val)⟩
  let a := reverseResiduals P m hd
  let b := reverseResiduals U m hd
  exact Nat.card_congr ((Equiv.mk a.toFun a.invFun a.left_inv a.right_inv).symm.trans
    (E.trans ⟨b.toFun,b.invFun,b.left_inv,b.right_inv⟩))

/-- No grid search over pivot choices: the whole global dichotomy
is invariant under a CRT rotation change and a proven permutation of labels. -/
theorem generating_pivot_global_dichotomy (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1))
    (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m) :
    (∀ T : Mask (Pos l d m), CoreOnly T → (Hit P m T ↔ HasLocalPhase T)) ↔ OddPivotImage P := by
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have hl : 0<l := by obtain ⟨x,H⟩ := evL; omega
  let U := unitPivot P cp hl
  let e := mulScale P.pivot.val cp
  have E := unit_pivot_two_phase_global_dichotomy U rfl q2 D4 hd m0
  have Q (T : Mask (Pos l d m)) : Hit P m T ↔ Hit U m (pullScale e T) :=
    pullScale_hit_iff P cp hl q2 hd T
  have R (T : Mask (Pos l d m)) : HasLocalPhase (pullScale e T) ↔ HasLocalPhase T :=
    scale_local e (scale_keeps_parity _ cp evL) q2 T
  rw [←normalized_odd_iff P cp hl q2,←E]
  constructor
  · intro H T C
    have K := H (pullScale e.symm T) (show CoreOnly (pullScale e.symm T) from C)
    rwa [Q,←R,pullScale_inv'] at K
  · intro H T C
    exact (Q T).trans ((H (pullScale e T) (show CoreOnly (pullScale e T) from C)).trans (R T))

theorem generating_pivot_count_dichotomy (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1))
    (q2 : q l d=2) (hd : 3*q l d≤d+1) (LE : l+1=h*2) (SE : d+1=(e+1)*2)
    (ev : Even (e+1)) (m0 : 0<m) :
    (Nat.card (Residuals (reverseLang (accepts (machine P m)))) =
      1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2)) ↔ OddPivotImage P := by
  have hl : 0<l := by omega
  rw [generating_reverse_count_transport P cp hl q2 hd m,←normalized_odd_iff P cp hl q2]
  exact unit_pivot_two_phase_count_dichotomy (unitPivot P cp hl) rfl q2 hd LE SE ev m0

theorem generating_pivot_uniform_peak (P : Spec l d) (cp : Nat.Coprime P.pivot.val (l+1))
    (odd : OddPivotImage P) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (loc : HasLocalPhase T) :
    ActualWordPeakLE P m T (canonicalPotential T+1) := by
  have evL : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
  have hl : 0<l := by obtain ⟨x,H⟩ := evL; omega
  let U := unitPivot P cp hl
  let e := mulScale P.pivot.val cp
  let Z := pullScale e T
  have LZ : HasLocalPhase Z := (scale_local e (scale_keeps_parity _ cp evL) q2 T).2 loc
  have OZ : OddPivotImage U := (normalized_odd_iff P cp hl q2).2 odd
  have R := odd_pivot_peak_all_lengths U OZ rfl q2 D4 hd m0 Z (show CoreOnly Z from C) LZ
  have B := ((actualWordPeakLE_iff_core U m Z C _).1 R).2
  have D := (coreWordPeakLE_iff_capped U m Z _).1 B
  have D' : CappedCoreRun U m (canonicalPotential T+1) Z := by
    dsimp only [Z] at *
    rwa [pushScale_rank] at D
  have W := (unitPivot_capped_iff P cp hl q2 hd T _).2 D'
  exact (actualWordPeakLE_iff_core P m T C _).2 ⟨by omega,
    (coreWordPeakLE_iff_capped P m T _).2 W⟩


/-- A nonunit generating pivot and a permutation which mixes the two
absolute parity rows. The count follows from conjugation, not exploration. -/
def generatingCrossWitness : Spec 9 11 :=
  let p : Equiv.Perm (Fin 10) := Equiv.swap 2 5
  ⟨3,by decide,⟨p,p.symm,p.left_inv,p.right_inv⟩,by decide⟩

theorem generatingCrossWitness_card :
    Nat.card (Residuals (reverseLang (accepts (machine generatingCrossWitness 1))))=8356857 :=
  ((generating_pivot_count_dichotomy (h:=5) (e:=5) (m:=1) generatingCrossWitness
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2
      (by unfold OddPivotImage; decide)).trans (by decide)


noncomputable def normalizeGeneratingPivot (P : Spec l d)
    (cp : Nat.Coprime P.pivot.val (l+1)) (hl : 0<l) : Spec l d :=
  unitPivot P cp hl

noncomputable def normalizeGeneratingMask (P : Spec l d)
    (cp : Nat.Coprime P.pivot.val (l+1)) (X : Mask (Pos l d m)) : Mask (Pos l d m) :=
  pullScale (mulScale P.pivot.val cp) X

/-- This is a threshold equivalence for every budget, not just preservation
of the one-unit upper bound. The seed cost is included on both sides. -/
theorem generating_pivot_exact_peak_transport (P : Spec l d)
    (cp : Nat.Coprime P.pivot.val (l+1)) (hl : 0<l) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (X : Mask (Pos l d m)) (C : CoreOnly X) (b : Nat) :
    ActualWordPeakLE P m X b ↔ ActualWordPeakLE (normalizeGeneratingPivot P cp hl) m
      (normalizeGeneratingMask P cp X) b := by
  let Z := normalizeGeneratingMask P cp X
  let U := normalizeGeneratingPivot P cp hl
  have CZ : CoreOnly Z := C
  change ActualWordPeakLE P m X b ↔ ActualWordPeakLE U m Z b
  rw [actualWordPeakLE_iff_core P m X C,actualWordPeakLE_iff_core U m Z CZ,
    coreWordPeakLE_iff_capped,coreWordPeakLE_iff_capped]
  exact and_congr Iff.rfl (unitPivot_capped_iff P cp hl q2 hd X b)

end ReversalFormal.GeneralGates
