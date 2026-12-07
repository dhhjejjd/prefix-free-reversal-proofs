import ReversalFormal.OddPivotComplete

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn)

/-- Start from the two alternating rows and transpose the two bits at
absolute indices 2 and 4. The two resulting ties have a common splice
color, without imposing period eight on the length. -/
def seamMask (l d m : Nat) : Mask (Pos l d m)
  | .long u => decide (u≠0)
  | .short j =>
    if j.val=2 then true else if j.val=4 then false else decide (j.val%4=0 ∨ j.val%4=1)
  | .chain _ => true
  | _ => false

private theorem seam_step_two (D : Nat) (DD : 8≤D) (x : Nat) (X : x<D) :
    (x+2)%D=2 ↔ x=0 := by
  by_cases h : x+2<D
  · rw [Nat.mod_eq_of_lt h]; omega
  · have E : x+2-D<D := by omega
    rw [Nat.mod_eq_sub_mod (by omega : D≤x+2),Nat.mod_eq_of_lt E]
    omega

private theorem seam_step_four (D : Nat) (DD : 8≤D) (x : Nat) (X : x<D) :
    (x+2)%D=4 ↔ x=2 := by
  by_cases h : x+2<D
  · rw [Nat.mod_eq_of_lt h]; omega
  · have E : x+2-D<D := by omega
    rw [Nat.mod_eq_sub_mod (by omega : D≤x+2),Nat.mod_eq_of_lt E]
    omega

private theorem seam_odd_alt (D4 : 4∣d+1) (j : S d) (odd : j.val%2=1) :
    row (seamMask l d m) j≠row (seamMask l d m) (turn j 2) := by
  intro T
  have D2 : 2∣d+1 := (show (2:Nat)∣4 by decide).trans D4
  have N : (turn j 2).val%2=1 := by rw [mod_turn _ _ D2]; omega
  have K : (turn j 2).val%4=(j.val+2)%4 := Nat.mod_mod_of_dvd _ D4
  have aj : j.val≠2 := by omega
  have bj : j.val≠4 := by omega
  have ax : (turn j 2).val≠2 := by omega
  have bx : (turn j 2).val≠4 := by omega
  have E := Bool.eq_iff_iff.1 T
  change (if j.val=2 then true else if j.val=4 then false else decide (j.val%4=0 ∨ j.val%4=1))=true ↔
    (if (turn j 2).val=2 then true else if (turn j 2).val=4 then false else decide ((turn j 2).val%4=0 ∨ (turn j 2).val%4=1))=true at E
  simp only [if_neg aj,if_neg bj,if_neg ax,if_neg bx,K,decide_eq_true_eq] at E
  omega

private theorem seam_even_tie (D4 : 4∣d+1) (DD : 8≤d+1) (j : S d) (ev : j.val%2=0)
    (tie : row (seamMask l d m) j=row (seamMask l d m) (turn j 2)) :
    j.val=0 ∨ j.val=4 := by
  have X := j.isLt
  have P : (turn j 2).val=2 ↔ j.val=0 := seam_step_two _ DD j.val X
  have Q : (turn j 2).val=4 ↔ j.val=2 := seam_step_four _ DD j.val X
  have K : (turn j 2).val%4=(j.val+2)%4 := Nat.mod_mod_of_dvd _ D4
  have E := Bool.eq_iff_iff.1 tie
  change (if j.val=2 then true else if j.val=4 then false else decide (j.val%4=0 ∨ j.val%4=1))=true ↔
    (if (turn j 2).val=2 then true else if (turn j 2).val=4 then false else decide ((turn j 2).val%4=0 ∨ (turn j 2).val%4=1))=true at E
  simp only [P,Q,K] at E
  by_cases A : j.val=0
  · exact Or.inl A
  by_cases B : j.val=4
  · exact Or.inr B
  by_cases C : j.val=2
  · simp [A,B,C] at E
  · simp only [if_neg A,if_neg B,if_neg C,decide_eq_true_eq] at E
    omega

theorem seamMask_diagnostics (P : Spec l d) (cross : (P.perm.toFun P.pivot).val%2=0)
    (q2 : q l d=2) (D4 : 4∣d+1) (DD : 8≤d+1) (m0 : 0<m) :
    CoreOnly (seamMask l d m) ∧ HasLocalPhase (seamMask l d m) ∧
      ¬Hit P m (seamMask l d m) ∧
      ∀ (Y : Mask (Pos l d m)) (k : Nat), CoreOnly Y →
        seamMask l d m=rotated (back P Y) k → ¬HasLocalPhase Y := by
  let T := seamMask l d m
  have holes (z : L l) : T (.long z)=false ↔ z=0 := by simp [T,seamMask]
  have one : row T 0=true := rfl
  have two : row T (turn 0 2)=true := by
    have v : (turn (0:S d) 2).val=2 := by
      change (0+2)%(d+1)=2
      simp [Nat.mod_eq_of_lt (show 2<d+1 by omega)]
    change (if (turn (0:S d) 2).val=2 then true else _)=true
    rw [if_pos v]
  have alt (j : S d) (N : j.val%2≠(0:L l).val%2) : row T j≠row T (turn j 2) := by
    apply seam_odd_alt D4
    change j.val%2≠0 at N
    omega
  have sp (j : S d) (E : j.val%2=(0:L l).val%2) (jt : row T j=row T (turn j 2)) :
      row T (turn j 1)=tailBit T m0 := by
    have v : (turn j 1).val=1 ∨ (turn j 1).val=5 := by
      change (j.val+1)%(d+1)=1 ∨ (j.val+1)%(d+1)=5
      rcases seam_even_tie D4 DD j E jt with Q|Q <;> rw [Q]
      · exact Or.inl (Nat.mod_eq_of_lt (by omega))
      · exact Or.inr (Nat.mod_eq_of_lt (by omega))
    change (if (turn j 1).val=2 then true else if (turn j 1).val=4 then false else
      decide ((turn j 1).val%4=0 ∨ (turn j 1).val%4=1))=true
    rcases v with E|E <;> simp [E]
  exact ⟨⟨rfl,rfl⟩,short_tie_at T q2 0 0 rfl ((holes 0).2 rfl) (one.trans two.symm),
    crossing_pivot_single_hole_obstruction P cross q2 (by omega) m0 T 0 holes ⟨0,one⟩ alt sp,
    fun Y k YC E => crossing_no_local_predecessor P cross q2 (by omega) m0 T 0 holes alt sp Y YC k E⟩

/-- Exact classification of when the local invariant is the whole reachable
core in this two-phase, unit-pivot family. With an even pivot image the
single-hole seam supplies a strict obstruction at every allowed length. -/
theorem unit_pivot_two_phase_global_dichotomy (P : Spec l d) (pivot : P.pivot=turn 0 1)
    (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m) :
    (∀ T : Mask (Pos l d m), CoreOnly T → (Hit P m T ↔ HasLocalPhase T)) ↔ OddPivotImage P := by
  constructor
  · intro All
    by_contra! H
    unfold OddPivotImage at H
    have cross : (P.perm.toFun P.pivot).val%2=0 := by omega
    have DD : 8≤d+1 := by obtain ⟨a,A⟩ := D4; omega
    obtain ⟨C,L,N,_⟩ := seamMask_diagnostics P cross q2 D4 DD m0
    exact N ((All _ C).2 L)
  · intro odd T C
    exact odd_pivot_reachable_iff P odd pivot q2 D4 hd m0 T C


/-- The same parity dichotomy decides whether the numerical local-profile
count is attained, even at D=12,20,... where the period-eight witness
cannot be used. -/
theorem unit_pivot_two_phase_count_dichotomy (P : Spec l d) (pivot : P.pivot=turn 0 1)
    (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (LE : l+1=h*2) (SE : d+1=(e+1)*2) (ev : Even (e+1)) (m0 : 0<m) :
    (Nat.card (Residuals (reverseLang (accepts (machine P m)))) =
      1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2)) ↔ OddPivotImage P := by
  have D4 : 4∣d+1 := by
    obtain ⟨r,R⟩ := ev
    refine ⟨r,?_⟩
    rw [SE,R]
    omega
  constructor
  · intro count
    by_contra! H
    unfold OddPivotImage at H
    have cross : (P.perm.toFun P.pivot).val%2=0 := by omega
    have DD : 8≤d+1 := by obtain ⟨a,A⟩ := D4; omega
    obtain ⟨C,L,N,_⟩ := seamMask_diagnostics P cross q2 D4 DD m0
    let M := {T : Mask (Pos l d m) // CoreOnly T ∧ HasLocalPhase T ∧ ¬Hit P m T}
    have pos : 0<Nat.card M := by
      haveI : Nonempty M := ⟨⟨seamMask l d m,C,L,N⟩⟩
      exact Nat.card_pos
    have E := reverse_card_add_missing_local P q2 hd LE SE ev m
    change _+Nat.card M=_ at E
    omega
  · intro odd
    exact (odd_pivot_model_end_to_end P odd pivot q2 hd LE SE ev m0).2.2


private def movingSeam (h : L l) (a : Fin ((d+1)/2)) (C : Fin (m-1)→Bool) : Mask (Pos l d m)
  | .long x => decide (x≠h)
  | .short j => row (seamMask l d m) (turn j (h.val%2+2*a.val))
  | .chain i => if I : i.val<m-1 then C ⟨i.val,I⟩ else true
  | _ => false

private theorem seam_marker (l d m : Nat) (D4 : 4∣d+1) (DD : 8≤d+1)
    (j : S d) (ev : j.val%2=0) :
    (row (seamMask l d m) j=true ∧ row (seamMask l d m) (turn j 2)=true) ↔ j=0 := by
  constructor
  · rintro ⟨A,B⟩
    rcases seam_even_tie D4 DD j ev (A.trans B.symm) with Q|Q
    · exact Fin.ext Q
    · change (if j.val=2 then true else if j.val=4 then false else decide (j.val%4=0 ∨ j.val%4=1))=true at A
      simp [Q] at A
  · rintro rfl
    refine ⟨rfl,?_⟩
    have V : (turn (0:S d) 2).val=2 := by
      change (0+2)%(d+1)=2
      simp [Nat.mod_eq_of_lt (show 2<d+1 by omega)]
    change (if (turn (0:S d) 2).val=2 then true else _)=true
    rw [if_pos V]

private theorem moving_seam_marker (h : L l) (a : Fin ((d+1)/2)) (C : Fin (m-1)→Bool)
    (D4 : 4∣d+1) (DD : 8≤d+1) (j : S d) (P : j.val%2=h.val%2) :
    (row (movingSeam h a C) j=true ∧ row (movingSeam h a C) (turn j 2)=true) ↔
      turn j (h.val%2+2*a.val)=0 := by
  let t := h.val%2+2*a.val
  change (row (seamMask l d m) (turn j t)=true ∧ row (seamMask l d m) (turn (turn j 2) t)=true) ↔ _
  have evD : 2∣d+1 := (show (2:Nat)∣4 by decide).trans D4
  have ev : (turn j t).val%2=0 := by rw [mod_turn _ _ evD]; dsimp [t]; omega
  rw [turn_plus_comm j 2 t]
  exact seam_marker l d m D4 DD (turn j t) ev

private theorem moving_seam_certified (P : Spec l d) (cross : (P.perm.toFun P.pivot).val%2=0)
    (q2 : q l d=2) (D4 : 4∣d+1) (DD : 8≤d+1) (m0 : 0<m)
    (h : L l) (a : Fin ((d+1)/2)) (C : Fin (m-1)→Bool) :
    CoreOnly (movingSeam h a C) ∧ HasLocalPhase (movingSeam h a C) ∧
      ¬Hit P m (movingSeam h a C) := by
  let T : Mask (Pos l d m) := movingSeam h a C
  let t := h.val%2+2*a.val
  have evD : 2∣d+1 := (show (2:Nat)∣4 by decide).trans D4
  have I (j : S d) : (turn j t).val%2=(j.val+h.val)%2 := by
    rw [mod_turn _ _ evD]
    dsimp [t]
    omega
  have sh (j : S d) (k : Nat) :
      row T (turn j k)=row (seamMask l d m) (turn (turn j t) k) := by
    change row (seamMask l d m) (turn (turn j k) t)=_
    rw [turn_plus_comm]
  obtain ⟨j,J⟩ := (Finite.surjective_of_injective
    (fun x y F => CoprimeThree.turn_inj t F) : Function.Surjective (fun x : S d => turn x t)) 0
  change turn j t=0 at J
  have pr : j.val%2=h.val%2 := by
    have E := I j
    rw [J,Fin.val_zero] at E
    omega
  have mk := (moving_seam_marker h a C D4 DD j pr).2 J
  have holes (x : L l) : T (.long x)=false ↔ x=h := by simp [T,movingSeam]
  have TB : tailBit T m0=true := by simp [tailBit,T,movingSeam]
  refine ⟨⟨rfl,rfl⟩,short_tie_at T q2 h j pr.symm ((holes h).2 rfl) (mk.1.trans mk.2.symm),?_⟩
  apply crossing_pivot_single_hole_obstruction P cross q2 (by omega) m0 T h holes ⟨j,mk.1⟩
  · intro z N
    change row (seamMask l d m) (turn z t)≠row T (turn z 2)
    rw [sh]
    exact seam_odd_alt D4 _ (by rw [I]; omega)
  · intro z E jt
    have f : (turn z t).val%2=0 := by rw [I]; omega
    rw [sh] at jt
    have sp := seam_even_tie D4 DD (turn z t) f jt
    rw [TB,sh]
    have v : (turn (turn z t) 1).val=1 ∨ (turn (turn z t) 1).val=5 := by
      change ((turn z t).val+1)%(d+1)=1 ∨ ((turn z t).val+1)%(d+1)=5
      rcases sp with Q|Q <;> rw [Q]
      · exact Or.inl (Nat.mod_eq_of_lt (by omega))
      · exact Or.inr (Nat.mod_eq_of_lt (by omega))
    change (if (turn (turn z t) 1).val=2 then true else if (turn (turn z t) 1).val=4 then false else
      decide ((turn (turn z t) 1).val%4=0 ∨ (turn (turn z t) 1).val%4=1))=true
    rcases v with E|E <;> simp [E]

/-- The missing local targets grow with the entire short length, not just
a period-eight subfamily. No hypothesis on the parity of the pivot itself. -/
theorem even_pivot_image_missing_linear_in_short (P : Spec l d)
    (cross : (P.perm.toFun P.pivot).val%2=0) (q2 : q l d=2)
    (D4 : 4∣d+1) (DD : 8≤d+1) (m0 : 0<m) :
    (l+1)*((d+1)/2)*2^(m-1) ≤ Nat.card
      {T : Mask (Pos l d m) // CoreOnly T ∧ HasLocalPhase T ∧ ¬Hit P m T} := by
  classical
  let F (x : (L l × Fin ((d+1)/2)) × (Fin (m-1)→Bool)) :
      {T : Mask (Pos l d m) // CoreOnly T ∧ HasLocalPhase T ∧ ¬Hit P m T} :=
    ⟨movingSeam x.1.1 x.1.2 x.2,moving_seam_certified P cross q2 D4 DD m0 x.1.1 x.1.2 x.2⟩
  have evD : 2∣d+1 := (show (2:Nat)∣4 by decide).trans D4
  have inj : Function.Injective F := by
    rintro ⟨⟨h,a⟩,A⟩ ⟨⟨g,b⟩,B⟩ eq
    have V : (movingSeam h a A : Mask (Pos l d m))=movingSeam g b B := congrArg Subtype.val eq
    have hg : h=g := by
      have E := congrFun V (.long h)
      simpa [movingSeam] using E
    subst g
    have ab : a=b := by
      let u := h.val%2+2*a.val
      let v := h.val%2+2*b.val
      obtain ⟨j,J⟩ := (Finite.surjective_of_injective
        (fun x y F => CoprimeThree.turn_inj u F) : Function.Surjective (fun x : S d => turn x u)) 0
      change turn j u=0 at J
      have pr : j.val%2=h.val%2 := by
        have E := mod_turn j u evD
        rw [J,Fin.val_zero] at E
        dsimp [u] at E
        omega
      have K := (moving_seam_marker h a A D4 DD j pr).2 J
      rw [V] at K
      have L : turn j v=0 := (moving_seam_marker h b B D4 DD j pr).1 K
      have e : turn (turn (0:S d) u) j.val=turn (turn (0:S d) v) j.val := by
        rw [turn_plus_comm,turn_plus_comm (a:=v),CoprimeThree.turn_start,J,L]
      have aa : u<d+1 := by
        have := a.isLt
        dsimp [u]
        omega
      have bb : v<d+1 := by
        have := b.isLt
        dsimp [v]
        omega
      have w := congrArg Fin.val (CoprimeThree.turn_inj _ e)
      change (0+u)%(d+1)=(0+v)%(d+1) at w
      simp only [Nat.zero_add,Nat.mod_eq_of_lt aa,Nat.mod_eq_of_lt bb] at w
      exact Fin.ext (by dsimp [u,v] at w; omega)
    subst b
    have AB : A=B := by
      funext z
      let i : Fin m := ⟨z.val,by have := z.isLt; omega⟩
      have E := congrFun V (.chain i)
      simpa [movingSeam,i,z.isLt] using E
    subst B
    rfl
  simpa [Nat.card_prod,Nat.card_fun] using Nat.card_le_card_of_injective F inj

theorem even_image_quantitative_reversal_upper (P : Spec l d)
    (cross : (P.perm.toFun P.pivot).val%2=0) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (LE : l+1=h*2) (SE : d+1=(e+1)*2) (ev : Even (e+1)) (m0 : 0<m) :
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) +(l+1)*((d+1)/2)*2^(m-1) ≤
      1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  have D4 : 4∣d+1 := by obtain ⟨r,R⟩ := ev; refine ⟨r,?_⟩; rw [SE,R]; omega
  have DD : 8≤d+1 := by obtain ⟨a,A⟩ := D4; omega
  rw [←reverse_card_add_missing_local P q2 hd LE SE ev m]
  exact Nat.add_le_add_left (even_pivot_image_missing_linear_in_short P cross q2 D4 DD m0) _


theorem even_pivot_image_example_10_12_1 :
    Nat.card (Residuals (reverseLang (accepts (machine (swapPivotSpec 9 11 (by decide)) 1))))≤8356797 := by
  have E := even_image_quantitative_reversal_upper (h:=5) (e:=5) (m:=1)
    (swapPivotSpec 9 11 (by decide)) (swapPivotSpec_crosses ..) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  change Nat.card (Residuals (reverseLang (accepts (machine (swapPivotSpec 9 11 (by decide)) 1))))+60≤8356857 at E
  omega

end ReversalFormal.GeneralGates
