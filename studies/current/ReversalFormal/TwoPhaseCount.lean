import ReversalFormal.TwoPhaseComplete

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn)
open scoped BigOperators

def splitParity (E : n=h*2) : Fin n ≃ Fin h × Fin 2 :=
  (Fin.castOrderIso E).toEquiv.trans finProdFinEquiv.symm

theorem splitParity_residue (E : n=h*2) (x : Fin n) :
    ((splitParity E x).2).val=x.val%2 := by rfl

theorem splitParity_join_val (E : n=h*2) (i : Fin h) (j : Fin 2) :
    ((splitParity E).symm (i,j)).val=j.val+2*i.val := rfl

theorem splitParity_step {d e : Nat} (E : d+1=(e+1)*2) (x : S d) :
    splitParity E (turn x 2)=(turn (splitParity E x).1 1,(splitParity E x).2) := by
  let v := splitParity E x
  apply (splitParity E).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Fin.ext
  rw [splitParity_join_val]
  have xval : x.val=v.2.val+2*v.1.val := by
    rw [←splitParity_join_val E v.1 v.2]
    exact congrArg Fin.val ((splitParity E).symm_apply_apply x).symm
  change (x.val+2)%(d+1)=v.2.val+2*((v.1.val+1)%(e+1))
  have B := v.1.isLt
  have C := v.2.isLt
  rw [congrArg (fun y : Nat => (x.val+2)%y) E,xval]
  by_cases H : v.1.val+1<e+1
  · have K : v.2.val+2*v.1.val+2<(e+1)*2 := by omega
    rw [Nat.mod_eq_of_lt H,Nat.mod_eq_of_lt K]
    omega
  · have K : v.1.val+1=e+1 := by omega
    have J : v.2.val+2*v.1.val+2=v.2.val+(e+1)*2 := by omega
    rw [K,J]
    simp only [Nat.mod_self,Nat.mul_zero,Nat.add_zero]
    exact (Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt (by omega))

private abbrev Profile (h e : Nat) := (Fin h→Bool) × (Fin (e+1)→Bool)
private abbrev Rows (h e m : Nat) := (Fin 2→Profile h e) × (Fin m→Bool)

private def HasHole (f : Fin h → Bool) : Prop := ∃ i, f i=false

private def RowGood (p : Profile h e) : Prop := HasHole p.1 ∧ EqNeighbor p.2

private def RowsGood (p : Rows h e m) : Prop := ∃ j, RowGood (p.1 j)

private def ofRows (LE : l+1=h*2) (SE : d+1=(e+1)*2)
    (p : Rows h e m) : Mask (Pos l d m)
  | .long x => (p.1 (splitParity LE x).2).1 (splitParity LE x).1
  | .short x => (p.1 (splitParity SE x).2).2 (splitParity SE x).1
  | .chain x => p.2 x
  | _ => false

private def toRows (LE : l+1=h*2) (SE : d+1=(e+1)*2)
    (T : Mask (Pos l d m)) : Rows h e m :=
  (fun j => (fun i => T (.long ((splitParity LE).symm (i,j))),
    fun i => T (.short ((splitParity SE).symm (i,j)))), fun i => T (.chain i))

private def coreProfileEquiv (LE : l+1=h*2) (SE : d+1=(e+1)*2) :
    {T : Mask (Pos l d m) // CoreOnly T} ≃ Rows h e m where
  toFun T := toRows LE SE T.val
  invFun p := ⟨ofRows LE SE p,⟨rfl,rfl⟩⟩
  left_inv T := by
    apply Subtype.ext
    funext x
    cases x with
    | finish => exact T.prop.1.symm
    | dead => exact T.prop.2.symm
    | chain i => rfl
    | long i => simp [ofRows,toRows]
    | short i => simp [ofRows,toRows]
  right_inv p := by
    apply Prod.ext
    · funext j
      apply Prod.ext <;> funext i <;> simp [ofRows,toRows]
    · rfl

private theorem rowsGood_iff (LE : l+1=h*2) (SE : d+1=(e+1)*2) (q2 : q l d=2)
    (p : Rows h e m) : RowsGood p ↔ HasLocalPhase (ofRows LE SE p) := by
  constructor
  · rintro ⟨r,⟨i,A⟩,⟨j,B⟩⟩
    let x := (splitParity LE).symm (i,r)
    let y := (splitParity SE).symm (j,r)
    have xl : splitParity LE x=(i,r) := (splitParity LE).apply_symm_apply _
    have ys : splitParity SE y=(j,r) := (splitParity SE).apply_symm_apply _
    have Z : x.val%2=y.val%2 := by
      rw [←splitParity_residue LE x,←splitParity_residue SE y,xl,ys]
    apply short_tie_at (ofRows LE SE p) q2 x y Z
    · simp [ofRows,xl,A]
    · unfold row
      simp [ofRows,ys,splitParity_step,B]
  · intro H
    obtain ⟨x,y,P,Hx,Hy⟩ := find_tie_at _ q2 H
    have same : (splitParity LE x).2=(splitParity SE y).2 := by
      apply Fin.ext
      simpa only [splitParity_residue] using P
    refine ⟨(splitParity SE y).2,⟨(splitParity LE x).1,?_⟩,⟨(splitParity SE y).1,?_⟩⟩
    · rwa [←same]
    · unfold row at Hy
      simpa only [ofRows,splitParity_step] using Hy

def localProfileEquiv (LE : l+1=h*2) (SE : d+1=(e+1)*2) (q2 : q l d=2) :
    LocalCore l d m ≃ {p : Rows h e m // RowsGood p} := by
  let flatten : LocalCore l d m ≃ {T : {T : Mask (Pos l d m) // CoreOnly T} // HasLocalPhase T.val} :=
    ⟨fun T => ⟨⟨T.val,T.prop.1⟩,T.prop.2⟩,fun T => ⟨T.val.val,T.val.prop,T.prop⟩,
      fun _ => rfl,fun _ => rfl⟩
  exact flatten.trans (Equiv.subtypeEquiv (coreProfileEquiv LE SE) (fun T => by
    have E := (coreProfileEquiv LE SE).symm_apply_apply T
    change (⟨ofRows LE SE (toRows LE SE T.val),⟨rfl,rfl⟩⟩ : {T : Mask (Pos l d m) // CoreOnly T})=T at E
    have K := congrArg Subtype.val E
    change ofRows LE SE (toRows LE SE T.val)=T.val at K
    change HasLocalPhase T.val ↔ RowsGood (toRows LE SE T.val)
    rw [rowsGood_iff LE SE q2,K]))


private noncomputable def badProfileEquiv (h e : Nat) :
    {p : Profile h e // ¬RowGood p} ≃
      ((Fin h→Bool) × {s : Fin (e+1)→Bool // ¬EqNeighbor s}) ⊕
      ({u : Fin h→Bool // ¬HasHole u} × {s : Fin (e+1)→Bool // EqNeighbor s}) := by
  classical
  let e' :
      ((Fin h→Bool) × {s : Fin (e+1)→Bool // ¬EqNeighbor s}) ⊕
      ({u : Fin h→Bool // ¬HasHole u} × {s : Fin (e+1)→Bool // EqNeighbor s}) ≃
      {p : Profile h e // ¬RowGood p} :=
    { toFun := fun t => match t with
        | .inl ⟨u,s⟩ => ⟨⟨u,s.val⟩,fun G => s.prop G.2⟩
        | .inr ⟨u,s⟩ => ⟨⟨u.val,s.val⟩,fun G => u.prop G.1⟩
      invFun := fun p => if A : EqNeighbor p.val.2 then
        .inr (⟨p.val.1,fun G => p.prop ⟨G,A⟩⟩,⟨p.val.2,A⟩) else
        .inl (p.val.1,⟨p.val.2,A⟩)
      left_inv := by
        intro t
        rcases t with ⟨u,s⟩|⟨u,s⟩
        · simp only [dif_neg s.prop]
        · simp only [dif_pos s.prop]
      right_inv := by
        intro p
        by_cases A : EqNeighbor p.val.2
        · simp only [dif_pos A]
        · simp only [dif_neg A] }
  exact e'.symm

private theorem full_row_count (h : Nat) : Nat.card {u : Fin h→Bool // ¬HasHole u}=1 := by
  let E : {u : Fin h→Bool // ¬HasHole u} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨fun _ => true,by simp [HasHole]⟩
      left_inv := by
        intro u
        apply Subtype.ext
        funext i
        exact (Bool.eq_true_of_not_eq_false fun H => u.prop ⟨i,H⟩).symm
      right_inv := by intro p; cases p; rfl }
  simpa using Nat.card_congr E

theorem alternating_count (e : Nat) (ev : Even (e+1)) :
    Nat.card {B : Fin (e+1)→Bool // ¬EqNeighbor B}=2 := by
  classical
  have E := Nat.card_congr (Equiv.sumCompl (fun B : Fin (e+1)→Bool => EqNeighbor B))
  rw [Nat.card_sum,alternating_rows_count e ev] at E
  have F : Nat.card (Fin (e+1)→Bool)=2^(e+1) := by simp
  rw [F] at E
  have P : 0<(2:Nat)^e := by positivity
  have U : 2≤(2:Nat)^(e+1) := by rw [Nat.pow_succ]; omega
  omega

private theorem bad_profile_count (h e : Nat) (ev : Even (e+1)) :
    Nat.card {p : Profile h e // ¬RowGood p}=2^(h+1)+(2^(e+1)-2) := by
  have E := Nat.card_congr (badProfileEquiv h e)
  rw [Nat.card_sum,Nat.card_prod,Nat.card_prod,full_row_count,alternating_count e ev,
    alternating_rows_count e ev,one_mul] at E
  have X : Nat.card (Fin h→Bool)=2^h := by simp
  rw [X,←Nat.pow_succ] at E
  exact E

private def badRowsEquiv (h e m : Nat) :
    {p : Rows h e m // ¬RowsGood p} ≃
      (Fin 2→{p : Profile h e // ¬RowGood p}) × (Fin m→Bool) where
  toFun p := (fun j => ⟨p.val.1 j,fun H => p.prop ⟨j,H⟩⟩,p.val.2)
  invFun z := ⟨(fun j => (z.1 j).val,z.2),fun ⟨j,H⟩ => (z.1 j).prop H⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem good_rows_count (h e m : Nat) (ev : Even (e+1)) :
    Nat.card {p : Rows h e m // RowsGood p} =
      2^m * (2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  classical
  let bad := (2^(h+1)+(2^(e+1)-2))^2
  let all := 2^(2*h+2*(e+1))
  have B := Nat.card_congr (badRowsEquiv h e m)
  rw [Nat.card_prod,Nat.card_fun,bad_profile_count h e ev] at B
  have BC : Nat.card {p : Rows h e m // ¬RowsGood p}=bad*2^m := by
    simpa [bad] using B
  have C : Nat.card (Rows h e m)=all*2^m := by
    change Nat.card ((Fin 2→Profile h e) × (Fin m→Bool))=_
    rw [Nat.card_prod,Nat.card_fun,Nat.card_prod]
    have BoolC : Nat.card Bool=2 := by simp
    simp only [Nat.card_fun,Nat.card_fin,BoolC]
    dsimp [all]
    rw [←Nat.pow_add,←Nat.pow_mul]
    congr 2
    omega
  have E := Nat.card_congr (Equiv.sumCompl (RowsGood : Rows h e m→Prop))
  rw [Nat.card_sum,BC,C] at E
  change Nat.card {p : Rows h e m // RowsGood p}=2^m*(all-bad)
  rw [Nat.mul_sub, Nat.mul_comm (2^m) all,Nat.mul_comm (2^m) bad]
  omega

/-- Exact number of residuals of the actual reversed binary DFA in the
two-phase identity model. Long length is 2h and short length is 2(e+1). -/
theorem two_phase_reversal_card (P : Spec l d) (idPerm : ∀ x, P.perm.toFun x=x)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (LE : l+1=h*2) (SE : d+1=(e+1)*2) (ev : Even (e+1))
    (L4 : 4≤l+1) (m0 : 0<m) :
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) =
      1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  have D4 : 4∣d+1 := by
    obtain ⟨r,R⟩ := ev
    refine ⟨r,?_⟩
    rw [SE,R]
    omega
  have E := Nat.card_congr (two_phase_residual_equiv P idPerm pivot1 q2 D4 hd L4 m0)
  rw [Nat.card_sum,Nat.card_congr (localProfileEquiv LE SE q2),good_rows_count h e m ev] at E
  simpa using E.symm


theorem two_phase_standard_6_8_1 :
    Nat.card (Residuals (reverseLang (accepts (machine (standardSpec 5 7 (by decide)) 1))))=30969 := by
  rw [two_phase_reversal_card (h:=3) (e:=3) _ (by intro; rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide

theorem two_phase_standard_10_12_1 :
    Nat.card (Residuals (reverseLang (accepts (machine (standardSpec 9 11 (by decide)) 1))))=8356857 := by
  rw [two_phase_reversal_card (h:=5) (e:=5) _ (by intro; rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  decide


/-- Prefix-freeness and both minimal state counts for one explicit binary
machine, with no separate accessibility or minimization assumptions. -/
theorem two_phase_standard_end_to_end {h e m : Nat} (L4 : 2≤h) (ev : Even (e+1))
    (H : 3≤e+1) (cop : Nat.Coprime h (e+1)) (m0 : 0<m) :
    let l := 2*h-1
    let d := 2*(e+1)-1
    let P := standardSpec l d (by dsimp [l]; omega)
    let A := machine P m
    prefixFree (accepts A) ∧
    Nat.card (Residuals (accepts A)) = 2*h+2*(e+1)+m+2 ∧
    Nat.card (Residuals (reverseLang (accepts A))) =
      1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  dsimp only
  let l := 2*h-1
  let d := 2*(e+1)-1
  have LE : l+1=h*2 := by dsimp [l]; omega
  have SE : d+1=(e+1)*2 := by dsimp [d]; omega
  have q2 : q l d=2 := by
    unfold q
    rw [LE,SE,Nat.gcd_mul_right,show h.gcd (e+1)=1 from cop,one_mul]
  have hd : 3*q l d≤d+1 := by rw [q2,SE]; omega
  let P := standardSpec l d (by dsimp [l]; omega)
  change prefixFree (accepts (machine P m)) ∧ _ ∧ _
  refine ⟨isPrefixFree P m,?_,?_⟩
  · change Nat.card (Residuals (accepts (machine P m)))=_
    rw [source_card P m hd]
    omega
  · exact two_phase_reversal_card P (fun _ => rfl) (by
      apply Fin.ext
      have v : (1:Nat)<l+1 := by omega
      simp [P,standardSpec,turn,Nat.mod_eq_of_lt v]) q2 hd LE SE ev (by omega) m0

end ReversalFormal.GeneralGates
