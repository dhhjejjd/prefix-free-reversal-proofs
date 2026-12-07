import ReversalFormal.FixedCosetObstruction

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn)

abbrev NonfullBlocks (g b : Nat) := Fin g → NonFullRow (b*2)

def blockHole (A : NonfullBlocks g b) (p : Fin 2) : Prop :=
  ∃ (r : Fin g) (i : Fin (b*2)), (r.val+i.val)%2=p.val ∧ (A r).val i=false

theorem at_least_one_block_parity_hole (g0 : 0<g) (A : NonfullBlocks g b) :
    blockHole A 0 ∨ blockHole A 1 := by
  let r : Fin g := ⟨0,g0⟩
  obtain ⟨i,I⟩ := (A r).prop
  have H : (r.val+i.val)%2=0 ∨ (r.val+i.val)%2=1 := by omega
  rcases H with H|H
  · exact Or.inl ⟨r,i,H,I⟩
  · exact Or.inr ⟨r,i,H,I⟩

private def oppositeParity (r : Fin g) (p : Fin 2) : Fin 2 :=
  ⟨(r.val+p.val+1)%2,by omega⟩

private theorem oppositeParity_rule (r : Fin g) (p x : Fin 2) :
    x=oppositeParity r p ↔ (r.val+x.val)%2≠p.val := by
  rw [Fin.ext_iff]
  change x.val=(r.val+p.val+1)%2 ↔ _
  have := x.isLt
  have := p.isLt
  omega

/-- If one absolute parity is full, each block has only its other half
free, and each free half must contain a hole. -/
noncomputable def oneParityFullBlocks (g b : Nat) (p : Fin 2) :
    {A : NonfullBlocks g b // ¬blockHole A p} ≃ (Fin g→NonFullRow b) := by
  classical
  let E : Fin (b*2) ≃ Fin b × Fin 2 := splitParity rfl
  have ep (i : Fin (b*2)) : i.val%2=(E i).2.val := (splitParity_residue rfl i).symm
  have back (r : Fin g) (i : Fin (b*2)) :
      (E i).2=oppositeParity r p ↔ (r.val+i.val)%2≠p.val := by
    rw [oppositeParity_rule,←ep]; omega
  refine
    { toFun := fun A r => ⟨fun x => (A.val r).val (E.symm (x,oppositeParity r p)),?_⟩
      invFun := fun F => ⟨fun r => ⟨fun i => if (E i).2=oppositeParity r p then
        (F r).val (E i).1 else true,?_⟩,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨i,H⟩ := (A.val r).prop
    have J : (E i).2=oppositeParity r p :=
      (back r i).2 (fun F => A.prop ⟨r,i,F,H⟩)
    refine ⟨(E i).1,?_⟩
    change (A.val r).val (E.symm ((E i).1,oppositeParity r p))=false
    rwa [←J,Prod.eta,E.symm_apply_apply]
  · obtain ⟨x,X⟩ := (F r).prop
    refine ⟨E.symm (x,oppositeParity r p),?_⟩
    dsimp only
    rw [E.apply_symm_apply,if_pos rfl]
    exact X
  · rintro ⟨r,i,P,I⟩
    have N : (E i).2≠oppositeParity r p := fun Z => (back r i).1 Z P
    simp [N] at I
  · intro A
    apply Subtype.ext
    funext r
    apply Subtype.ext
    funext i
    change (if (E i).2=oppositeParity r p then (A.val r).val (E.symm ((E i).1,oppositeParity r p)) else true)=(A.val r).val i
    by_cases H : (E i).2=oppositeParity r p
    · rw [if_pos H,←H,Prod.eta,E.symm_apply_apply]
    · rw [if_neg H]
      apply Eq.symm
      apply Bool.eq_true_of_not_eq_false
      intro I
      exact A.prop ⟨r,i,Classical.not_not.1 (fun F => H ((back r i).2 F)),I⟩
  · intro F
    funext r
    apply Subtype.ext
    funext i
    change (if (E (E.symm (i,oppositeParity r p))).2=oppositeParity r p then
      (F r).val (E (E.symm (i,oppositeParity r p))).1 else true)=(F r).val i
    rw [E.apply_symm_apply,if_pos rfl]

private abbrev ShortProfile (e : Nat) := Fin 2→(Fin (e+1)→Bool)
private abbrev AltRow (e : Nat) := {s : Fin (e+1)→Bool // ¬EqNeighbor s}
private abbrev TieRow (e : Nat) := {s : Fin (e+1)→Bool // EqNeighbor s}

def jointPhase (A : NonfullBlocks g b) (B : ShortProfile e) : Prop :=
  ∃ p, blockHole A p ∧ EqNeighbor (B p)

private abbrev Packed (g b e : Nat) := NonfullBlocks g b × ShortProfile e
private abbrev PackedBad (g b e : Nat) := {X : Packed g b e // ¬jointPhase X.1 X.2}
private abbrev BlockFullAt (g b : Nat) (p : Fin 2) := {A : NonfullBlocks g b // ¬blockHole A p}

private noncomputable def splitBad (g0 : 0<g) :
    PackedBad g b e ≃
      ((NonfullBlocks g b × (AltRow e × AltRow e)) ⊕
       ((BlockFullAt g b 0 × (TieRow e × AltRow e)) ⊕
        (BlockFullAt g b 1 × (AltRow e × TieRow e)))) := by
  classical
  let profile (a c : Fin (e+1)→Bool) (i : Fin 2) := if i=0 then a else c
  have p0 (a c : Fin (e+1)→Bool) : profile a c 0=a := by simp [profile]
  have p1 (a c : Fin (e+1)→Bool) : profile a c 1=c := by simp [profile]
  have reconstruct (B : ShortProfile e) : profile (B 0) (B 1)=B := by
    funext i; fin_cases i <;> simp [profile]
  have fin2 (i : Fin 2) : i=0 ∨ i=1 := by fin_cases i <;> simp
  refine
    { toFun := fun X =>
        if c : EqNeighbor (X.val.2 0) then
          .inr (.inl (⟨X.val.1,fun H => X.prop ⟨0,H,c⟩⟩,⟨X.val.2 0,c⟩,
            ⟨X.val.2 1,fun d => by
              rcases at_least_one_block_parity_hole g0 X.val.1 with H|H
              · exact X.prop ⟨0,H,c⟩
              · exact X.prop ⟨1,H,d⟩⟩))
        else if d : EqNeighbor (X.val.2 1) then
          .inr (.inr (⟨X.val.1,fun H => X.prop ⟨1,H,d⟩⟩,⟨X.val.2 0,c⟩,⟨X.val.2 1,d⟩))
        else .inl (X.val.1,⟨X.val.2 0,c⟩,⟨X.val.2 1,d⟩)
      invFun := fun X => match X with
        | .inl (A,B,C) => ⟨(A,profile B.val C.val),by
            rintro ⟨r,H,J⟩
            rcases fin2 r with rfl|rfl
            · exact B.prop (by simpa only [Prod.snd,p0] using J)
            · exact C.prop (by simpa only [Prod.snd,p1] using J)⟩
        | .inr (.inl (A,B,C)) => ⟨(A.val,profile B.val C.val),by
            rintro ⟨r,H,J⟩
            rcases fin2 r with rfl|rfl
            · exact A.prop H
            · exact C.prop (by simpa only [Prod.snd,p1] using J)⟩
        | .inr (.inr (A,B,C)) => ⟨(A.val,profile B.val C.val),by
            rintro ⟨r,H,J⟩
            rcases fin2 r with rfl|rfl
            · exact B.prop (by simpa only [Prod.snd,p0] using J)
            · exact A.prop H⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro X
    by_cases A : EqNeighbor (X.val.2 0) <;> by_cases B : EqNeighbor (X.val.2 1) <;>
      simp only [dif_pos, dif_neg, A, B]
    all_goals
      apply Subtype.ext
      exact Prod.ext rfl (reconstruct X.val.2)
  · rintro (⟨A,B,C⟩|⟨⟨A,B,C⟩|⟨A,B,C⟩⟩)
    · have b := B.prop
      have c := C.prop
      simp only [p0,p1,dif_neg b,dif_neg c]
    · have b := B.prop
      simp only [p0,dif_pos b,p1]
    · have b := B.prop
      have c := C.prop
      simp only [p0,p1,dif_neg b,dif_pos c]

theorem jointPhase_count (g b e : Nat) (g0 : 0<g) (ev : Even (e+1)) :
    Nat.card {X : Packed g b e // jointPhase X.1 X.2} =
      (2^(b*2)-1)^g * 2^(2*(e+1)) -
        ((2^(b*2)-1)^g * 4 + 2*((2^b-1)^g * ((2^(e+1)-2)*2))) := by
  classical
  have bc : Nat.card Bool=2 := by simp
  have W : Nat.card (NonfullBlocks g b)=(2^(b*2)-1)^g := by
    rw [Nat.card_fun,nonFullRow_count,Nat.card_fin]
  have F (p : Fin 2) : Nat.card (BlockFullAt g b p)=(2^b-1)^g := by
    rw [Nat.card_congr (oneParityFullBlocks g b p),Nat.card_fun,nonFullRow_count,Nat.card_fin]
  have B := Nat.card_congr (splitBad (b:=b) (e:=e) g0)
  rw [Nat.card_sum,Nat.card_sum,Nat.card_prod,Nat.card_prod,Nat.card_prod,Nat.card_prod,
    Nat.card_prod,Nat.card_prod,W,F 0,F 1,alternating_count e ev,alternating_rows_count e ev] at B
  have A := Nat.card_congr (Equiv.sumCompl (fun X : Packed g b e => jointPhase X.1 X.2))
  rw [Nat.card_sum,Nat.card_prod,W,Nat.card_fun,Nat.card_fun,bc,Nat.card_fin,Nat.card_fin,←Nat.pow_mul] at A
  change Nat.card {X : Packed g b e // jointPhase X.1 X.2}+Nat.card (PackedBad g b e)=_ at A
  rw [B] at A
  rw [Nat.mul_comm (e+1) 2] at A
  have T : (2^b-1)^g*((2^(e+1)-2)*2)+(2^b-1)^g*(2*(2^(e+1)-2)) =
      2*((2^b-1)^g*((2^(e+1)-2)*2)) := by
    rw [Nat.mul_comm 2 (2^(e+1)-2),Nat.two_mul]
  rw [T] at A
  omega


private abbrev CosetCore (l d m g : Nat) :=
  {T : Mask (Pos l d m) // CoreOnly T ∧ AllLongCosetsHaveHole g T}

abbrev JointCore (l d m g : Nat) :=
  {T : Mask (Pos l d m) // CoreOnly T ∧ AllLongCosetsHaveHole g T ∧ HasLocalPhase T}

private def cosetCoordinates (E : (b*2)*g=l+1) (SE : d+1=(e+1)*2) :
    CosetCore l d m g ≃ (Packed g b e × (Fin m→Bool)) := by
  let J := longGrid l g (b*2) E
  let K := splitParity SE
  refine
    { toFun := fun T =>
        ((fun r => ⟨fun x => T.val (.long (J (x,r))),?_⟩,
          fun p j => T.val (.short (K.symm (j,p)))),fun i => T.val (.chain i))
      invFun := fun (X,c) => ⟨(fun z => match z with
          | .long i => (X.1 (J.symm i).2).val (J.symm i).1
          | .short i => X.2 (K i).2 (K i).1
          | .chain i => c i
          | _ => false),⟨rfl,rfl⟩,?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨x,X,X0⟩ := T.prop.2 r
    obtain ⟨⟨i,s⟩,V⟩ := J.surjective x
    have S : s=r := by
      apply Fin.ext
      have G : (J (i,s)).val%g=s.val := longGrid_residue l g _ E i s
      rw [V,X] at G
      exact G.symm
    subst s
    refine ⟨i,?_⟩
    change T.val (.long (J (i,r)))=false
    rwa [V]
  · intro r
    obtain ⟨i,I⟩ := (X.1 r).prop
    refine ⟨J (i,r),longGrid_residue l g _ E i r,?_⟩
    change (X.1 (J.symm (J (i,r))).2).val (J.symm (J (i,r))).1=false
    rwa [J.symm_apply_apply]
  · intro T
    apply Subtype.ext
    funext i
    cases i with
    | long j =>
      change T.val (.long (J (J.symm j)))=T.val (.long j)
      rw [J.apply_symm_apply]
    | short j =>
      change T.val (.short (K.symm (K j)))=T.val (.short j)
      rw [K.symm_apply_apply]
    | chain | finish | dead => first | rfl | exact T.prop.1.1.symm | exact T.prop.1.2.symm
  · rintro ⟨⟨A,B⟩,C⟩
    apply Prod.ext
    · apply Prod.ext
      · funext r
        apply Subtype.ext
        funext x
        change (A (J.symm (J (x,r))).2).val (J.symm (J (x,r))).1=(A r).val x
        rw [J.symm_apply_apply]
      · funext p j
        change B (K (K.symm (j,p))).2 (K (K.symm (j,p))).1=B p j
        rw [K.apply_symm_apply]
    · rfl

private theorem grid_parity (E : (b*2)*g=l+1) (odd : g%2=1) (i : Fin (b*2)) (r : Fin g) :
    (longGrid l g _ E (i,r)).val%2=(r.val+i.val)%2 := by
  change (r.val+g*i.val)%2=_
  have J : (g*i.val)%2=i.val%2 := by rw [Nat.mul_mod,odd,Nat.one_mul,Nat.mod_mod]
  rw [←Nat.add_mod_mod r.val (g*i.val) 2,J,Nat.add_mod_mod]

private theorem cosetCoordinates_local_iff (E : (b*2)*g=l+1) (SE : d+1=(e+1)*2)
    (odd : g%2=1) (q2 : q l d=2) (T : CosetCore l d m g) :
    HasLocalPhase T.val ↔ jointPhase ((cosetCoordinates E SE T).1.1) ((cosetCoordinates E SE T).1.2) := by
  let J := longGrid l g (b*2) E
  let K := splitParity SE
  constructor
  · intro V
    obtain ⟨x,y,P,Hx,Hy⟩ := find_tie_at T.val q2 V
    obtain ⟨⟨i,r⟩,H⟩ := J.surjective x
    let p := (K y).2
    have F : (r.val+i.val)%2=p.val := by
      have H' := grid_parity E odd i r
      change (J (i,r)).val%2=_ at H'
      rw [H,P] at H'
      exact H'.symm.trans (splitParity_residue SE y).symm
    refine ⟨p,⟨r,i,F,?_⟩,⟨(K y).1,?_⟩⟩
    · change T.val (.long (J (i,r)))=false
      rwa [H]
    · have S : K (turn y 2)=(turn (K y).1 1,p) := splitParity_step SE y
      change row T.val (K.symm (K y))=row T.val (K.symm (turn (K y).1 1,p))
      rw [←S,K.symm_apply_apply,K.symm_apply_apply]
      exact Hy
  · rintro ⟨p,⟨r,i,F,I⟩,⟨j,H⟩⟩
    let x := J (i,r)
    let y := K.symm (j,p)
    have P : x.val%2=y.val%2 := by
      rw [grid_parity E odd, F,←splitParity_residue SE y]
      change p.val=(K (K.symm (j,p))).2.val
      rw [K.apply_symm_apply]
    refine short_tie_at T.val q2 x y P I ?_
    have K' : K (turn y 2)=(turn j 1,p) := by
      rw [splitParity_step SE y]
      change (turn (K (K.symm (j,p))).1 1,(K (K.symm (j,p))).2)=_
      rw [K.apply_symm_apply]
    change row T.val y=row T.val (K.symm (turn j 1,p)) at H
    rwa [←K',K.symm_apply_apply] at H

theorem jointCore_count (E : (b*2)*g=l+1) (SE : d+1=(e+1)*2)
    (odd : g%2=1) (q2 : q l d=2) (ev : Even (e+1)) :
    Nat.card (JointCore l d m g) =
      2^m * ((2^(b*2)-1)^g * 2^(2*(e+1)) -
        ((2^(b*2)-1)^g * 4 + 2*((2^b-1)^g * ((2^(e+1)-2)*2)))) := by
  let F : JointCore l d m g ≃ {T : CosetCore l d m g // HasLocalPhase T.val} :=
    ⟨fun T => ⟨⟨T.val,T.prop.1,T.prop.2.1⟩,T.prop.2.2⟩,
      fun T => ⟨T.val.val,T.val.prop.1,T.val.prop.2,T.prop⟩,fun _ => rfl,fun _ => rfl⟩
  let A := (cosetCoordinates (m:=m) E SE)
  have GG (T : CosetCore l d m g) : HasLocalPhase T.val ↔ jointPhase (A T).1.1 (A T).1.2 :=
    cosetCoordinates_local_iff E SE odd q2 T
  let G : {T : CosetCore l d m g // HasLocalPhase T.val} ≃
      {Y : Packed g b e × (Fin m→Bool) // jointPhase Y.1.1 Y.1.2} := Equiv.subtypeEquiv A GG
  let H : {Y : Packed g b e × (Fin m→Bool) // jointPhase Y.1.1 Y.1.2} ≃
      {X : Packed g b e // jointPhase X.1 X.2} × (Fin m→Bool) :=
    ⟨fun Y => (⟨Y.val.1,Y.prop⟩,Y.val.2),
      fun Y => ⟨(Y.1.val,Y.2),Y.1.prop⟩,fun _ => rfl,fun _ => rfl⟩
  rw [Nat.card_congr (F.trans (G.trans H)),Nat.card_prod,jointPhase_count g b e (by omega) ev,Nat.card_fun,Nat.card_fin]
  have bc : Nat.card Bool=2 := by simp
  rw [bc,Nat.mul_comm]

/-- A sharper proved upper bound: count the intersection of the global
coset invariant and the local short compatibility condition, not merely
the smaller of two independent upper bounds. -/
theorem fixed_coset_phase_upper (P : Spec l d) (E : (b*2)*g=l+1)
    (gp : g∣P.pivot.val) (perm : PermutesLongCosets P g)
    (SE : d+1=(e+1)*2) (odd : g%2=1) (q2 : q l d=2) (ev : Even (e+1))
    (hd : 3*q l d≤d+1) (m : Nat) :
    Nat.card (Residuals (reverseLang (accepts (machine P m))))≤
      1+2^m * ((2^(b*2)-1)^g * 2^(2*(e+1)) -
        ((2^(b*2)-1)^g * 4 + 2*((2^b-1)^g * ((2^(e+1)-2)*2)))) := by
  classical
  have hl : 0<l := by
    have D : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
    obtain ⟨t,T⟩ := D
    omega
  have gL : g∣l+1 := ⟨b*2,by rw [←E,Nat.mul_comm]⟩
  have A (X : Reached (machine P m)) (n : X.val≠(machine P m).final) :
      CoreOnly X.val ∧ AllLongCosetsHaveHole g X.val ∧ HasLocalPhase X.val := by
    obtain ⟨w,W⟩ := X.prop
    have N : w≠[] := by rintro rfl; exact n W.symm
    exact ⟨W ▸ nonempty_reverse_core P w N,W ▸ reached_has_every_coset_hole P g gL gp perm w N,
      W ▸ reachable_has_local_phase hl P w N⟩
  let F (X : Reached (machine P m)) : Unit ⊕ JointCore l d m g :=
    if E : X.val=(machine P m).final then .inl () else .inr ⟨X.val,A X E⟩
  have I : Function.Injective F := by
    intro X Y H
    apply Subtype.ext
    by_cases x : X.val=(machine P m).final <;> by_cases y : Y.val=(machine P m).final
    · exact x.trans y.symm
    · simp [F,x,y] at H
    · simp [F,x,y] at H
    · simpa [F,x,y] using H
  have K := Nat.card_le_card_of_injective F I
  let Y := reverseResiduals P m hd
  rw [Nat.card_sum,Nat.card_congr (show Reached (machine P m) ≃ _ from
    ⟨Y.toFun,Y.invFun,Y.left_inv,Y.right_inv⟩),jointCore_count E SE odd q2 ev] at K
  simpa using K

theorem threeNonGen_joint_upper :
    Nat.card (Residuals (reverseLang (accepts (machine threeNonGen 1))))≤13497 := by
  have p : FixesLongCosets threeNonGen 3 := by intro x; rfl
  have E := fixed_coset_phase_upper (b:=1) (g:=3) (e:=3) threeNonGen (by decide)
    (by decide) p.permutes (by decide) (by decide) (by decide) (by decide) (by decide) 1
  exact E.trans (by decide)

end ReversalFormal.GeneralGates
