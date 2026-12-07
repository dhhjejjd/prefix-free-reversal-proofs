import ReversalFormal.GeneratingPivot

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_zero single emptyMask)

def FixesLongCosets (P : Spec l d) (g : Nat) : Prop :=
  ∀ x : L l, (P.perm.toFun x).val%g=x.val%g

def PermutesLongCosets (P : Spec l d) (g : Nat) : Prop :=
  ∀ x y : L l, (P.perm.toFun x).val%g=(P.perm.toFun y).val%g ↔ x.val%g=y.val%g

theorem FixesLongCosets.permutes {P : Spec l d} {g : Nat} (H : FixesLongCosets P g) :
    PermutesLongCosets P g := by
  intro x y
  rw [H x,H y]

def AllLongCosetsHaveHole (g : Nat) (T : Mask (Pos l d m)) : Prop :=
  ∀ r : Fin g, ∃ x : L l, x.val%g=r.val ∧ T (.long x)=false

theorem spin_coset_holes (g : Nat) (G : g∣l+1) (T : Mask (Pos l d m)) (k : Nat)
    (H : AllLongCosetsHaveHole g T) : AllLongCosetsHaveHole g (rotated T k) := by
  intro r
  have pos : 0<g := Nat.zero_lt_of_lt r.isLt
  let q : Fin g := ⟨(r.val+k)%g,Nat.mod_lt _ pos⟩
  obtain ⟨x,X,S⟩ := H q
  obtain ⟨y,Y⟩ := (Finite.surjective_of_injective
      (fun x y F => CoprimeThree.turn_inj k F) : Function.Surjective (fun x : L l => turn x k)) x
  change turn y k=x at Y
  refine ⟨y,?_,?_⟩
  · have M : (turn y k).val%g=(y.val+k)%g := Nat.mod_mod_of_dvd _ G
    rw [Y,X] at M
    change (r.val+k)%g=(y.val+k)%g at M
    have E : r.val≡y.val [MOD g] := Nat.ModEq.add_right_cancel' k M
    exact (show y.val%g=r.val%g from E.symm).trans (Nat.mod_eq_of_lt r.isLt)
  · change T (.long (turn y k))=false
    rwa [Y]

private theorem gate_coset_holes (P : Spec l d) (g : Nat) (G : g∣P.pivot.val)
    (perm : PermutesLongCosets P g) (T : Mask (Pos l d m)) (C : CoreOnly T)
    (H : AllLongCosetsHaveHole g T) : AllLongCosetsHaveHole g (back P T) := by
  intro r
  by_cases U : r.val=0
  · exact ⟨0,by simp [U],by simpa [back,gate] using C.1⟩
  · obtain ⟨z,Z,_⟩ := H r
    let k : Fin g := ⟨(P.perm.toFun z).val%g,Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩
    obtain ⟨x,X,X0⟩ := H k
    let y := P.perm.invFun x
    have E : P.perm.toFun y=x := P.perm.right_inv x
    have R : y.val%g=r.val := by
      apply ((perm y z).1 ?_).trans Z
      rw [E]
      exact X
    have ny : y≠0 := fun J => by rw [J,Fin.val_zero,Nat.zero_mod] at R; exact U R.symm
    have np : y≠P.pivot := fun J => by
      rw [J,Nat.mod_eq_zero_of_dvd G] at R
      exact U R.symm
    exact ⟨y,R,by simp [back,gate,ny,np,E,X0]⟩

/-- The nonlinear orbit restriction comes from the requirement that the
long permutation send a pivot coset to a (possibly different) coset. No parity hypothesis
or short-cycle length hypothesis is used. -/
theorem reached_has_every_coset_hole (P : Spec l d) (g : Nat) (gL : g∣l+1) (gp : g∣P.pivot.val)
    (perm : PermutesLongCosets P g) (w : Word) (nw : w≠[]) :
    AllLongCosetsHaveHole g (play (machine P m) (machine P m).final w) := by
  have gn : g<l+1 := by
    have p0 : 0<P.pivot.val := Nat.pos_of_ne_zero (fun E => P.pivot_ne_zero (Fin.ext E))
    exact (Nat.le_of_dvd p0 gp).trans_lt P.pivot.isLt
  induction w using List.reverseRecOn with
  | nil => exact (nw rfl).elim
  | append_singleton w b ih =>
    rw [play_append]
    by_cases E : w=[]
    · subst w
      cases b
      · change AllLongCosetsHaveHole g (pre (machine P m) false (machine P m).final)
        rw [first_pre]
        intro r
        by_cases R : r.val=0
        · have pg : 0<g := Nat.zero_lt_of_lt r.isLt
          let y : L l := ⟨g,gn⟩
          have ne : y≠0 := fun E => by have H := congrArg Fin.val E; change g=0 at H; omega
          exact ⟨y,by change g%g=r.val; simp [R],by simp [single,ne]⟩
        · let y : L l := ⟨r.val,r.isLt.trans gn⟩
          have ne : y≠0 := fun E => R (congrArg Fin.val E)
          exact ⟨y,Nat.mod_eq_of_lt r.isLt,by simp [single,ne]⟩
      · change AllLongCosetsHaveHole g (pre (machine P m) true (machine P m).final)
        intro r
        exact ⟨⟨r.val,r.isLt.trans gn⟩,Nat.mod_eq_of_lt r.isLt,rfl⟩
    let Y := play (machine P m) (machine P m).final w
    have YC : CoreOnly Y := nonempty_reverse_core P w E
    have A : AllLongCosetsHaveHole g Y := ih E
    cases b
    · exact gate_coset_holes P g gp perm Y YC A
    · change AllLongCosetsHaveHole g (pre (machine P m) true Y)
      rw [pre_spin_is_rotated P Y YC]
      exact spin_coset_holes g gL Y 1 A

theorem hit_core_coset_holes (P : Spec l d) (g : Nat) (gL : g∣l+1) (gp : g∣P.pivot.val)
    (perm : PermutesLongCosets P g) (T : Mask (Pos l d m)) (C : CoreOnly T) (H : Hit P m T) :
    AllLongCosetsHaveHole g T := by
  obtain ⟨w,E⟩ := H
  have nw : w≠[] := by
    rintro rfl
    have F := congrFun E (Pos.finish : Pos l d m)
    change true=T .finish at F
    rw [C.1] at F
    contradiction
  exact E ▸ reached_has_every_coset_hole P g gL gp perm w nw

/-- Occupy precisely the residue-zero long coset. Otherwise put the
short and chain rows at zero. This defeats the simple local criterion
as soon as the pivot generates a proper congruence subgroup. -/
def fullOneCoset (g l d m : Nat) : Mask (Pos l d m)
  | .long x => decide (x.val%g=0)
  | _ => false

theorem fullOneCoset_locally_good_but_unreachable (P : Spec l d) (g : Nat)
    (g2 : 2≤g) (gL : g∣l+1) (gp : g∣P.pivot.val) (perm : PermutesLongCosets P g) :
    CoreOnly (fullOneCoset g l d m) ∧ HasLocalPhase (fullOneCoset g l d m) ∧
      ¬Hit P m (fullOneCoset g l d m) := by
  have L : 1<l+1 := Nat.lt_of_lt_of_le (by omega : 1<g) (Nat.le_of_dvd (by omega) gL)
  refine ⟨⟨rfl,rfl⟩,⟨1,?_,rfl⟩,?_⟩
  · change decide (((0+1)%(l+1))%g=0)=false
    simp [Nat.mod_eq_of_lt L,Nat.mod_eq_of_lt (show 1<g by omega)]
  · intro H
    obtain ⟨x,X,F⟩ := hit_core_coset_holes P g gL gp perm _ ⟨rfl,rfl⟩ H ⟨0,by omega⟩
    change x.val%g=0 at X
    change decide (x.val%g=0)=false at F
    simp [X] at F


abbrev NonFullRow (a : Nat) := {B : Fin a→Bool // ∃ x, B x=false}

theorem nonFullRow_count (a : Nat) : Nat.card (NonFullRow a)=2^a-1 := by
  classical
  let B (f : Fin a→Bool) : Prop := ∃ x, f x=false
  have ONE : {f : Fin a→Bool // ¬B f} ≃ Unit := by
    refine ⟨fun _ => (),fun _ => ⟨fun _ => true,by simp [B]⟩,?_,by intro u; cases u; rfl⟩
    intro F
    apply Subtype.ext
    funext i
    have H := F.prop
    exact (Bool.eq_true_of_not_eq_false (fun E => H ⟨i,E⟩)).symm
  have E := Nat.card_congr (Equiv.sumCompl B)
  rw [Nat.card_sum,Nat.card_congr ONE,Nat.card_fun] at E
  change Nat.card (NonFullRow a)+Nat.card Unit=Nat.card Bool^Nat.card (Fin a) at E
  have O : Nat.card Unit=1 := by simp [Nat.card_eq_fintype_card]
  rw [O,Nat.card_fin] at E
  simp only [Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at E
  omega

def longGrid (l g a : Nat) (E : a*g=l+1) : Fin a × Fin g ≃ L l :=
  (finProdFinEquiv (m:=a) (n:=g)).trans (finCongr E)

theorem longGrid_residue (l g a : Nat) (E : a*g=l+1) (x : Fin a) (r : Fin g) :
    (longGrid l g a E (x,r)).val%g=r.val := by
  change (r.val+g*x.val)%g=r.val
  simp [Nat.mod_eq_of_lt r.isLt]

/-- Count a rectangular independent obstruction without relying on
enumeration. Every coset row must be different from the all-ones row. -/
theorem fixed_coset_reversal_upper (P : Spec l d) (g a : Nat) (E : a*g=l+1)
    (gp : g∣P.pivot.val) (perm : PermutesLongCosets P g) (hd : 3*q l d≤d+1) (m : Nat) :
    Nat.card (Residuals (reverseLang (accepts (machine P m))))≤
      1+(2^a-1)^g*2^((d+1)+m) := by
  classical
  have gL : g∣l+1 := ⟨a,by rw [←E,Nat.mul_comm]⟩
  let J := longGrid l g a E
  let Q := (Fin g→NonFullRow a) × ((S d→Bool) × (Fin m→Bool))
  let pack (T : Mask (Pos l d m)) (H : AllLongCosetsHaveHole g T) : Q :=
    (fun r => ⟨(fun x => T (.long (J (x,r)))),by
      obtain ⟨z,Z,Z0⟩ := H r
      obtain ⟨⟨x,q⟩,eq⟩ := J.surjective z
      have QR : q=r := Fin.ext (by
        have F := longGrid_residue l g a E x q
        change (J (x,q)).val%g=q.val at F
        rw [eq,Z] at F
        exact F.symm)
      subst q
      refine ⟨x,?_⟩
      change T (.long (J (x,r)))=false
      rwa [eq]⟩,(fun j => T (.short j)),(fun j => T (.chain j)))
  have nonseed (X : Reached (machine P m)) (E : X.val≠(machine P m).final) :
      CoreOnly X.val ∧ AllLongCosetsHaveHole g X.val := by
    obtain ⟨w,W⟩ := X.prop
    have H : w≠[] := by intro N; subst w; exact E W.symm
    exact ⟨W ▸ nonempty_reverse_core P w H,W ▸ reached_has_every_coset_hole P g gL gp perm w H⟩
  let f (X : Reached (machine P m)) : Unit ⊕ Q :=
    if H : X.val=(machine P m).final then .inl () else .inr (pack X.val (nonseed X H).2)
  have I : Function.Injective f := by
    intro X Y E'
    apply Subtype.ext
    by_cases x : X.val=(machine P m).final <;> by_cases y : Y.val=(machine P m).final
    · exact x.trans y.symm
    · simp [f,x,y] at E'
    · simp [f,x,y] at E'
    · have F : pack X.val (nonseed X x).2=pack Y.val (nonseed Y y).2 := by simpa [f,x,y] using E'
      funext p
      cases p with
      | long u =>
        obtain ⟨⟨c,r⟩,rfl⟩ := J.surjective u
        exact congrArg (fun (D : Q) => (D.1 r).val c) F
      | short u => exact congrArg (fun (D : Q) => D.2.1 u) F
      | chain u => exact congrArg (fun (D : Q) => D.2.2 u) F
      | finish => exact (nonseed X x).1.1.trans (nonseed Y y).1.1.symm
      | dead => exact (nonseed X x).1.2.trans (nonseed Y y).1.2.symm
  have B := Nat.card_le_card_of_injective f I
  let e := reverseResiduals P m hd
  have C : Nat.card (Reached (machine P m))=Nat.card (Residuals (reverseLang (accepts (machine P m)))) :=
    Nat.card_congr ⟨e.toFun,e.invFun,e.left_inv,e.right_inv⟩
  rw [C,Nat.card_sum] at B
  have Qc : Nat.card Q=(2^a-1)^g*2^((d+1)+m) := by
    dsimp [Q]
    rw [Nat.card_prod,Nat.card_prod]
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fun,nonFullRow_count,Nat.card_fin,Nat.card_fin,Nat.card_fin,Nat.pow_add]
    have BC : Nat.card Bool=2 := by simp
    rw [BC,←Nat.pow_add,←Nat.pow_add]
  rw [Qc,show Nat.card Unit=1 by simp [Nat.card_eq_fintype_card]] at B
  exact B


/-- Concrete non-generating example: pivot 3 in the length-six long cycle.
Even though its image is odd, the generating-pivot conclusion fails. -/
def threeNonGen : Spec 5 7 :=
  ⟨3,by decide,⟨id,id,by simp,by simp⟩,rfl⟩

theorem threeNonGen_odd_obstruction :
    OddPivotImage threeNonGen ∧ HasLocalPhase (fullOneCoset 3 5 7 1) ∧
      ¬Hit threeNonGen 1 (fullOneCoset 3 5 7 1) := by
  have odd : OddPivotImage threeNonGen := by unfold OddPivotImage; decide
  have p : FixesLongCosets threeNonGen 3 := by intro x; rfl
  obtain ⟨_,A,B⟩ := fullOneCoset_locally_good_but_unreachable (m:=1)
    threeNonGen 3 (by decide) (by decide) (by decide) p.permutes
  exact ⟨odd,A,B⟩

theorem threeNonGen_upper :
    Nat.card (Residuals (reverseLang (accepts (machine threeNonGen 1))))≤13825 := by
  have p : FixesLongCosets threeNonGen 3 := by intro x; rfl
  have E := fixed_coset_reversal_upper threeNonGen 3 2 (by decide) (by decide) p.permutes (by decide) 1
  exact E.trans (by decide)

end ReversalFormal.GeneralGates
