import ReversalFormal.GeneralPivotGate

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_zero)

private noncomputable def quotientScale (s a : Nat) (A : 0<a) (cp : Nat.Coprime s a) : Equiv.Perm (Fin a) :=
  -- A separate explicit finite equivalence will be supplied classically.
  (Equiv.ofBijective (fun x => ⟨(s*x.val)%a,Nat.mod_lt _ A⟩)
    ⟨fun x y H => by
      have E : s*x.val≡s*y.val [MOD a] := congrArg Fin.val H
      have Z := Nat.ModEq.cancel_left_of_coprime cp.symm E
      exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using Z),
      Finite.surjective_of_injective (fun x y H => by
        have E : s*x.val≡s*y.val [MOD a] := congrArg Fin.val H
        have Z := Nat.ModEq.cancel_left_of_coprime cp.symm E
        exact Fin.ext (by simpa [Nat.ModEq,Nat.mod_eq_of_lt x.isLt,Nat.mod_eq_of_lt y.isLt] using Z))⟩)

abbrev PivotCoset (l g : Nat) (h : L l) := {x : L l // x.val%g=h.val%g}

private theorem residue_turn (g : Nat) (D : g∣l+1) (x : L l) (k : Nat) :
    (turn x k).val%g=(x.val+k)%g := Nat.mod_mod_of_dvd _ D

private theorem shift_on_cosets (g : Nat) (D : g∣l+1) (x y : L l) (k : Nat) :
    (turn x k).val%g=(turn y k).val%g ↔ x.val%g=y.val%g := by
  rw [residue_turn g D x,residue_turn g D y]
  exact ⟨fun E => Nat.ModEq.add_right_cancel' k E,fun E => Nat.ModEq.add_right k E⟩

/-- Coordinates in a pivot orbit, with exact arithmetic and no enumeration.
a is L/g and s is p/g, up to the two provided factorization equalities. -/
noncomputable def pivotCosetCoordinates (p g s a : Nat) (h : L l)
    (E : a*g=l+1) (P : p=g*s) (gp : 0<g) (ap : 0<a) (cp : Nat.Coprime s a) :
    Fin a ≃ PivotCoset l g h := by
  let J := longGrid l g a E
  let M := quotientScale s a ap cp
  let z : Fin g := ⟨0,gp⟩
  have gL : g∣l+1 := ⟨a,by rw [←E,Nat.mul_comm]⟩
  let f (i : Fin a) : PivotCoset l g h := ⟨turn h (p*i.val),by
    rw [residue_turn g gL,←Nat.add_mod_mod h.val (p*i.val) g]
    have H : (p*i.val)%g=0 := Nat.mod_eq_zero_of_dvd (by rw [P,Nat.mul_assoc]; exact dvd_mul_right _ _)
    rw [H,Nat.add_zero]⟩
  have rule (i : Fin a) : J (M i,z)=turn (0:L l) (p*i.val) := by
    apply Fin.ext
    change 0+g*((s*i.val)%a)=(0+p*i.val)%(l+1)
    rw [Nat.zero_add,Nat.zero_add,P,Nat.mul_assoc,←E,Nat.mul_comm a g,Nat.mul_mod_mul_left]
  have run (i : Fin a) : (f i).val=turn (J (M i,z)) h.val := by
    rw [rule,turn_plus_comm,CoprimeThree.turn_start]
  have FI : Function.Injective f := by
    intro i j H
    have H' := congrArg Subtype.val H
    rw [run,run] at H'
    have E := congrArg Prod.fst (J.injective (turn_inj h.val H'))
    exact M.injective E
  refine Equiv.ofBijective f ⟨FI,?_⟩
  intro ⟨y,Y⟩
  obtain ⟨w,W⟩ := (Finite.surjective_of_injective
    (fun x y J => turn_inj h.val J) : Function.Surjective (fun x : L l => turn x h.val)) y
  change turn w h.val=y at W
  obtain ⟨⟨j,r⟩,K⟩ := J.surjective w
  have R : r=z := by
    have V : w.val%g=0 := by
      have H := shift_on_cosets g gL w 0 h.val
      rw [W,CoprimeThree.turn_start] at H
      simpa using H.1 Y
    apply Fin.ext
    have Z := longGrid_residue l g a E j r
    change (J (j,r)).val%g=r.val at Z
    rwa [K,V,eq_comm] at Z
  subst r
  refine ⟨M.symm j,Subtype.ext ?_⟩
  rw [run,M.apply_symm_apply,K,W]

theorem pivotCosetCoordinates_apply (p g s a : Nat) (h : L l)
    (E : a*g=l+1) (P : p=g*s) (gp : 0<g) (ap : 0<a) (cp : Nat.Coprime s a) (i : Fin a) :
    (pivotCosetCoordinates p g s a h E P gp ap cp i).val=turn h (p*i.val) := rfl

/-- Following the physical pivot once is exactly one step in its
coset coordinate, including the wraparound case. -/
theorem pivotCosetCoordinates_step (p g s a : Nat) (h : L l)
    (E : a*g=l+1) (P : p=g*s) (gp : 0<g) (ap : 0<a) (cp : Nat.Coprime s a)
    (i : Fin (b+1)) (A : a=b+1) :
    (pivotCosetCoordinates p g s a h E P gp ap cp (Fin.cast A.symm (turn i 1))).val=
      turn (pivotCosetCoordinates p g s a h E P gp ap cp (Fin.cast A.symm i)).val p := by
  rw [pivotCosetCoordinates_apply,pivotCosetCoordinates_apply,turn_add]
  have H : p*((i.val+1)%(b+1))≡p*(i.val+1) [MOD p*(b+1)] :=
    (Nat.mod_modEq (i.val+1) (b+1)).mul_left' p
  have D : l+1∣p*(b+1) := by
    rw [←E,P,←A]
    refine ⟨s,?_⟩
    ac_rfl
  have K := (Nat.ModEq.refl h.val).add (H.of_dvd D)
  apply Fin.ext
  change (h.val+p*((i.val+1)%(b+1)))%(l+1)=(h.val+(p*i.val+p))%(l+1)
  simpa [Nat.ModEq,Nat.mul_add] using K

theorem pivotCosetCoordinates_parity (p g s a : Nat) (h : L l)
    (E : a*g=l+1) (P : p=g*s) (gp : 0<g) (ap : 0<a) (cp : Nat.Coprime s a)
    (evenL : 2∣l+1) (odd : p%2=1) (h0 : h.val%2=0) (i : Fin a) :
    (pivotCosetCoordinates p g s a h E P gp ap cp i).val.val%2=i.val%2 := by
  rw [pivotCosetCoordinates_apply,residue_turn _ evenL,←Nat.mod_add_mod,h0,Nat.zero_add,
    Nat.mul_mod,odd,Nat.one_mul,Nat.mod_mod]


private noncomputable def restrictZeroBlock (P : Spec l d) (g : Nat) (C : PermutesLongCosets P g) :
    Equiv.Perm (PivotCoset l g 0) := by
  let e : Equiv.Perm (L l) := ⟨P.perm.toFun,P.perm.invFun,P.perm.left_inv,P.perm.right_inv⟩
  apply Equiv.subtypeEquiv e
  intro x
  have E := C x 0
  rw [P.fixes_zero] at E
  exact E.symm

noncomputable abbrev zeroCoord (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) :
    Fin (c+1) ≃ PivotCoset l g 0 :=
  pivotCosetCoordinates P.pivot.val g s (c+1) 0 E F gp (by omega) cp

private theorem zeroCoord_zero (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) :
    (zeroCoord P g s c E F gp cp 0).val=0 := by
  simp [zeroCoord,pivotCosetCoordinates_apply]

private theorem zeroCoord_unit (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) (hc : 0<c) :
    (zeroCoord P g s c E F gp cp (turn 0 1)).val=P.pivot := by
  rw [zeroCoord,pivotCosetCoordinates_apply]
  have H : (turn (0:L c) 1).val=1 := by
    change (0+1)%(c+1)=1
    simp [Nat.mod_eq_of_lt (show 1<c+1 by omega)]
  rw [H,Nat.mul_one,CoprimeThree.turn_start]

noncomputable def reducedPivotSpec (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) (hc : 0<c)
    (C : PermutesLongCosets P g) : Spec c d := by
  let J := zeroCoord P g s c E F gp cp
  let R := restrictZeroBlock P g C
  let pi := J.trans (R.trans J.symm)
  refine ⟨turn 0 1,?_,⟨pi,pi.symm,pi.left_inv,pi.right_inv⟩,?_⟩
  · intro H
    have L := congrArg Fin.val H
    change (0+1)%(c+1)=0 at L
    simp [Nat.mod_eq_of_lt (show 1<c+1 by omega)] at L
  · change J.symm (R (J 0))=0
    have Z : R (J 0)=J 0 := by
      apply Subtype.ext
      change P.perm.toFun (J 0).val=(J 0).val
      rw [zeroCoord_zero,P.fixes_zero]
    rw [Z,J.symm_apply_apply]

def embedZeroBlock (J : Fin (c+1) ≃ PivotCoset l g 0) : Pos c d m → Pos l d m
  | .long i => .long (J i).val
  | .short i => .short i
  | .chain i => .chain i
  | .finish => .finish
  | .dead => .dead

/-- Gate intertwining at the zero block. Outside the zero block the large
gate is just a bijection on the other long blocks. -/
theorem embedZeroBlock_gate (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) (hc : 0<c)
    (C : PermutesLongCosets P g) (Q : q l d=q c d) (x : Pos c d m) :
    let J := zeroCoord P g s c E F gp cp
    let U := reducedPivotSpec P g s c E F gp cp hc C
    embedZeroBlock J (gate U x) = gate P (embedZeroBlock J x) := by
  let J := zeroCoord P g s c E F gp cp
  let U := reducedPivotSpec P g s c E F gp cp hc C
  change embedZeroBlock J (gate U x) = gate P (embedZeroBlock J x)
  have K (x : L c) : (J (U.perm.toFun x)).val=P.perm.toFun (J x).val := by
    let R := restrictZeroBlock P g C
    change (J (J.symm (R (J x)))).val=_
    rw [J.apply_symm_apply]
    rfl
  have zero : (J 0).val=0 := zeroCoord_zero P g s c E F gp cp
  have unit : (J U.pivot).val=P.pivot := zeroCoord_unit P g s c E F gp cp hc
  have JI : Function.Injective (fun x => (J x).val) := fun _ _ E => J.injective (Subtype.ext E)
  have J0 (x : L c) : (J x).val=0 ↔ x=0 :=
    ⟨fun H => JI (H.trans zero.symm),fun H => by simpa only [H] using zero⟩
  have J1 (x : L c) : (J x).val=P.pivot ↔ x=U.pivot := by rw [←unit]; exact JI.eq_iff
  have off : offset l d=offset c d := by simp [offset,Q]
  cases x with
  | long x =>
    change embedZeroBlock J (gate U (.long x))=gate P (.long (J x).val)
    simp only [gate,J0,J1]
    split
    · rfl
    · split
      · rfl
      · exact congrArg Pos.long (K x)
  | short x =>
    change embedZeroBlock J (gate U (.short x))=gate P (.short x)
    simp only [gate,Q,off]
    by_cases E : x=0 ∨ x=turn 0 (q c d)
    · simp only [if_pos E]
      exact congrArg Pos.long ((K U.pivot).trans (congrArg P.perm.toFun unit))
    · simp only [if_neg E]
      by_cases S : x=turn 0 (offset c d)
      · simp only [if_pos S,chainHead,off]
        split <;> rfl
      · simp only [if_neg S]
        rfl
  | chain x =>
    change embedZeroBlock J (nextChain c d x)=nextChain l d x
    simp only [nextChain,off]
    split <;> rfl
  | finish | dead => rfl


/-- Any pivot coset has an even representative when p is odd, irrespective
of how π acts outside it. -/
theorem even_representative_of_pivot_coset (P : Spec l d) (g : Nat) (gL : g∣l+1)
    (gp : g∣P.pivot.val) (evenL : 2∣l+1) (odd : P.pivot.val%2=1) (x : L l) :
    ∃ y : L l, y.val%g=x.val%g ∧ y.val%2=0 := by
  by_cases xp : x.val%2=0
  · exact ⟨x,rfl,xp⟩
  · refine ⟨turn x P.pivot.val,?_,?_⟩
    · rw [residue_turn g gL,←Nat.add_mod_mod x.val P.pivot.val g,Nat.mod_eq_zero_of_dvd gp]
      simp
    · rw [residue_turn 2 evenL]
      omega

theorem reducedPivot_odd_image (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) (hc : 0<c)
    (C : PermutesLongCosets P g) (evenL : 2∣l+1) (odd : P.pivot.val%2=1)
    (OP : OddPivotImage P) : OddPivotImage (reducedPivotSpec P g s c E F gp cp hc C) := by
  let U := reducedPivotSpec P g s c E F gp cp hc C
  let J := zeroCoord P g s c E F gp cp
  let R := restrictZeroBlock P g C
  have H : (J (U.perm.toFun U.pivot)).val=P.perm.toFun P.pivot := by
    change (J (J.symm (R (J (turn 0 1))))).val=_
    rw [J.apply_symm_apply]
    change P.perm.toFun (J (turn 0 1)).val=_
    rw [zeroCoord_unit P g s c E F gp cp hc]
  have A := pivotCosetCoordinates_parity P.pivot.val g s (c+1) (0:L l)
    E F gp (by omega) cp evenL odd rfl (U.perm.toFun U.pivot)
  change (J (U.perm.toFun U.pivot)).val.val%2=(U.perm.toFun U.pivot).val%2 at A
  change (U.perm.toFun U.pivot).val%2=1
  rw [←A,H]
  exact OP

/-- All needed size and coprimality hypotheses for the focused reduced
automaton follow from the physical ones and the gcd block size. -/
theorem pivot_gcd_reduction_parameters (P : Spec l d) (q2 : q l d=2) (odd : P.pivot.val%2=1) :
    ∃ g s c : Nat, g=(l+1).gcd P.pivot.val ∧ (c+1)*g=l+1 ∧ P.pivot.val=g*s ∧
      0<g ∧ g%2=1 ∧ 0<c ∧ Nat.Coprime s (c+1) ∧ q c d=2 := by
  let g := (l+1).gcd P.pivot.val
  let a := (l+1)/g
  let s := P.pivot.val/g
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ (by omega)
  have gL : g∣l+1 := Nat.gcd_dvd_left _ _
  have gP : g∣P.pivot.val := Nat.gcd_dvd_right _ _
  have E : a*g=l+1 := Nat.div_mul_cancel gL
  have F : P.pivot.val=g*s := (Nat.mul_div_cancel' gP).symm
  have gg : g%2=1 := by
    have H : (g*s)%2=1 := F ▸ odd
    by_contra! H'
    have Z : g%2=0 := by omega
    rw [Nat.mul_mod,Z,Nat.zero_mul] at H
    contradiction
  have aeven : a%2=0 := by
    have H : (a*g)%2=0 := E ▸ Nat.mod_eq_zero_of_dvd (show 2∣l+1 from q2 ▸ Nat.gcd_dvd_left _ _)
    rw [Nat.mul_mod,gg,Nat.mul_one,Nat.mod_mod] at H
    exact H
  have apos : 0<a := Nat.pos_of_ne_zero (fun Z => by rw [Z,Nat.zero_mul] at E; omega)
  let c := a-1
  have cc : c+1=a := by dsimp [c]; omega
  have cp : Nat.Coprime s a := (Nat.coprime_div_gcd_div_gcd gp).symm
  have L : a∣l+1 := ⟨g,E.symm⟩
  have K : a.gcd (d+1)∣2 := by
    rw [←q2]
    exact Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans L) (Nat.gcd_dvd_right _ _)
  have V : 2∣a.gcd (d+1) := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero aeven)
    (q2 ▸ Nat.gcd_dvd_right _ _)
  exact ⟨g,s,c,rfl,cc.symm ▸ E,F,gp,gg,by dsimp [c]; omega,cc.symm ▸ cp,
    by unfold q; rw [cc]; exact Nat.dvd_antisymm K V⟩

end ReversalFormal.GeneralGates
