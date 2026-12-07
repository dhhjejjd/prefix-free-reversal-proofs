import ReversalFormal.FocusedGateLift
import ReversalFormal.ProjectedDescent

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn turn_add turn_inj turn_zero pp)
open ReversalFormal.TopBand (bitCount)

theorem rotate_unrotate_exact (T : Mask (Pos l d m)) (k : Nat) :
    rotated (rotated T k) (Nat.lcm (l+1) (d+1)-k%Nat.lcm (l+1) (d+1))=T := by
  rw [rotated_mod T k,rotated_comp]
  let N := Nat.lcm (l+1) (d+1)
  have np : 0<N := Nat.lcm_pos (by omega) (by omega)
  have E : N-k%N+k%N=N := Nat.sub_add_cancel (Nat.le_of_lt (Nat.mod_lt _ np))
  change rotated T (N-k%N+k%N)=T
  rw [E]
  exact funext (fun x => congrArg T (coreTurn_period x))

theorem capped_back_trans (P : Spec l d) (T X Y : Mask (Pos l d m))
    (H : CappedBackStep P T X) (J : CappedBackStep P X Y)
    (K : canonicalPotential X≤canonicalPotential T) : CappedBackStep P T Y :=
  ⟨BackStep.trans P H.1 J.1,fun cap h R => H.2 cap h (J.2 cap (K.trans h) R)⟩

theorem canonical_back_gate (P : Spec l d) (Y : Mask (Pos l d m)) :
    CappedBackStep P (back P Y) Y := by
  refine ⟨⟨[false],rfl⟩,fun cap h R => .merge R h⟩

theorem focus_turn_step (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1))
    (t : Nat) (tl : turn (0:L l) t=P.pivot) (ts : turn (0:S d) t=turn 0 1)
    (x : Pos c d m) :
    let J := zeroCoord P g s c E F gp cp
    coreTurn t (embedZeroBlock J x) = embedZeroBlock J (coreTurn 1 x) := by
  let J := zeroCoord P g s c E F gp cp
  change coreTurn t (embedZeroBlock J x) = embedZeroBlock J (coreTurn 1 x)
  have comm {n : Nat} (i : Fin (n+1)) (u v : Nat)
      (H : turn (0:Fin (n+1)) u=turn 0 v) : turn i u=turn i v := by
    calc
      turn i u = turn (turn 0 u) i.val :=
        (congrArg (fun z => turn z u) (CoprimeThree.turn_start i).symm).trans
          (turn_plus_comm 0 i.val u)
      _ = turn (turn 0 v) i.val := by rw [H]
      _ = turn i v := by rw [turn_plus_comm,CoprimeThree.turn_start]
  cases x with
  | long i =>
    change Pos.long (turn (J i).val t) = Pos.long (J (turn i 1)).val
    congr 1
    have eq := pivotCosetCoordinates_step P.pivot.val g s (c+1) (0:L l) E F gp (by omega) cp i rfl
    change (J (turn i 1)).val=turn (J i).val P.pivot.val at eq
    exact (comm (J i).val t P.pivot.val (tl.trans (CoprimeThree.turn_start P.pivot).symm)).trans eq.symm
  | short i => exact congrArg Pos.short (comm i t 1 ts)
  | chain | finish | dead => rfl

theorem focus_turn_iter (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1))
    (t : Nat) (tl : turn (0:L l) t=P.pivot) (ts : turn (0:S d) t=turn 0 1)
    (k : Nat) (x : Pos c d m) :
    let J := zeroCoord P g s c E F gp cp
    coreTurn (t*k) (embedZeroBlock J x) = embedZeroBlock J (coreTurn k x) := by
  let J := zeroCoord P g s c E F gp cp
  change coreTurn (t*k) (embedZeroBlock J x) = embedZeroBlock J (coreTurn k x)
  induction k with
  | zero =>
    cases x <;> simp [coreTurn,embedZeroBlock,turn_zero]
  | succ k ih =>
    rw [Nat.mul_succ,←coreTurn_add,ih,focus_turn_step P g s c E F gp cp t tl ts,coreTurn_add]

/-- The whole-state potential is conserved by both actual conjugating
spins. Only the reduced gate is responsible for the signed change. -/
theorem focus_gate_flux (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) (hc : 0<c)
    (C : PermutesLongCosets P g) (Q : q l d=q c d) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (X : Mask (Pos c d m)) (XC : CoreOnly X)
    (compat : ∀ x, back (reducedPivotSpec P g s c E F gp cp hc C) X x =
      T (embedZeroBlock (zeroCoord P g s c E F gp cp) x)) :
    ∃ Y : Mask (Pos l d m), CoreOnly Y ∧ back P Y=T ∧
      (∀ x, Y (embedZeroBlock (zeroCoord P g s c E F gp cp) x)=X x) ∧
      (∀ x : OutsideEmbedding (blockEmbedding (zeroCoord P g s c E F gp cp) d m),
        Y (outsideGatePerm P g C (zeroCoord P g s c E F gp cp) m x).val=T x.val) ∧
      canonicalPotential T+canonicalPotential X =
        canonicalPotential Y+canonicalPotential (back (reducedPivotSpec P g s c E F gp cp hc C) X) := by
  obtain ⟨Y,YC,A,B,O⟩ := focused_raw_gate_lift P g s c E F gp cp hc C Q T X XC compat
  refine ⟨Y,YC,A,B,O,?_⟩
  have H := ordinary_potential_flux P hd Y YC
  rw [A] at H
  have K := ordinary_potential_flux (reducedPivotSpec P g s c E F gp cp hc C) (Q ▸ hd) X XC
  have Z : Y (.long 0)=X (.long 0) := by
    have D := B (Pos.long (0:L c))
    simpa [embedZeroBlock,zeroCoord,pivotCosetCoordinates_apply,turn_zero] using D
  have S : Y (freeShort l d m)=X (freeShort c d m) := by
    have FS : freeShort l d m = .short (turn (dup c d) (tau d)) := by simp [freeShort,dup,Q]
    rw [FS]
    exact B (freeShort c d m)
  have R : Y (tiedShort l d m)=X (tiedShort c d m) := by
    simpa [embedZeroBlock,tiedShort] using B (tiedShort c d m)
  rw [Z,S,R] at H
  omega

noncomputable def focusProject (J : Fin (c+1) ≃ PivotCoset l g 0) (k : Nat)
    (T : Mask (Pos l d m)) : Mask (Pos c d m) :=
  fun x => T (coreTurn k (embedZeroBlock J x))

theorem focus_project_spin (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1))
    (t : Nat) (tl : turn (0:L l) t=P.pivot) (ts : turn (0:S d) t=turn 0 1)
    (k b : Nat) (T : Mask (Pos l d m)) :
    let J := zeroCoord P g s c E F gp cp
    focusProject J k (rotated T (t*b))=rotated (focusProject J k T) b := by
  funext x
  unfold focusProject rotated
  rw [coreTurn_add,Nat.add_comm k,←coreTurn_add,focus_turn_iter P g s c E F gp cp t tl ts]

theorem focus_project_local (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) (Q : q l d=q c d)
    (t : Nat) (tl : turn (0:L l) t=P.pivot) (ts : turn (0:S d) t=turn 0 1)
    (k : Nat) (T : Mask (Pos l d m))
    (H : HasLocalPhase (focusProject (zeroCoord P g s c E F gp cp) k T)) :
    HasLocalPhase T := by
  obtain ⟨b,A,B⟩ := H
  let J := zeroCoord P g s c E F gp cp
  have rule (z : Pos c d m) :
      focusProject J k T (coreTurn b z) = T (coreTurn (t*b+k) (embedZeroBlock J z)) := by
    unfold focusProject
    rw [←focus_turn_iter P g s c E F gp cp t tl ts,coreTurn_add]
  have Z : (J 0).val=0 := by simp [J,zeroCoord,pivotCosetCoordinates_apply,turn_zero]
  have dupEq : dup c d = dup l d := by unfold dup; rw [Q]
  change focusProject J k T (coreTurn b (.long 0))=false at A
  change focusProject J k T (coreTurn b (.short 0)) =
    focusProject J k T (coreTurn b (.short (dup c d))) at B
  rw [rule,embedZeroBlock,Z] at A
  rw [rule,rule,embedZeroBlock,embedZeroBlock,dupEq] at B
  exact ⟨t*b+k,A,B⟩

theorem focused_totalWeight_le (J : Fin (c+1) ≃ PivotCoset l g 0) (k : Nat)
    (T : Mask (Pos l d m)) :
    totalWeight (focusProject J k T)≤totalWeight T := by
  classical
  unfold totalWeight
  refine Finset.card_le_card_of_injOn
    (fun x => coreTurn k (blockEmbedding J d m x)) ?_ ?_
  · intro x hx
    have H : focusProject J k T x=true := ExitObstructions.mem_occupied.mp hx
    exact ExitObstructions.mem_occupied.mpr (show T (coreTurn k (blockEmbedding J d m x))=true from H)
  · exact ((coreTurn_inj k).comp (blockEmbedding J d m).injective).injOn

theorem longMass_card (T : Mask (Pos l d m)) :
    longMass T=(Finset.univ.filter (fun x : L l => T (.long x)=true)).card := by
  classical
  unfold longMass
  rw [Finset.card_eq_sum_ones,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  cases h : T (.long x) <;> simp [h,bitCount]

theorem focused_longMass_le (J : Fin (c+1) ≃ PivotCoset l g 0) (k : Nat)
    (T : Mask (Pos l d m)) :
    longMass (focusProject J k T)≤longMass T := by
  classical
  rw [longMass_card,longMass_card]
  refine Finset.card_le_card_of_injOn (fun i => turn (J i).val k) ?_ ?_
  · intro i I
    change i ∈ Finset.univ.filter (fun x : L c => focusProject J k T (.long x)=true) at I
    change turn (J i).val k ∈ Finset.univ.filter (fun x : L l => T (.long x)=true)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp I).2⟩
  · intro i _ j _ A
    exact J.injective (Subtype.ext (turn_inj k A))

theorem focused_potential_le (J : Fin (c+1) ≃ PivotCoset l g 0) (k : Nat)
    (T : Mask (Pos l d m)) :
    canonicalPotential (focusProject J k T)≤canonicalPotential T :=
  Nat.add_le_add (focused_totalWeight_le J k T) (focused_longMass_le J k T)

/-- This subtraction is an exact decomposition, not truncated: the
projection is an embedding separately on all states and on long states. -/
noncomputable def focusedOutside (J : Fin (c+1) ≃ PivotCoset l g 0) (k : Nat)
    (T : Mask (Pos l d m)) : Nat :=
  canonicalPotential T-canonicalPotential (focusProject J k T)

theorem focused_potential_split (J : Fin (c+1) ≃ PivotCoset l g 0) (k : Nat)
    (T : Mask (Pos l d m)) :
    canonicalPotential T=canonicalPotential (focusProject J k T)+focusedOutside J k T := by
  unfold focusedOutside
  have H := focused_potential_le J k T
  omega


theorem exact_reverse_spin (T : Mask (Pos l d m)) (k : Nat) :
    rotated (rotated T (Nat.lcm (l+1) (d+1)-k%Nat.lcm (l+1) (d+1))) k=T := by
  have H := rotate_unrotate_exact T k
  rw [rotated_comp] at H ⊢
  rwa [Nat.add_comm]

theorem actual_spin_capped (P : Spec l d) (T : Mask (Pos l d m)) (TC : CoreOnly T)
    (k : Nat) : CappedBackStep P (rotated T k) T :=
  ⟨⟨pp k,spin_play_eq P T TC k⟩,fun _ _ R => .spin R k⟩

def FocusGood (g : Nat) (T : Mask (Pos l d m)) : Prop :=
  CoreOnly T ∧ AllLongCosetsHaveHole g T ∧ HasLocalPhase T

theorem focused_gate_outside_holes (P : Spec l d) (g : Nat) (gp : 0<g)
    (G : g∣P.pivot.val) (C : PermutesLongCosets P g) (J : Fin (c+1) ≃ PivotCoset l g 0)
    (T Y : Mask (Pos l d m)) (TH : AllLongCosetsHaveHole g T)
    (O : ∀ x : OutsideEmbedding (blockEmbedding J d m),
        Y (outsideGatePerm P g C J m x).val=T x.val)
    (Z : ∃ z : L l, z.val%g=0 ∧ Y (.long z)=false) :
    AllLongCosetsHaveHole g Y := by
  intro r
  by_cases R : r.val=0
  · simpa [R] using Z
  · obtain ⟨z,Zr,_⟩ := TH r
    let b := P.perm.invFun z
    have B : P.perm.toFun b=z := P.perm.right_inv z
    let r' : Fin g := ⟨b.val%g,Nat.mod_lt _ gp⟩
    obtain ⟨x,X,H⟩ := TH r'
    change x.val%g=b.val%g at X
    have W := (C x b).2 X
    rw [B,Zr] at W
    have NX : x.val%g≠0 := by
      intro J
      have h := (C x 0).2 (by simpa using J)
      rw [P.fixes_zero,W] at h
      exact R (by simpa using h)
    let out : OutsideEmbedding (blockEmbedding J d m) :=
      ⟨.long x,(outside_long_iff J x).2 NX⟩
    have L := O out
    rw [←outsideGatePerm_actual P g C G J out] at L
    change Y (gate P (.long x))=T (.long x) at L
    have X0 : x≠0 := fun e => NX (by simp [e])
    have XP : x≠P.pivot := fun e => NX (e.symm ▸ Nat.mod_eq_zero_of_dvd G)
    rw [gate,if_neg X0,if_neg XP,H] at L
    exact ⟨P.perm.toFun x,W,L⟩

/-- Concrete FocusedLift at any phase-calibrated translate of the zero
coset. Both directions use actual binary words. -/
noncomputable def concreteFocusedLift (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) (hc : 0<c)
    (C : PermutesLongCosets P g) (Q : q l d=q c d) (hd : 3*q l d≤d+1)
    (t : Nat) (tl : turn (0:L l) t=P.pivot) (ts : turn (0:S d) t=turn 0 1)
    (k : Nat) :
    FocusedLift P (reducedPivotSpec P g s c E F gp cp hc C) m (FocusGood g) := by
  classical
  let J := zeroCoord P g s c E F gp cp
  let U := reducedPivotSpec P g s c E F gp cp hc C
  let N := Nat.lcm (l+1) (d+1)
  have G : g∣P.pivot.val := ⟨s,F⟩
  have gL : g∣l+1 := ⟨c+1,by rw [←E,Nat.mul_comm]⟩
  refine ⟨focusProject J k,focusedOutside J k,focused_potential_split J k,?_,?_⟩
  · intro T b X TG eq XC XL
    let Y := rotated T (N-(t*b)%N)
    have EY : rotated Y (t*b)=T := exact_reverse_spin T (t*b)
    have R := focus_project_spin P g s c E F gp cp t tl ts k b Y
    change focusProject J k (rotated Y (t*b))=rotated (focusProject J k Y) b at R
    rw [EY,eq] at R
    have proj : focusProject J k Y=X := by
      have rr := congrArg (fun Z => rotated Z (Nat.lcm (c+1) (d+1)-b%Nat.lcm (c+1) (d+1))) R
      simpa only [rotate_unrotate_exact] using rr.symm
    refine ⟨Y,⟨TG.1,spin_coset_holes g gL T _ TG.2.1,?_⟩,proj,?_,?_⟩
    · exact focus_project_local P g s c E F gp cp Q t tl ts k Y (proj.symm ▸ XL)
    · unfold focusedOutside
      rw [proj,eq,canonical_rotation_conserves,canonical_rotation_conserves]
    · exact EY ▸ actual_spin_capped P Y TG.1 (t*b)
  · intro T X TG eq XC XL
    let T0 := rotated T k
    have compat (x : Pos c d m) : back U X x=T0 (embedZeroBlock J x) :=
      (congrFun eq x).symm
    obtain ⟨Y0,CY,BY,proj0,O,flux⟩ :=
      focus_gate_flux P g s c E F gp cp hc C Q hd T0 X XC compat
    let Y := rotated Y0 (N-k%N)
    have RY : rotated Y k=Y0 := exact_reverse_spin Y0 k
    have proj : focusProject J k Y=X := funext (fun x =>
      (congrFun RY (embedZeroBlock J x)).trans (proj0 x))
    have zeroHole : ∃ z : L l, z.val%g=0 ∧ Y0 (.long z)=false := by
      obtain ⟨b,H,_⟩ := XL
      let z := J (turn 0 b)
      exact ⟨z.val,by simpa using z.prop,(proj0 (.long (turn 0 b))).trans H⟩
    have H0 : AllLongCosetsHaveHole g Y0 :=
      focused_gate_outside_holes P g gp G C J T0 Y0 (spin_coset_holes g gL T k TG.2.1) O zeroHole
    have WB : CappedBackStep P T T0 := CappedBackStep.unrotate P T TG.1 k
    have WG : CappedBackStep P T0 Y0 := BY ▸ canonical_back_gate P Y0
    have WS : CappedBackStep P Y0 Y := RY ▸ actual_spin_capped P Y CY k
    have V : canonicalPotential T0=canonicalPotential T := canonical_rotation_conserves T k
    have W : canonicalPotential Y=canonicalPotential Y0 := canonical_rotation_conserves Y0 _
    refine ⟨Y,⟨CY,spin_coset_holes g gL Y0 _ H0,?_⟩,proj,?_,?_⟩
    · exact focus_project_local P g s c E F gp cp Q t tl ts k Y (proj.symm ▸ XL)
    · unfold focusedOutside
      rw [proj,eq,W]
      change canonicalPotential T0+canonicalPotential X =
        canonicalPotential Y0+canonicalPotential (back U X) at flux
      change canonicalPotential Y0-canonicalPotential X =
        canonicalPotential T-canonicalPotential (back U X)
      omega
    · exact ⟨BackStep.trans P WB.1 (BackStep.trans P WG.1 WS.1),
        fun cap capT R => WB.2 cap capT (WG.2 cap (V ▸ capT)
          (WS.2 cap (W ▸ R.inv.2) R))⟩


end ReversalFormal.GeneralGates
