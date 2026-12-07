import ReversalFormal.PivotCosetCoordinates
import ReversalFormal.PartitionedInverse

namespace ReversalFormal.GeneralGates
open ReversalFormal

def blockEmbedding (J : Fin (c+1) ≃ PivotCoset l g 0) (d m : Nat) :
    Pos c d m ↪ Pos l d m :=
  ⟨embedZeroBlock J,by
    intro x y E
    cases x <;> cases y <;> simp only [embedZeroBlock,Pos.long.injEq,Pos.short.injEq,Pos.chain.injEq, reduceCtorEq] at E
    all_goals try contradiction
    case long.long => exact congrArg Pos.long (J.injective (Subtype.ext E))
    all_goals first | rfl | congr
    ⟩

theorem outside_long_iff (J : Fin (c+1) ≃ PivotCoset l g 0) (u : L l) :
    (Pos.long u : Pos l d m)∉Set.range (blockEmbedding J d m) ↔ u.val%g≠0 := by
  constructor
  · intro A B
    obtain ⟨i,I⟩ := J.surjective ⟨u,by simpa using B⟩
    exact A ⟨.long i,congrArg (fun z : PivotCoset l g 0 => Pos.long z.val) I⟩
  · intro A H
    obtain ⟨z,E⟩ := H
    cases z with
    | long i =>
      change (Pos.long (J i).val : Pos l d m)=Pos.long u at E
      have H := Pos.long.inj E
      rw [←H] at A
      exact A (by simpa using (J i).prop)
    | short | chain | finish | dead => cases E

noncomputable def outsideCoord (J : Fin (c+1) ≃ PivotCoset l g 0) (d m : Nat) :
    {u : L l // u.val%g≠0} ≃ OutsideEmbedding (blockEmbedding J d m) := by
  let f (u : {u : L l // u.val%g≠0}) : OutsideEmbedding (blockEmbedding J d m) :=
    ⟨.long u.val,(outside_long_iff J u.val).2 u.prop⟩
  have I : Function.Injective f := by
    intro u v E
    have J := congrArg Subtype.val E
    exact Subtype.ext (Pos.long.inj J)
  have S : Function.Surjective f := by
    rintro ⟨z,Z⟩
    cases z with
    | long u => exact ⟨⟨u,(outside_long_iff _ _).1 Z⟩,rfl⟩
    | short u => exact (Z ⟨.short u,rfl⟩).elim
    | chain u => exact (Z ⟨.chain u,rfl⟩).elim
    | finish => exact (Z ⟨.finish,rfl⟩).elim
    | dead => exact (Z ⟨.dead,rfl⟩).elim
  exact Equiv.ofBijective f ⟨I,S⟩

noncomputable def outsideGatePerm (P : Spec l d) (g : Nat) (C : PermutesLongCosets P g)
    (J : Fin (c+1) ≃ PivotCoset l g 0) (m : Nat) :
    Equiv.Perm (OutsideEmbedding (blockEmbedding J d m)) := by
  let E := outsideCoord J d m
  let A : Equiv.Perm (L l) := ⟨P.perm.toFun,P.perm.invFun,P.perm.left_inv,P.perm.right_inv⟩
  let V := Equiv.subtypeEquiv A (p:=fun x => x.val%g≠0) (q:=fun x => x.val%g≠0) (by
    intro x
    have Z := C x 0
    rw [P.fixes_zero] at Z
    change x.val%g≠0 ↔ (P.perm.toFun x).val%g≠0
    exact not_congr (by simpa using Z.symm))
  exact E.symm.trans (V.trans E)

theorem outsideGatePerm_actual (P : Spec l d) (g : Nat) (C : PermutesLongCosets P g)
    (gp : g∣P.pivot.val) (J : Fin (c+1) ≃ PivotCoset l g 0)
    (x : OutsideEmbedding (blockEmbedding J d m)) :
    gate P x.val=(outsideGatePerm P g C J m x).val := by
  let E := outsideCoord J d m
  obtain ⟨z,rfl⟩ := E.surjective x
  have G : (E z).val=(Pos.long z.val : Pos l d m) := rfl
  rw [G]
  have N0 : z.val≠0 := fun E => z.prop (by rw [E]; simp)
  have NP : z.val≠P.pivot := fun E => z.prop (E.symm ▸ Nat.mod_eq_zero_of_dvd gp)
  rw [gate,if_neg N0,if_neg NP]
  dsimp only [outsideGatePerm,Equiv.trans_apply]
  rw [E.symm_apply_apply]
  rfl

/-- A compatible reduced predecessor extends to a full genuine
predecessor, uniquely on the outside by inverse block permutation. -/
theorem focused_raw_gate_lift (P : Spec l d) (g s c : Nat) (E : (c+1)*g=l+1)
    (F : P.pivot.val=g*s) (gp : 0<g) (cp : Nat.Coprime s (c+1)) (hc : 0<c)
    (C : PermutesLongCosets P g) (Q : q l d=q c d) (T : Mask (Pos l d m))
    (X : Mask (Pos c d m)) (XC : CoreOnly X)
    (compat : ∀ x, back (reducedPivotSpec P g s c E F gp cp hc C) X x=
      T (embedZeroBlock (zeroCoord P g s c E F gp cp) x)) :
    ∃ Y : Mask (Pos l d m), CoreOnly Y ∧ back P Y=T ∧
      (∀ x, Y (embedZeroBlock (zeroCoord P g s c E F gp cp) x)=X x) ∧
      (∀ x : OutsideEmbedding (blockEmbedding (zeroCoord P g s c E F gp cp) d m),
        Y (outsideGatePerm P g C (zeroCoord P g s c E F gp cp) m x).val=T x.val) := by
  let J := zeroCoord P g s c E F gp cp
  let U := reducedPivotSpec P g s c E F gp cp hc C
  let e := blockEmbedding J d m
  let p := outsideGatePerm P g C J m
  let Y := liftPartitionMask e p T X
  have G : g∣P.pivot.val := ⟨s,F⟩
  have H := liftPartition_pullback e (gate U) (gate P) p
    (fun x => (embedZeroBlock_gate P g s c E F gp cp hc C Q x).symm) (outsideGatePerm_actual P g C G J) T X compat
  have I (x : Pos c d m) : Y (embedZeroBlock J x)=X x := liftPartition_inside e p T X x
  exact ⟨Y,⟨(I .finish).trans XC.1,(I .dead).trans XC.2⟩,funext H,I,liftPartition_outside e p T X⟩

end ReversalFormal.GeneralGates
