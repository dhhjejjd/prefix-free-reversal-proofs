import ReversalFormal.OddPivotComplete

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (single emptyMask)

/-- Interface for lifting a focused reduced computation backwards while
keeping the potential outside the focused part unchanged. -/
structure FocusedLift (P : Spec l d) (U : Spec c d) (m : Nat)
    (good : Mask (Pos l d m) → Prop) where
  project : Mask (Pos l d m) → Mask (Pos c d m)
  outside : Mask (Pos l d m) → Nat
  potential : ∀ T, canonicalPotential T=canonicalPotential (project T)+outside T
  spin : ∀ T k X, good T → project T=rotated X k → CoreOnly X → HasLocalPhase X →
    ∃ Y, good Y ∧ project Y=X ∧ outside Y=outside T ∧ CappedBackStep P T Y
  gate : ∀ T X, good T → project T=back U X → CoreOnly X → HasLocalPhase X →
    ∃ Y, good Y ∧ project Y=X ∧ outside Y=outside T ∧ CappedBackStep P T Y

private theorem capped_local (U : Spec c d) (hc : 0<c) {X : Mask (Pos c d m)}
    (R : CappedCoreRun U m b X) : HasLocalPhase X := by
  obtain ⟨w,N,W,_⟩ := R.actual_prefix_word
  exact W ▸ reachable_has_local_phase hc U w N

/-- The backward lift is constructive on an actual capped run, not on a
local surrogate. Its base is the real first singleton of the reduced word. -/
theorem FocusedLift.reverse_to_single {P : Spec l d} {U : Spec c d}
    (hc : 0<c) {G : Mask (Pos l d m) → Prop} (F : FocusedLift P U m G)
    {X : Mask (Pos c d m)} (R : CappedCoreRun U m b X)
    (nonzero : X≠emptyMask) (T : Mask (Pos l d m)) (G0 : G T) (E : F.project T=X) :
    ∃ Y, G Y ∧ F.project Y=single (.long 0) ∧ F.outside Y=F.outside T ∧
      BackStep P T Y ∧ ∀ cap, b+F.outside T≤cap → CappedCoreRun P m cap Y →
        CappedCoreRun P m cap T := by
  induction R generalizing T with
  | empty => exact (nonzero rfl).elim
  | single w =>
    exact ⟨T,G0,E,rfl,⟨[],rfl⟩,fun _ _ C => C⟩
  | @spin X R k ih =>
    have NX : X≠emptyMask := by
      intro J
      subst X
      exact nonzero rfl
    obtain ⟨Z,ZG,Zp,Zout,W⟩ := F.spin T k X G0 E R.inv.1 (capped_local U hc R)
    obtain ⟨Y,YG,Yp,Yout,B,L⟩ := ih NX Z ZG Zp
    refine ⟨Y,YG,Yp,Yout.trans Zout,BackStep.trans P W.1 B,fun cap C S => W.2 cap ?_ (L cap ?_ S)⟩
    · rw [F.potential T,E,canonical_rotation_conserves]
      exact Nat.le_trans (Nat.add_le_add_right R.inv.2 _) C
    · rwa [Zout]
  | @merge X R K ih =>
    have NX : X≠emptyMask := by
      intro J
      subst X
      exact nonzero rfl
    obtain ⟨Z,ZG,Zp,Zout,W⟩ := F.gate T X G0 E R.inv.1 (capped_local U hc R)
    obtain ⟨Y,YG,Yp,Yout,B,L⟩ := ih NX Z ZG Zp
    refine ⟨Y,YG,Yp,Yout.trans Zout,BackStep.trans P W.1 B,fun cap C S => W.2 cap ?_ (L cap ?_ S)⟩
    · rw [F.potential T,E]
      exact Nat.le_trans (Nat.add_le_add_right K _) C
    · rwa [Zout]

private theorem reduced_single_rank : canonicalPotential (single (.long (0:L c)) : Mask (Pos c d m))=2 := by
  classical
  have W : ExitObstructions.occupied (single (.long (0:L c)) : Mask (Pos c d m))={.long 0} := by
    ext x
    simp [ExitObstructions.mem_occupied,single]
  simp [canonicalPotential,totalWeight,W,longMass,single,TopBand.bitCount]

/-- Exact induction principle for focused-coset sufficiency: a projection
of potential two does not yield a strict global descent by itself and
must be repaired by a separate step. -/
theorem focused_unit_buffer (P : Spec l d) (U : Spec c d) (hc : 0<c)
    (G : Mask (Pos l d m) → Prop) (F : Mask (Pos l d m) → FocusedLift P U m G)
    (base : ∀ T, G T → canonicalPotential T<2 → CappedCoreRun P m (canonicalPotential T+1) T)
    (choose : ∀ T, G T → 2≤canonicalPotential T →
      2≤canonicalPotential ((F T).project T) ∧
        CappedCoreRun U m (canonicalPotential ((F T).project T)+1) ((F T).project T))
    (repair : ∀ T Z, G Z → (F T).project Z=single (.long 0) →
      ∃ Y, G Y ∧ canonicalPotential Y+1=canonicalPotential Z ∧ CappedBackStep P Z Y)
    (T : Mask (Pos l d m)) (TG : G T) :
    CappedCoreRun P m (canonicalPotential T+1) T := by
  have run (n : Nat) : ∀ T, G T → canonicalPotential T=n →
      CappedCoreRun P m (canonicalPotential T+1) T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T TG E
      by_cases H : canonicalPotential T<2
      · exact base T TG H
      obtain ⟨bound,R⟩ := choose T TG (by omega)
      have N : (F T).project T≠emptyMask := by
        intro J
        have zero : canonicalPotential (emptyMask : Mask (Pos c d m))=0 := by
          classical
          simp [canonicalPotential,totalWeight,longMass,emptyMask,ExitObstructions.occupied,TopBand.bitCount]
        change 2≤canonicalPotential ((F T).project T) at bound
        rw [J,zero] at bound
        omega
      obtain ⟨Z,ZG,Zp,Zout,_,lift⟩ := (F T).reverse_to_single hc R N T TG rfl
      have Zrank := (F T).potential Z
      rw [Zp,reduced_single_rank,Zout] at Zrank
      have Trank := (F T).potential T
      have cap : canonicalPotential ((F T).project T)+1+(F T).outside T=canonicalPotential T+1 := by omega
      by_cases HZ : canonicalPotential Z<canonicalPotential T
      · exact lift _ (by omega) ((ih _ (by omega) Z ZG rfl).weaken (by omega))
      · obtain ⟨Y,YG,Yrank,RY⟩ := repair T Z ZG Zp
        change 2≤canonicalPotential ((F T).project T) at bound
        have J : canonicalPotential Z=canonicalPotential T := by omega
        exact lift _ (by omega) (RY.2 _ (by omega)
          ((ih _ (by omega) Y YG rfl).weaken (by omega)))
  exact run _ T TG rfl

end ReversalFormal.GeneralGates
