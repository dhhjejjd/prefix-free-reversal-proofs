import ReversalFormal.ParitySparse
import ReversalFormal.ParityFrozen
import ReversalFormal.ParityDimer
import ReversalFormal.PeakFramework

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn)

theorem parity_no_eleven_solver (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1) : EmptyLongNoElevenSolver P m := by
  classical
  intro T C loc empty no11
  have lift : LowerResult P T →
      CappedCoreRun P m (canonicalPotential T+1) T ∨
        (∃ X, BackStep P T X ∧ CoreOnly X ∧ HasLocalPhase X ∧
          canonicalPotential X+1=canonicalPotential T ∧
          ∀ cap, canonicalPotential T+1≤cap → CappedCoreRun P m cap X → CappedCoreRun P m cap T) := by
    rintro ⟨X,CX,LX,W,B,F⟩
    exact Or.inr ⟨X,B,CX,LX,W,F⟩
  by_cases sparse : ∃ a b : S d, ∀ z : S d, row T z=true → z=a ∨ z=b
  · rcases parity_sparse_core_classification P odd pivot1 q2 D4 hd LL m0 T C empty sparse with R|D
    · exact Or.inl R
    · exact lift D
  push Not at sparse
  by_cases fullBuffer : ∃ i : Fin m, T (.chain i)=true
  · by_cases zeroes : ∃ j : S d, row T j=false ∧ row T (turn j 1)=false ∧ row T (turn j 2)=false
    · obtain ⟨x,A,_,_⟩ := sparse 0 0
      exact lift (parity_triple_zero_with_buffer_descent P odd pivot1 q2 D4 hd LL m0 T C empty
        zeroes ⟨x,A⟩ fullBuffer)
    have frozen (x : S d) (A : row T x=false) (B : row T (turn x 2)=false) :
        row T (turn x 1)=true :=
      Bool.eq_true_of_not_eq_false (fun H => zeroes ⟨x,A,H,B⟩)
    by_cases iz : ∃ i : Fin m, T (.chain i)=false
    · obtain ⟨i,I⟩ := iz
      obtain ⟨_,j,_,_,E⟩ := find_tie_at T q2 loc
      have j0 : row T j=false := by
        apply Bool.eq_false_iff.2
        intro J
        rw [no11 j J,J] at E
        contradiction
      obtain ⟨x,H,M,_⟩ := sparse (turn j 1) (turn j 1)
      exact lift (parity_drain_isolated_short_descent P odd pivot1 q2 D4 hd LL m0 T C empty
        j j0 (frozen j j0 (E.symm.trans j0)) (E.symm.trans j0) ⟨x,M,H⟩ i I)
    · exact lift (parity_full_chain_frozen_plateau_descent P odd pivot1 q2 D4 hd m0 LL T C empty
        (fun x => Bool.eq_true_of_not_eq_false (fun H => iz ⟨x,H⟩)) loc no11 frozen)
  · have ec (x : Fin m) : T (.chain x)=false := Bool.eq_false_iff.2 (fun H => fullBuffer ⟨x,H⟩)
    by_cases isolated : ∃ j : S d, row T j=false ∧ row T (turn j 1)=true ∧ row T (turn j 2)=false
    · obtain ⟨j,A,B,F⟩ := isolated
      obtain ⟨x,H,M,_⟩ := sparse (turn j 1) (turn j 1)
      exact lift (parity_drain_isolated_short_descent P odd pivot1 q2 D4 hd LL m0 T C empty
        j A B F ⟨x,M,H⟩ ⟨0,m0⟩ (ec _))
    · have Z : ZeroTies T := by
        intro x E
        have j0 : row T x=false := by
          apply Bool.eq_false_iff.2
          intro J
          exact Bool.false_ne_true ((no11 x J).symm.trans (E.symm.trans J))
        exact ⟨j0,Bool.eq_false_iff.2 (fun H => isolated ⟨x,j0,H,E.symm.trans j0⟩)⟩
      exact lift (parity_zeroTies_dimer_descent P odd pivot1 q2 hd m0 T C empty ec Z loc sparse)

theorem parity_empty_long_solver (P : Spec l d) (odd : OddPivotImage P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1) : EmptyLongParitySolver P m :=
  emptyLongParitySolver_of_no_eleven P odd pivot1 q2 D4 hd m0 LL
    (parity_no_eleven_solver P odd pivot1 q2 D4 hd m0 LL)

/-- Unconditional exact core reachability for the entire parity-preserving model. -/
theorem parity_reachable_iff_local (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1) (T : Mask (Pos l d m)) (C : CoreOnly T) :
    Hit P m T ↔ HasLocalPhase T :=
  parity_reachable_iff_local_using_empty P pres pivot1 q2 D4 hd LL m0
    (parity_empty_long_solver P (oddPivot_of_preserves P pres pivot1 q2) pivot1 q2 D4 hd m0 LL) T C

/-- Every local target admits an actual word with the same one-unit buffer,
uniformly in both cycle lengths, chain length and parity-preserving permutation. -/
theorem parity_local_core_peak_bound (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (LL : 4≤l+1) (T : Mask (Pos l d m)) (C : CoreOnly T) (L : HasLocalPhase T) :
    CoreWordPeakLE P m T (canonicalPotential T+1) :=
  (coreWordPeakLE_iff_capped P m T _).2
    (parity_local_capped_using_empty P pres pivot1 q2 D4 hd m0 LL
      (parity_empty_long_solver P (oddPivot_of_preserves P pres pivot1 q2) pivot1 q2 D4 hd m0 LL) T C L)

theorem parity_reversal_card (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (LE : l+1=h*2) (SE : d+1=(e+1)*2) (ev : Even (e+1))
    (LL : 4≤l+1) (m0 : 0<m) :
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) =
      1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  have D4 : 4∣d+1 := by
    obtain ⟨r,R⟩ := ev
    refine ⟨r,?_⟩
    rw [SE,R]
    omega
  exact parity_reversal_card_using_empty P pres pivot1 q2 hd LE SE ev LL m0
    (parity_empty_long_solver P (oddPivot_of_preserves P pres pivot1 q2) pivot1 q2 D4 hd m0 LL)

private theorem parity_length_two_is_identity (P : Spec 1 d) (pres : PreservesLongParity P) :
    ∀ x, P.perm.toFun x=x := by
  intro x
  apply Fin.ext
  have E := pres x
  rwa [Nat.mod_eq_of_lt (P.perm.toFun x).isLt,Nat.mod_eq_of_lt x.isLt] at E

theorem parity_reachable_iff_local_all_lengths (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) :
    Hit P m T ↔ HasLocalPhase T := by
  by_cases LL : 4≤l+1
  · exact parity_reachable_iff_local P pres pivot1 q2 D4 hd m0 LL T C
  · have A : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
    have H : l=1 := by obtain ⟨n,N⟩ := A; omega
    subst l
    exact length_two_reachable_iff_local P (parity_length_two_is_identity P pres) pivot1 q2 D4 hd m0 T C

theorem parity_peak_bound_all_lengths (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (L : HasLocalPhase T) :
    CoreWordPeakLE P m T (canonicalPotential T+1) := by
  by_cases LL : 4≤l+1
  · exact parity_local_core_peak_bound P pres pivot1 q2 D4 hd m0 LL T C L
  · have A : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
    have H : l=1 := by obtain ⟨n,N⟩ := A; omega
    subst l
    exact identity_local_core_peak_bound P (parity_length_two_is_identity P pres) pivot1 q2 D4 hd m0 T C L

theorem parity_core_peak_dichotomy (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (L : HasLocalPhase T)
    (h : ∃ b, CoreWordPeakLE P m T b) :
    (corePeak P m T h=canonicalPotential T ↔ CappedCoreRun P m (canonicalPotential T) T) ∧
    (corePeak P m T h=canonicalPotential T+1 ↔ ¬CappedCoreRun P m (canonicalPotential T) T) := by
  have A := target_le_corePeak P m T h
  have B := (corePeak_le_iff P m T h _).2 ((coreWordPeakLE_iff_capped P m T _).1
    (parity_peak_bound_all_lengths P pres pivot1 q2 D4 hd m0 T C L))
  have E := corePeak_le_iff P m T h (canonicalPotential T)
  constructor
  · rw [←E]; omega
  · rw [←E]; omega

/-- End-to-end for the actual binary DFA: prefix-freeness, source state
complexity, and the exact reversal state complexity. -/
theorem parity_model_end_to_end (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (LE : l+1=h*2) (SE : d+1=(e+1)*2) (ev : Even (e+1)) (m0 : 0<m) :
    prefixFree (accepts (machine P m)) ∧
    Nat.card (Residuals (accepts (machine P m)))=2*h+2*(e+1)+m+2 ∧
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) =
      1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  refine ⟨isPrefixFree P m,?_,?_⟩
  · rw [source_card P m hd]; omega
  · by_cases LL : 4≤l+1
    · exact parity_reversal_card P pres pivot1 q2 hd LE SE ev LL m0
    · have H : l=1 := by omega
      subst l
      exact identity_two_phase_reversal_card_all_lengths P (parity_length_two_is_identity P pres)
        pivot1 q2 hd LE SE ev m0

theorem nonidentity_example_reversal_card :
    Nat.card (Residuals (reverseLang (accepts (machine ParitySwapBarrier.witness 1))))=30969 := by
  rw [(parity_model_end_to_end (h:=3) (e:=3) _ ParitySwapBarrier.respects_parity
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2]
  decide

/-- The unit-buffer result with the true initial DFA mask included in the peak. -/
theorem parity_actual_word_peak_bound (P : Spec l d) (pres : PreservesLongParity P)
    (pivot1 : P.pivot=turn 0 1) (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1)
    (m0 : 0<m) (T : Mask (Pos l d m)) (C : CoreOnly T) (L : HasLocalPhase T) :
    ActualWordPeakLE P m T (canonicalPotential T+1) :=
  (actualWordPeakLE_iff_core P m T C _).2
    ⟨by omega,parity_peak_bound_all_lengths P pres pivot1 q2 D4 hd m0 T C L⟩

end ReversalFormal.GeneralGates
