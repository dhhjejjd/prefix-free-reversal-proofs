import ReversalFormal.EvenMixedCounterexamples

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn)

def EveryShortPhase (T : Mask (Pos l d m)) : Prop :=
  ∀ j : S d, ∃ i : S d, i.val≡j.val [MOD q l d] ∧
    T (.short i)=T (.short (turn i (q l d)))

theorem choose_equal_after_shift (T : Mask (Pos l d m)) (G : EveryShortPhase T)
    (t : ℕ) (j : S d) :
    ∃ i : S d, i.val≡j.val [MOD q l d] ∧
      T (.short (turn i t))=T (.short (turn (turn i (q l d)) t)) := by
  obtain ⟨u,U,H⟩ := G (turn j t)
  have inv : Function.Surjective (fun x : S d => turn x t) :=
    Finite.surjective_of_injective (fun _ _ E => CoprimeThree.turn_inj t E)
  obtain ⟨i,I⟩ := inv u
  change turn i t=u at I
  rw [←I] at U H
  have E : (i.val+t)≡(j.val+t) [MOD q l d] := by
    unfold Nat.ModEq at *
    rwa [short_step_mod,short_step_mod] at U
  refine ⟨i,Nat.ModEq.add_right_cancel' t E,?_⟩
  rwa [turn_plus_comm (d:=d) i t (q l d)] at H

theorem every_phase_rotated (T : Mask (Pos l d m)) (G : EveryShortPhase T) (k : ℕ) :
    EveryShortPhase (rotated T k) := by
  intro j
  exact choose_equal_after_shift T G k j

theorem no_chain_short_read (P : Spec l d) (T : Mask (Pos l d 0))
    (x : S d) (x0 : x≠0) (xq : x≠dup l d) :
    pre (machine P 0) false T (.short x)=T (.short (turn x (tau d))) := by
  change T (gate P (.short x))=_
  rw [gate,if_neg (fun E => E.elim x0 xq)]
  by_cases X : x=splice l d
  · rw [if_pos X,X]
    unfold chainHead
    rw [dif_neg (by omega : ¬0<(0:Nat))]
    rw [CoprimeThree.turn_add]
  · rw [if_neg X]

theorem duplicated_short_equal (P : Spec l d) (T : Mask (Pos l d m)) :
    pre (machine P m) false T (.short 0)=pre (machine P m) false T (.short (dup l d)) := by
  change T (gate P (.short 0))=T (gate P (.short (dup l d)))
  simp [gate]

theorem every_phase_gate_no_chain (P : Spec l d) (T : Mask (Pos l d 0)) (G : EveryShortPhase T) :
    EveryShortPhase (pre (machine P 0) false T) := by
  intro j
  by_cases J : j.val%q l d=0
  · exact ⟨0,by simpa only [Nat.ModEq,Fin.val_zero,Nat.zero_mod] using J.symm,
      duplicated_short_equal P T⟩
  · obtain ⟨i,M,E⟩ := choose_equal_after_shift T G (tau d) j
    have ph0 : (0:S d).val%q l d=0 := by simp
    have phq : (dup l d).val%q l d=0 := by
      rw [short_step_mod]
      simp
    have I : i.val%q l d≠0 := by
      change i.val%q l d=j.val%q l d at M
      rwa [M]
    have I' : (turn i (q l d)).val%q l d≠0 := by rwa [short_step_same_phase]
    have i0 : i≠0 := fun H => I (H.symm ▸ ph0)
    have iq : i≠dup l d := fun H => I (H.symm ▸ phq)
    have i'0 : turn i (q l d)≠0 := fun H => I' (H.symm ▸ ph0)
    have i'q : turn i (q l d)≠dup l d := fun H => I' (H.symm ▸ phq)
    refine ⟨i,M,?_⟩
    rw [no_chain_short_read P T i i0 iq,no_chain_short_read P T _ i'0 i'q]
    exact E

theorem every_phase_gate_one_phase (P : Spec l d) (T : Mask (Pos l d m)) (q1 : q l d=1) :
    EveryShortPhase (pre (machine P m) false T) := by
  intro j
  exact ⟨0,by simp [q1,Nat.ModEq,Nat.mod_one],duplicated_short_equal P T⟩

/-- Global invariant for both tractable structural regimes. It precisely
recovers the no-alternation necessary condition when reduced periods are even. -/
theorem every_phase_reachable_if_no_chain_or_one_phase (P : Spec l d)
    (regime : m=0 ∨ q l d=1) (w : Word) (hw : w≠[]) :
    EveryShortPhase (play (machine P m) (machine P m).final w) := by
  induction w using List.reverseRecOn with
  | nil => exact (hw rfl).elim
  | append_singleton w b ih =>
    rw [play_append]
    change EveryShortPhase (pre (machine P m) b (play (machine P m) (machine P m).final w))
    by_cases E : w=[]
    · subst w
      cases b
      · change EveryShortPhase (pre (machine P m) false (machine P m).final)
        rw [first_pre]
        intro j
        exact ⟨j,Nat.ModEq.rfl,rfl⟩
      · intro j
        exact ⟨j,Nat.ModEq.rfl,rfl⟩
    · let T := play (machine P m) (machine P m).final w
      have Q : EveryShortPhase T := ih E
      have Tc : CoreOnly T := nonempty_reverse_core P w E
      cases b
      · rcases regime with M|q1
        · subst m; exact every_phase_gate_no_chain P T Q
        · exact every_phase_gate_one_phase P T q1
      · change EveryShortPhase (pre (machine P m) true T)
        rw [pre_spin_is_rotated P T Tc]
        exact every_phase_rotated T Q 1

end ReversalFormal.GeneralGates
