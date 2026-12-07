import ReversalFormal.ParitySwap

namespace ReversalFormal.GeneralGates.ParitySwapBarrier
open ReversalFormal ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn)
open ReversalFormal.ExitObstructions (occupied)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

abbrev State := Pos 5 7 1

def pi : L 5 → L 5 := ![0,5,2,1,4,3]
def inv : L 5 → L 5 := ![0,3,2,5,4,1]

def witness : Spec 5 7 where
  pivot := 1
  pivot_ne_zero := by decide
  perm := ⟨pi,inv,by intro x; fin_cases x <;> decide,by intro x; fin_cases x <;> decide⟩
  fixes_zero := rfl

theorem respects_parity : PreservesLongParity witness := by
  intro x
  fin_cases x <;> decide

def target : Mask State
  | .long x => decide (2≤x.val)
  | .short x => decide (x.val=3 ∨ x.val=4 ∨ x.val=6 ∨ x.val=7)
  | _ => false

def word : Word :=
  ("010101101011010010111011111111100011000011111011101111110111111011111111111110".toList).map (· == '1')

theorem word_hit : play (machine witness 1) (machine witness 1).final word=target := by
  funext z
  cases z with
  | long u => fin_cases u <;> decide
  | short u => fin_cases u <;> decide
  | chain u => fin_cases u <;> decide
  | finish | dead => decide

theorem target_potential : canonicalPotential target=12 := by
  have O : occupied target=
      ({.long 2,.long 3,.long 4,.long 5,.short 3,.short 4,.short 6,.short 7} : Finset State) := by
    ext z
    cases z with
    | long u => fin_cases u <;> decide
    | short u => fin_cases u <;> decide
    | chain u => fin_cases u <;> decide
    | finish | dead => decide
  unfold canonicalPotential totalWeight longMass
  rw [O]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  decide

private theorem offsets (k : Fin 24) (H : bothPhase (rotated target k.val) 0) :
    k.val=0 ∨ k.val=12 := by
  unfold bothPhase at H
  fin_cases k <;> first | (left; decide) | (right; decide) | exact False.elim ((by decide : ¬_ ) H)

private theorem orbit_zero :
    canonicalCandidate witness (rotated target 0)=rotated target 7 := by
  funext x
  cases x with
  | long u => fin_cases u <;> decide
  | short u => fin_cases u <;> decide
  | chain u => fin_cases u <;> decide
  | finish | dead => decide

private theorem not_local_twelve :
    ¬ HasLocalPhase (canonicalCandidate witness (rotated target 12)) := by
  intro H
  have V := (phaseCheck_true _).2 H
  have N : phaseCheck (canonicalCandidate witness (rotated target 12))=false := by decide
  rw [N] at V
  contradiction

private theorem only_orbit (Y : Mask State) (YC : CoreOnly Y)
    (Ylocal : HasLocalPhase Y) (rank : canonicalPotential Y≤12) (H : RotationOrbit target (back witness Y)) :
    RotationOrbit target Y := by
  obtain ⟨k,K⟩ := H
  let j : Fin 24 := ⟨k%24,Nat.mod_lt _ (by decide)⟩
  have E : back witness Y=rotated target j.val := K.trans (rotated_mod target k)
  have A : bothPhase (rotated target j.val) 0 := E ▸ phase_b_after_core witness Y YC
  have le : canonicalPotential Y≤canonicalPotential (back witness Y) := by
    rw [E,canonical_rotation_conserves,target_potential]
    exact rank
  have pivot : (rotated target j.val) (.long witness.pivot)=false := by
    rcases offsets j A with H|H
    · rw [H]; decide
    · rw [H]; decide
  have bit : Y (tiedShort 5 7 1)=false := by
    have Q := congrFun E (.long witness.pivot)
    change Y (gate witness (.long witness.pivot))=rotated target j.val (.long witness.pivot) at Q
    simpa [gate,witness] using Q.trans pivot
  have CY := (canonicalPhase_fixed Y).2 (inverse_forced_canonical witness (by decide) Y YC le bit)
  let Z := canonicalCandidate witness (rotated target j.val)
  have ZC := canonicalCandidate_core witness (rotated target j.val)
  have CZ := (canonicalPhase_fixed Z).2 (canonicalPhase_isCanonical _ (by decide))
  have ZB : back witness Z=rotated target j.val :=
    canonicalCandidate_actual witness (by decide) _ (by exact ⟨rfl,rfl⟩) A
  have Eq := canonicalPhase_unique witness (by decide) Y Z YC ZC (E.trans ZB.symm)
  rw [CY,CZ] at Eq
  rcases offsets j A with p|p
  · refine ⟨7,Eq.trans ?_⟩
    change canonicalCandidate witness (rotated target j.val)=_
    rw [p,orbit_zero]
  · exfalso
    apply not_local_twelve
    exact by
      have V : HasLocalPhase Z := Eq ▸ Ylocal
      change HasLocalPhase (canonicalCandidate witness (rotated target j.val)) at V
      rwa [p] at V

private theorem capped_avoids_orbit (Y : Mask State) (R : CappedCoreRun witness 1 12 Y) :
    ¬RotationOrbit target Y := by
  induction R with
  | empty =>
    rintro ⟨k,K⟩
    have H := congrArg canonicalPotential K
    rw [canonical_rotation_conserves,target_potential] at H
    simp [canonicalPotential,totalWeight,longMass,CoprimeThree.emptyMask,occupied,TopBand.bitCount] at H
  | single _ =>
    rintro ⟨k,K⟩
    have H := congrArg canonicalPotential K
    rw [canonical_rotation_conserves,target_potential] at H
    have q : canonicalPotential (CoprimeThree.single (.long (0:L 5)) : Mask State)=2 := by decide
    rw [q] at H
    contradiction
  | spin R k ih => exact fun O => ih (rotationOrbit_cancel target _ k O)
  | merge R _ ih =>
    intro K
    have C := R.inv
    obtain ⟨w,W⟩ := R.hit
    have n : w≠[] := by
      rintro rfl
      have P := congrFun W (.finish : State)
      change true=_ at P
      rw [C.1.1] at P
      contradiction
    apply ih (only_orbit _ C.1 (W ▸ reachable_has_local_phase (by decide) witness w n) C.2 K)

theorem all_words_overshoot (w : Word) (W : play (machine witness 1) (machine witness 1).final w=target) :
    ∃ v s : Word, v≠[] ∧ v++s=w ∧
      12<canonicalPotential (play (machine witness 1) (machine witness 1).final v) := by
  classical
  by_contra! H
  have n : w≠[] := by
    rintro rfl
    have E := congrFun W (.long (2:L 5))
    contradiction
  have R := capped_of_prefix witness w n H
  rw [W] at R
  exact capped_avoids_orbit _ R ⟨0,by funext x; cases x <;> simp [rotated,coreTurn]⟩

private theorem word_prefix_cap (k : Fin (word.length+1)) :
    canonicalPotential (play (machine witness 1) (machine witness 1).final (word.take k.val))≤13 := by
  fin_cases k <;> decide

theorem exact_peak_thirteen (b : Nat) :
    (∃ w : Word, play (machine witness 1) (machine witness 1).final w=target ∧
      ∀ v s : Word, v++s=w →
        canonicalPotential (play (machine witness 1) (machine witness 1).final v)≤b) ↔ 13≤b := by
  constructor
  · rintro ⟨w,W,H⟩
    obtain ⟨v,s,_,E,V⟩ := all_words_overshoot w W
    exact le_trans (Nat.succ_le_of_lt V) (H v s E)
  · intro H
    refine ⟨word,word_hit,?_⟩
    intro v s E
    have B : v.length≤word.length := by rw [←E,List.length_append]; omega
    have C := word_prefix_cap ⟨v.length,by omega⟩
    change canonicalPotential (play (machine witness 1) (machine witness 1).final (word.take v.length))≤13 at C
    rw [←E,List.take_left] at C
    exact C.trans H

end ReversalFormal.GeneralGates.ParitySwapBarrier
