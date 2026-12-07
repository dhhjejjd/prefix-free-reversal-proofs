import ReversalFormal.GeneralWitnessEndpoint

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_start turn_zero)

theorem three_q (l : ℕ) (h : ¬3∣l+1) : q l 2=1 := by
  unfold q
  rcases (Nat.dvd_prime Nat.prime_three).1 (Nat.gcd_dvd_right (l+1) 3) with H|H
  · exact H
  · exact (h (H ▸ Nat.gcd_dvd_left (l+1) 3)).elim

theorem short_three_cases (j i : S 2) : i=j ∨ i=turn j 1 ∨ i=turn j 2 := by
  fin_cases j <;> fin_cases i <;> decide

theorem short_three_ne (j : S 2) :
    turn j 1≠j ∧ turn j 2≠j ∧ turn j 2≠turn j 1 ∧ turn (turn j 2) 1=j := by
  fin_cases j <;> decide

def fourUndo (h : L l) (j : S 2) (free : Bool) (T : Mask (Pos l 2 1)) :
    Mask (Pos l 2 1) := fun
  | .long x => if x=h then free else if x=turn h 1 then T (.short j) else T (.long x)
  | .short x => if x=j then T (.long (turn h 1)) else if x=turn j 1 then false else T (.chain 0)
  | .chain _ => T (.short (turn j 2))
  | .finish | .dead => false

/-- The exact bit-by-bit inverse in the user's four-outside-state witness:
the final short coordinate is swapped with the fixed point. -/
theorem fourUndo_back {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1) (h : L l) (j : S 2)
    (free : Bool) (T : Mask (Pos l 2 1)) (Tc : CoreOnly T)
    (zero : T (.long h)=false) (tie : T (.short j)=T (.short (turn j 1))) :
    BackStep (standardSpec l 2 hl) T (fourUndo h j free T) := by
  classical
  let P := standardSpec l 2 hl
  let X := fourUndo h j free T
  have q1 := three_q l h3
  have phase : h.val ≡ j.val [MOD q l 2] := by simp [q1,Nat.ModEq,Nat.mod_one]
  obtain ⟨k,w,K,lh,sj,act⟩ := compatible_actual_gate (m:=1) P h j phase X rfl rfl
  have K' := Nat.le_of_lt K
  have n := short_three_ne j
  have T1 : turn (turn (0 : S 2) 1) k=turn j 1 := by rw [turn_plus_comm,sj]
  have T2 : turn (turn (0 : S 2) 2) k=turn j 2 := by rw [turn_plus_comm,sj]
  have B : turn P.pivot k=turn h 1 := standard_pivot_rotate (d:=2) hl k h lh
  have y0 := boundary_points_ne hl h
  have t0 : tau 2=0 := rfl
  have o2 : offset l 2=2 := by simp [offset,q1]
  refine ⟨w,?_⟩
  funext z
  have YC := coreOnly_play P w X ⟨rfl,rfl⟩
  cases z with
  | long u =>
    rw [act _ (by simp [Core])]
    by_cases uh : u=h
    · subst u
      rw [coreGate_long P K',lh,if_pos rfl,zero]
      rfl
    by_cases uy : u=turn h 1
    · subst u
      rw [coreGate_long P K',lh,B,if_neg y0,if_pos rfl,t0,turn_zero,sj]
      simp [X,fourUndo]
    · have G := standard_coreGate_long_regular (d:=2) (m:=1) hl K' h u lh uh uy
      change coreGate P k (.long u)=.long u at G
      rw [G]
      simp [X,fourUndo,uh,uy]
  | short u =>
    rw [act _ (by simp [Core]),coreGate_short P K',q1,o2,t0,sj,T1,T2,turn_zero]
    rcases short_three_cases j u with E|E|E
    · subst u
      rw [if_pos (Or.inl rfl)]
      change X (.long (turn P.pivot k))=_
      rw [B]
      simp [X,fourUndo,y0]
    · subst u
      rw [if_pos (Or.inr rfl)]
      change X (.long (turn P.pivot k))=_
      rw [B]
      simpa [X,fourUndo,y0] using tie
    · subst u
      rw [if_neg (fun H => H.elim n.2.1 n.2.2.1),if_pos rfl]
      have G : coreTurn k (chainHead l 2 1)=.chain (0:Fin 1) := rfl
      rw [G]
      rfl
  | chain u =>
    have U : u=0 := Subsingleton.elim _ _
    subst u
    rw [act _ (by simp [Core]),coreGate_chain P k]
    simp [o2,t0,T2,X,fourUndo,n.2.1,n.2.2.1]
  | finish => exact YC.1.trans Tc.1.symm
  | dead => exact YC.2.trans Tc.2.symm

end ReversalFormal.GeneralGates
