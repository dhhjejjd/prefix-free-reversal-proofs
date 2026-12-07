import ReversalFormal.GeneralInverseSemantics

namespace ReversalFormal

/-- Logical midpoint recurrence underlying the deterministic space bound.
The existential ranges over the current vertex type, not over input words. -/
def midpointReach (D : DFA Q) : Nat → Q → Q → Prop
  | 0,s,t => s=t ∨ D.step s false=t ∨ D.step s true=t
  | n+1,s,t => ∃ u, midpointReach D n s u ∧ midpointReach D n u t

theorem midpointReach_spec (D : DFA Q) (n : Nat) (s t : Q) :
    midpointReach D n s t ↔ ∃ w : Word, w.length≤2^n ∧ run D s w=t := by
  induction n generalizing s t with
  | zero =>
    constructor
    · rintro (E|E|E)
      · exact ⟨[],by decide,E⟩
      · exact ⟨[false],by decide,E⟩
      · exact ⟨[true],by decide,E⟩
    · rintro ⟨w,L,E⟩
      cases w with
      | nil => exact Or.inl E
      | cons b u =>
        cases u with
        | nil => cases b; exact Or.inr (Or.inl E); exact Or.inr (Or.inr E)
        | cons c u =>
          simp only [List.length_cons,Nat.pow_zero] at L
          omega
  | succ n ih =>
    constructor
    · rintro ⟨u,A,B⟩
      obtain ⟨v,V,R⟩ := (ih s u).1 A
      obtain ⟨w,W,S⟩ := (ih u t).1 B
      refine ⟨v++w,?_,by rw [run_append,R,S]⟩
      rw [List.length_append,Nat.pow_succ]
      omega
    · rintro ⟨w,W,E⟩
      let v := w.take (2^n)
      let u := run D s v
      let z := w.drop (2^n)
      have R : v++z=w := List.take_append_drop _ _
      have VL : v.length≤2^n := by simp [v]
      have ZL : z.length≤2^n := by
        rw [Nat.pow_succ] at W
        simp only [z,List.length_drop]
        omega
      have Z : run D u z=t := by rw [show u=run D s v from rfl,←run_append,R,E]
      exact ⟨u,(ih s u).2 ⟨v,VL,rfl⟩,(ih u t).2 ⟨z,ZL,Z⟩⟩

/-- For the inverse graph the recursive depth is the number of source states,
even though a witnessing word can have exponential length. -/
theorem inverse_midpoint_exact (D : DFA Q) [Fintype Q] (T : Mask Q) :
    midpointReach (inverseDFA D) (Fintype.card Q) D.final T ↔
      ∃ w : Word, play D D.final w=T := by
  rw [midpointReach_spec]
  constructor
  · rintro ⟨w,_,E⟩
    exact ⟨w,(inverseDFA_run D D.final w).symm.trans E⟩
  · intro H
    obtain ⟨w,W,L⟩ := reverse_short_word D T H
    exact ⟨w,L.le,(inverseDFA_run D D.final w).trans W⟩


def midpointBit (D : DFA Q) [DecidableEq Q] (vertices : List Q) : Nat → Q → Q → Bool
  | 0,s,t => decide (s=t) || decide (D.step s false=t) || decide (D.step s true=t)
  | n+1,s,t => vertices.any (fun u => midpointBit D vertices n s u && midpointBit D vertices n u t)

theorem midpointBit_spec (D : DFA Q) [DecidableEq Q] (vertices : List Q)
    (covers : ∀ u, u∈vertices) (n : Nat) (s t : Q) :
    midpointBit D vertices n s t=true ↔ midpointReach D n s t := by
  induction n generalizing s t with
  | zero => simp [midpointBit,midpointReach,Bool.or_eq_true,or_assoc]
  | succ n ih =>
    simp [midpointBit,midpointReach,List.any_eq_true,ih,covers]

end ReversalFormal
