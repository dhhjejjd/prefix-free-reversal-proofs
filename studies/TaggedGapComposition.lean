import Mathlib.Tactic

namespace TaggedGapComposition

inductive Reach (T : Finset (ℕ × ℤ)) : ℕ → ℤ → Prop
  | zero : Reach T 0 0
  | add {n d c e} : Reach T n d → (c,e) ∈ T → Reach T (n+c) (d+e)

def cost (ls : List (ℕ × ℤ)) := (ls.map Prod.fst).sum
def gap (ls : List (ℕ × ℤ)) := (ls.map Prod.snd).sum

/-- Repeated uses are allowed, and the transition enumerates exactly
the aggregate weights and signed gaps of a finite leaf list. -/
theorem reach_iff_leaf_list (T : Finset (ℕ × ℤ)) (n : ℕ) (d : ℤ) :
    Reach T n d ↔
      ∃ ls : List (ℕ × ℤ), (∀ x ∈ ls, x∈T) ∧ cost ls=n ∧ gap ls=d := by
  constructor
  · intro h
    induction h with
    | zero => exact ⟨[],by simp [cost,gap]⟩
    | @add n d c e h he ih =>
      obtain ⟨ls,mem,hc,hg⟩ := ih
      refine ⟨(c,e)::ls,?_,?_,?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact he
        · exact mem x hx
      · simp [cost,← hc,Nat.add_comm]
      · simp [gap,← hg,Int.add_comm]
  · rintro ⟨ls,mem,rfl,rfl⟩
    induction ls with
    | nil => exact Reach.zero
    | cons x tl ih =>
      obtain ⟨c,e⟩ := x
      have old := ih (fun x hx => mem x (List.mem_cons_of_mem _ hx))
      have hd := Reach.add old (mem (c,e) (by simp))
      simpa [cost,gap,Nat.add_comm,Int.add_comm] using hd

end TaggedGapComposition
#print axioms TaggedGapComposition.reach_iff_leaf_list
