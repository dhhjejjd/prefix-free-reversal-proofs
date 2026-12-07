import ReversalFormal.RareStepReduction

namespace ReversalFormal.ShortestCircular

/-- Exactly the four grouped rotations and two alternating rotations.
This is a word classification, not a search through circular masks. -/
theorem balanced_word_types (w : List Bool) (hs : w.count false=2)
    (ht : w.count true=2) :
    w=[false,false,true,true] ∨ w=[false,true,true,false] ∨
    w=[true,true,false,false] ∨ w=[true,false,false,true] ∨
    w=[false,true,false,true] ∨ w=[true,false,true,false] := by
  have L := count_length w
  rw [hs,ht] at L
  rcases w with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,rest⟩⟩⟩⟩⟩ <;>
    try (simp at L)
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

end ReversalFormal.ShortestCircular
