import ReversalFormal.SharedSelectorApproximation
import ReversalFormal.OverlapUnionBudget

namespace SharpSelectorApproximation
open SelectorIdealArithmetic SelectorWeightedPlacements SelectorCollisionCounting SelectorPerturbation
open SharedReverseSimulation SharedReverseCardinality SelectorCollisionRepair

/-- The approximation is entirely constructive once a low-overlap
selector support is supplied. The only loss comes from collisions of
short shapes, plus the Euclidean remainder (at most three). -/
theorem approximate_by_overlap {W : ℕ} (Wpos : 1≤W)
    (x : Fin (W+1)→ℕ) (ordered : StrictAnti x) (H K D : ℕ)
    (height : 3*x 0≤H)
    (base : ideal (triple x)≤D) (target : D<512*2^(W+2))
    (lowOverlap : ∀ d>0,(overlap (coords x) d).card≤K) :
    ∃ (L E : ℕ) (T : Finset (Fin (L+1))),
      T.card=W+1 ∧ Fin.last L∈T ∧ L≤H+1024 ∧
      E≤3+2*(L*((L+1)*2^K)) ∧
      (9*2^W+2*(good T).ncard+2)+E = (2*L+5*(W+1)+8)+D := by
  obtain ⟨m,hm,b,u,hu,aligned⟩ := align_target Wpos x D base target
  let y := perturbed x m b
  have anti : StrictAnti y := ordered_perturbation x m b ordered
  let L := y 0
  let T := selectorSet (positionEmbedding y anti)
  obtain ⟨card,last,num⟩ := selectors_from_arithmetic y anti
  have num' : (validPairs T).ncard=weight y := num
  have small : ∀ d>0,(overlap (support T) d).card≤K := by
    have e : support T=coords y := actual_support y anti
    rw [e]
    exact overlap_survives x m b ordered K lowOverlap
  obtain ⟨lower,upper⟩ := OverlapUnionBudget.sharp_collision_budget T small
  let E := u+2*(weight y-(good T).ncard)
  refine ⟨L,E,T,card,last,?_,?_,?_⟩
  · change perturbed x m b 0≤_
    have e : perturbed x m b 0=3*x 0+m := by simp [perturbed]
    rw [e]
    omega
  · rw [num'] at lower upper
    change weight y≤(good T).ncard+L*((L+1)*2^K) at upper
    have bd : weight y-(good T).ncard ≤ L*((L+1)*2^K) := by omega
    have p := Nat.mul_le_mul_left 2 bd
    change u+2*(weight y-(good T).ncard) ≤ 3+2*(L*((L+1)*2^K))
    omega
  · rw [num'] at lower
    change ideal y+(u:ℤ)=D at aligned
    unfold ideal cost at aligned
    push_cast at aligned
    change (9*2^W+2*(good T).ncard+2)+(u+2*(weight y-(good T).ncard)) =
      (2*y 0+5*(W+1)+8)+D
    have a : ((9*2^W : ℕ):ℤ) = 9*2^W := by push_cast; rfl
    omega



end SharpSelectorApproximation
#print axioms SharpSelectorApproximation.approximate_by_overlap
