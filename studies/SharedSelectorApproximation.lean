import ReversalFormal.SelectorPerturbation
import ReversalFormal.SelectorBinomialBudget

namespace SharedSelectorApproximation
open SelectorIdealArithmetic SelectorWeightedPlacements SelectorCollisionCounting SelectorPerturbation
open SharedReverseSimulation SharedReverseCardinality SelectorCollisionRepair

/-- The approximation is entirely constructive once a low-overlap
selector support is supplied. The only loss comes from collisions of
short shapes, plus the Euclidean remainder (at most three). -/
theorem approximate_of_support {W : ℕ} (Wpos : 1≤W)
    (x : Fin (W+1)→ℕ) (ordered : StrictAnti x) (H K D : ℕ)
    (height : x 0≤H)
    (base : ideal (triple x)≤D) (target : D<512*2^(W+2))
    (lowOverlap : ∀ d>0,(overlap (coords x) d).card≤K) :
    ∃ (L E : ℕ) (T : Finset (Fin (L+1))),
      T.card=W+1 ∧ Fin.last L∈T ∧ L≤3*H+1024 ∧
      E≤3+2*(L+1)*(short T K).ncard ∧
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
  obtain ⟨lower,upper⟩ := collision_budget T small
  let E := u+2*(weight y-(good T).ncard)
  refine ⟨L,E,T,card,last,?_,?_,?_⟩
  · change perturbed x m b 0≤_
    have e : perturbed x m b 0=3*x 0+m := by simp [perturbed]
    rw [e]
    omega
  · rw [num'] at lower upper
    change weight y≤(good T).ncard+(L+1)*(short T K).ncard at upper
    have bd : weight y-(good T).ncard ≤ (L+1)*(short T K).ncard := by omega
    have p := Nat.mul_le_mul_left 2 bd
    change u+2*(weight y-(good T).ncard) ≤ 3+2*(L+1)*(short T K).ncard
    rw [Nat.mul_assoc]
    omega
  · rw [num'] at lower
    change ideal y+(u:ℤ)=D at aligned
    unfold ideal cost at aligned
    push_cast at aligned
    change (9*2^W+2*(good T).ncard+2)+(u+2*(weight y-(good T).ncard)) =
      (2*y 0+5*(W+1)+8)+D
    have a : ((9*2^W : ℕ):ℤ) = 9*2^W := by push_cast; rfl
    omega


/-- The dense selector parameters give an exact integer form of the
entropy-controlled error, with no real logarithms or floating point. -/
theorem approximate_dense {W : ℕ} (Wpos : 1≤W)
    (x : Fin (W+1)→ℕ) (ordered : StrictAnti x) (K D : ℕ)
    (height : x 0≤7*(W+1))
    (mass : weight (triple x)≤168*2^(W+1))
    (low : 512*2^(W+1)≤D) (target : D<512*2^(W+2))
    (fraction : 1000*K≤143*(W+1))
    (lowOverlap : ∀ d>0,(overlap (coords x) d).card≤K) :
    ∃ (L E : ℕ) (T : Finset (Fin (L+1))),
      T.card=W+1 ∧ Fin.last L∈T ∧ 2*L+5*(W+1)+8≤47*(W+1)+2056 ∧
      (E-3)^1000≤(2*(L+1))^1000*2^(594*(W+1)) ∧
      (9*2^W+2*(good T).ncard+2)+E = (2*L+5*(W+1)+8)+D := by
  have base : ideal (triple x) ≤ D := by
    rw [pow_succ] at mass low
    have m : (weight (triple x):ℤ)≤168*2^W*2 := by exact_mod_cast (by simpa [Nat.mul_assoc] using mass : weight (triple x)≤168*2^W*2)
    have l : 512*2^W*2≤(D:ℤ) := by exact_mod_cast (by simpa [Nat.mul_assoc] using low : 512*2^W*2≤D)
    have pos : (0:ℤ)<2^W := by positivity
    have co : (0:ℤ)≤cost (triple x) := Int.natCast_nonneg _
    unfold ideal
    push_cast
    omega
  obtain ⟨L,E,T,card,last,hL,e,eq⟩ :=
    approximate_of_support Wpos x ordered _ K D height base target lowOverlap
  have entropy := SelectorBinomialBudget.short_entropy T K (by rwa [card])
  rw [card] at entropy
  have e0 : E-3≤(2*(L+1))*(short T K).ncard := by omega
  have e1 := Nat.pow_le_pow_left e0 1000
  rw [mul_pow] at e1
  exact ⟨L,E,T,card,last,by omega,
    e1.trans (Nat.mul_le_mul_left _ entropy),eq⟩

end SharedSelectorApproximation
#print axioms SharedSelectorApproximation.approximate_of_support
#print axioms SharedSelectorApproximation.approximate_dense
