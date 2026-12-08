import ReversalFormal.GuardedForwardMinimum
import ReversalFormal.GuardedReverseCount
import ReversalFormal.GuardedDenseSupports
import ReversalFormal.GuardedGapArithmetic

namespace GuardedExactSpectrum
open PairCodeMachine GuardedSelectorMachine
open SharedForwardMinimal (selectorIndex)
open SharedSpectrumEndToEnd BifixGapRepair BifixCommonPadding
open TaggedBifixComposition (Bits rev)
open SelectorWeightedPlacements SelectorCollisionCounting SelectorPerturbation
open SharedReverseSimulation (support)
open SelectorCollisionRepair
open scoped BigOperators

variable {L W : ℕ}

theorem both_minima (T : Finset (Fin (L+1))) (card : T.card=W+1) (last : Fin.last L∈T) :
    let K := lang (table (selectorIndex T card))
    isMinimum K (L+4*(W+1)+12) ∧
      isMinimum (List.reverse '' K) (7*2^W+(GuardedReverseCount.good T).ncard+7) ∧
      PairCodeLanguageClass.prefixFree K ∧ BifixPaddingResiduals.suffixFree K := by
  obtain ⟨f,p,s⟩ := GuardedForwardMinimum.guarded_forward_minimum T card last
  exact ⟨f,residual_count_is_minimum _ _ (GuardedReverseCount.guard_reverse_exact T card last)
    (by omega),p,s⟩

theorem witness (T : Finset (Fin (L+1))) (card : T.card=W+1) (last : Fin.last L∈T) (D : ℕ)
    (eq : 7*2^W+(GuardedReverseCount.good T).ncard+7=(L+4*(W+1)+12)+D) :
    Witness (L+4*(W+1)+12) D := by
  let K := lang (table (selectorIndex T card))
  obtain ⟨_,p,s⟩ := GuardedForwardMinimum.guarded_forward_minimum T card last
  have f := GuardedForwardMinimum.guarded_forward_exact T card last
  have r := GuardedReverseCount.guard_reverse_exact T card last
  have ne : K.Nonempty := by
    obtain ⟨u,hu⟩ := GuardedSelectorMachine.accessible (selectorIndex T card)
      (SharedForwardMinimal.selectorIndex_hit T card) .final
    exact ⟨u,hu⟩
  refine ⟨K,⟨ne,p,s,?_,?_⟩,f,r.trans eq⟩
  · exact Set.finite_of_ncard_ne_zero (by rw [f]; omega)
  · exact Set.finite_of_ncard_ne_zero (by change (PairCodeResiduals.residuals (List.reverse '' lang (table (selectorIndex T card)))).ncard ≠ 0; rw [r]; omega)

theorem weight_add_one (y : Fin (W+1)→ℕ) :
    SelectorIdealArithmetic.weight (fun i => y i+1) =
      SelectorIdealArithmetic.weight y+(2^(W+1)-1) := by
  unfold SelectorIdealArithmetic.weight
  simp only [show ∀ i, y i+1+1=y i+1+1 from fun _ => rfl,add_mul,one_mul,Finset.sum_add_distrib]
  have e : (∑ i : Fin (W+1), 2^i.val)=2^(W+1)-1 := by
    have H := SelectorIdealArithmetic.sum_pow (W+1)
    omega
  rw [e]

/-- Approximate a positive gap using the certified guarded binary DFA. -/
theorem approximate (x : Fin (W+1)→ℕ) (ordered : StrictAnti x) (Wpos : 1≤W)
    (D K : ℕ) (height : 6*x 0≤15*(W+1))
    (mass : SelectorIdealArithmetic.weight (SelectorIdealArithmetic.triple x)≤56*2^(W+1))
    (lo : 128*2^(W+1)≤D) (hi : D<128*2^(W+2))
    (overlapBound : ∀ d>0,(overlap (coords x) d).card≤K) :
    ∃ (l E : ℕ) (T : Finset (Fin (l+1))),
      T.card=W+1 ∧ Fin.last l∈T ∧ 2*l≤15*(W+1)+1024 ∧
      E≤1+(l+1)*((l+2)*2^K) ∧
      (7*2^W+(GuardedReverseCount.good T).ncard+7)+E=(l+4*(W+1)+12)+D := by
  have base : GuardedGapArithmetic.ideal (SelectorIdealArithmetic.triple x)≤D := by
    rw [pow_succ] at mass lo
    have m : (SelectorIdealArithmetic.weight (SelectorIdealArithmetic.triple x):ℤ)≤56*2^W*2 := by
      exact_mod_cast (by simpa [Nat.mul_assoc] using mass : SelectorIdealArithmetic.weight (SelectorIdealArithmetic.triple x)≤56*2^W*2)
    have l : 128*2^W*2≤(D:ℤ) := by exact_mod_cast (by simpa [Nat.mul_assoc] using lo : 128*2^W*2≤D)
    have pos : (0:ℤ)<2^W := by positivity
    have co : (0:ℤ)≤GuardedGapArithmetic.cost (SelectorIdealArithmetic.triple x) := Int.natCast_nonneg _
    unfold GuardedGapArithmetic.ideal
    push_cast
    omega
  obtain ⟨m,hm,b,u,hu,A⟩ := GuardedGapArithmetic.align Wpos x D base hi
  let y := SelectorIdealArithmetic.perturbed x m b
  have yo : StrictAnti y := SelectorIdealArithmetic.ordered_perturbation x m b ordered
  let z : Fin (W+1)→ℕ := fun i => y i+1
  have zo : StrictAnti z := fun _ _ h => Nat.add_lt_add_right (yo h) _
  let l := y 0
  let T := selectorSet (positionEmbedding y yo)
  let T' := selectorSet (positionEmbedding z zo)
  have su : support T'=GuardedReversePhases.plusOne (support T) := by
    change support (selectorSet (positionEmbedding z zo)) =
      GuardedReversePhases.plusOne (support (selectorSet (positionEmbedding y yo)))
    rw [actual_support,actual_support]
    ext s
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := (coords_mem z s).mp h
      exact Finset.mem_image.mpr ⟨y i,(coords_mem y _).mpr ⟨i,rfl⟩,rfl⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i,rfl⟩ := (coords_mem y a).mp ha
      exact (coords_mem z _).mpr ⟨i,rfl⟩
  have ov : ∀ d>0,(overlap (support T') d).card≤K := by
    intro d dp
    rw [su]
    have old : (overlap (support T) d).card≤K := by
      change (overlap (support (selectorSet (positionEmbedding y yo))) d).card≤K
      rw [actual_support]
      exact overlap_survives x m b ordered K overlapBound d dp
    have eq : overlap (GuardedReversePhases.plusOne (support T)) d =
        GuardedReversePhases.plusOne (overlap (support T) d) := by
      ext n
      cases n with
      | zero => simp [overlap,GuardedReversePhases.zero_not_plusOne]
      | succ k =>
        change k+1 ∈ _ ↔ k+1∈_
        simp [overlap,GuardedReversePhases.mem_plusOne,
          show k+1+d=(k+d)+1 by omega]
    rw [eq]
    have C : (GuardedReversePhases.plusOne (overlap (support T) d)).card =
        (overlap (support T) d).card := by
      unfold GuardedReversePhases.plusOne
      exact Finset.card_image_of_injOn (fun i _ j _ e => by omega)
    rwa [C]
  obtain ⟨tc,last,_⟩ := selectors_from_arithmetic y yo
  obtain ⟨_,_,weighted⟩ := selectors_from_arithmetic z zo
  have cs : SharedReverseCardinality.good T' = GuardedReverseCount.good T := by
    ext S
    change (SharedReverseQuotients.tailPlacement T' S ∧ S≠∅) ↔
      S≠∅ ∧ ∃ j, SharedSelectorSupports.placed (GuardedReversePhases.plusOne (support T)) S j
    rw [and_comm,SharedReverseQuotients.tailPlacement,su]
  obtain ⟨e1,e2⟩ := OverlapUnionBudget.sharp_collision_budget T' ov
  rw [weighted,cs] at e1 e2
  let E := u+(SelectorIdealArithmetic.weight z-(GuardedReverseCount.good T).ncard)
  refine ⟨l,E,T,tc,last,?_,?_,?_⟩
  · change 2*SelectorIdealArithmetic.perturbed x m b 0≤_
    have e : SelectorIdealArithmetic.perturbed x m b 0=3*x 0+m := by simp [SelectorIdealArithmetic.perturbed]
    rw [e]
    omega
  · change SelectorIdealArithmetic.weight z≤(GuardedReverseCount.good T).ncard+(l+1)*((l+2)*2^K) at e2
    change u+(SelectorIdealArithmetic.weight z-(GuardedReverseCount.good T).ncard)≤_
    omega
  · change GuardedGapArithmetic.ideal y+(u:ℤ)=D at A
    unfold GuardedGapArithmetic.ideal GuardedGapArithmetic.cost at A
    push_cast at A
    change SelectorIdealArithmetic.weight (fun i => y i+1)≥(GuardedReverseCount.good T).ncard at e1
    change (7*2^W+(GuardedReverseCount.good T).ncard+7)+
      (u+(SelectorIdealArithmetic.weight (fun i => y i+1)-(GuardedReverseCount.good T).ncard))=
      (y 0+4*(W+1)+12)+D
    rw [weight_add_one] at e1 ⊢
    rw [pow_succ] at e1 ⊢
    have P : 0<(2:ℕ)^W := by positivity
    have a : (((2:ℕ)^W):ℤ)=(2:ℤ)^W := by push_cast; rfl
    omega

end GuardedExactSpectrum
#print axioms GuardedExactSpectrum.both_minima
#print axioms GuardedExactSpectrum.approximate
