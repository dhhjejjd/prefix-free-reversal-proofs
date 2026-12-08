import ReversalFormal.FiniteWordResiduals
import ReversalFormal.SelectorCollisionRepair

namespace BifixGapRepair
open BifixPaddingResiduals PairCodeLanguageClass TaggedBifixComposition
open SharedSpectrumEndToEnd
open PairCodeResiduals (residuals)

structure Valid (K : Bits) : Prop where
  nonempty : K.Nonempty
  pref : prefixFree K
  suf : suffixFree K
  finite : (residuals K).Finite
  reverseFinite : (residuals (rev K)).Finite

def Witness (s D : ℕ) : Prop :=
  ∃ K : Bits, Valid K ∧ rc K=s ∧ rc (rev K)=s+D

theorem valid_rev {K : Bits} (h : Valid K) : Valid (rev K) :=
  ⟨h.nonempty.image _,rev_prefix K h.suf,rev_suffix K h.pref,
    h.reverseFinite,by simpa using h.finite⟩

theorem valid_tagged {K J : Bits} (hK : Valid K) (hJ : Valid J) : Valid (tagged K J) := by
  refine ⟨tag_nonempty _ _ hK.nonempty, tagged_prefix _ _ hK.pref hJ.pref,
    tagged_suffix _ _ hK.suf hJ.suf,
    tagged_finite _ _ hK.pref hJ.pref hK.nonempty hK.finite hJ.finite,?_⟩
  rw [rev_tagged]
  exact tagged_finite _ _ (rev_prefix _ hK.suf) (rev_prefix _ hJ.suf)
    (hK.nonempty.image _) hK.reverseFinite hJ.reverseFinite

theorem valid_count {K J : Bits} (hK : Valid K) (hJ : Valid J) :
    rc (tagged K J)=rc K+rc J+1 :=
  tagged_count _ _ hK.pref hJ.pref hK.nonempty hJ.nonempty hK.finite hJ.finite

theorem join {s t D E : ℕ} (a : Witness s D) (b : Witness t E) :
    Witness (s+t+1) (D+E) := by
  obtain ⟨K,hK,nK,mK⟩ := a
  obtain ⟨J,hJ,nJ,mJ⟩ := b
  refine ⟨tagged K J,valid_tagged hK hJ,by rw [valid_count hK hJ,nK,nJ],?_⟩
  rw [rev_tagged,valid_count (valid_rev hK) (valid_rev hJ),mK,mJ]
  omega

theorem gap_one : Witness 7 1 := by
  obtain ⟨p,s,n,f,r,c,cr⟩ := FiniteWordResiduals.gapOne_exact
  exact ⟨_,⟨n,p,s,f,r⟩,c,cr⟩

theorem linear_base (D : ℕ) (pos : 0<D) : Witness (8*D-1) D := by
  induction D with
  | zero => omega
  | succ D ih =>
    by_cases h : 0<D
    · have step := join (ih h) gap_one
      have eq : 8*(D+1)-1=(8*D-1)+7+1 := by omega
      rwa [eq]
    · have e : D=0 := by omega
      subst D
      exact gap_one

theorem core_witness {L W : ℕ} (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) (D : ℕ)
    (gap : 9*2^W+2*(SharedReverseCardinality.good T).ncard+2 = (2*L+5*(W+1)+8)+D) :
    Witness (2*L+5*(W+1)+8) D := by
  let idx := SharedForwardMinimal.selectorIndex T card
  let B := PairCodeMachine.compiled (SharedForwardSignatures.table idx)
  let K := PairCodeMachine.lang B
  obtain ⟨f,p,s⟩ := SharedForwardMinimal.chosen_selector_binary_theorem T card last
  have revc := SharedReverseCardinality.exact_shared_reverse_count T card last
  have n : K.Nonempty := by
    have a (empty : K=∅) : rc K≤1 := by
      have e : residuals (∅ : Bits)={∅} := by
        ext U
        constructor
        · rintro ⟨w,rfl⟩
          rfl
        · rintro (rfl : U=∅)
          exact ⟨[],rfl⟩
      change (residuals K).ncard≤1
      rw [empty,e,Set.ncard_singleton]
    by_contra! h
    have bad := a h
    change rc K=2*L+5*(W+1)+8 at f
    omega
  have fn : (residuals K).Finite := Set.finite_of_ncard_ne_zero (by
    change rc K=2*L+5*(W+1)+8 at f
    change rc K ≠ 0
    omega)
  have rn : (residuals (rev K)).Finite := Set.finite_of_ncard_ne_zero (by
    change rc (rev K)=9*2^W+2*(SharedReverseCardinality.good T).ncard+2 at revc
    change rc (rev K) ≠ 0
    omega)
  exact ⟨K,⟨n,p,s,fn,rn⟩,f,revc.trans gap⟩

/-- The only input is an approximate construction above the cutoff. All
smaller positive gaps have explicit witnesses; the proof constructs the
recursive corrections rather than assuming their availability. -/
theorem exact_repair_from_approximation (C B cutoff : ℕ) (level : ℕ→ℕ)
    (baseCost : ∀ D, 0<D → D<cutoff → 8*D-1 ≤ C*level D+B)
    (step : ∀ D, 0<D → cutoff≤D →
      ∃ s E, E<D ∧ Witness s (D-E) ∧
        ((E=0 ∧ s≤C*level D+B) ∨
         (0<E ∧ s+1+C*level E ≤ C*level D))) :
    ∀ D, 0<D → ∃ s≤C*level D+B, Witness s D := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro p
    by_cases b : D<cutoff
    · exact ⟨_,baseCost D p b,linear_base D p⟩
    obtain ⟨s,E,lt,ws,hs⟩ := step D p (by omega)
    rcases hs with ⟨rfl,hc⟩|⟨hp,hc⟩
    · exact ⟨s,hc,by simpa using ws⟩
    · obtain ⟨t,ht,wt⟩ := ih E lt hp
      have e : D-E+E=D := by omega
      exact ⟨s+t+1,by omega,e ▸ join ws wt⟩

theorem witness_minima {s D : ℕ} (w : Witness s D) :
    ∃ K : Bits, Valid K ∧ isMinimum K s ∧ isMinimum (rev K) (s+D) := by
  obtain ⟨K,h,f,r⟩ := w
  have hp : 0<s := by
    rw [←f]
    exact (Set.ncard_pos h.finite).mpr ⟨K,⟨[],rfl⟩⟩
  exact ⟨K,h,residual_count_is_minimum _ _ f hp,residual_count_is_minimum _ _ r (by omega)⟩

end BifixGapRepair
#print axioms BifixGapRepair.exact_repair_from_approximation
#print axioms BifixGapRepair.core_witness
#print axioms BifixGapRepair.witness_minima
