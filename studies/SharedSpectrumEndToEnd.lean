import ReversalFormal.SharedReverseCardinality

namespace SharedSpectrumEndToEnd
open PairCodeMachine PairCodeResiduals BifixPaddingResiduals
open SharedForwardSignatures SharedForwardMinimal SharedReverseSimulation SharedReverseCardinality

def isMinimum {A : Type} (K : Set (List A)) (n : ℕ) : Prop :=
  (∀ (Q : Type) [Fintype Q] (M : machine A Q), lang M=K → n≤Fintype.card Q) ∧
  (∃ (Q : Type) (_ : Fintype Q) (M : machine A Q), lang M=K ∧ Fintype.card Q=n)

def canonical {A : Type} (K : Set (List A)) : machine A (residuals K) where
  start := ⟨K,⟨[],rfl⟩⟩
  accept R := []∈R.val
  next R a := ⟨quo [a] R.val,by
    obtain ⟨v,h⟩ := R.property
    refine ⟨v++[a],?_⟩
    ext w
    change v++[a]++w∈K ↔ [a]++w∈R.val
    rw [←h]
    change v++[a]++w∈K ↔ v++([a]++w)∈K
    rw [List.append_assoc]⟩

theorem run_canonical {A : Type} (K : Set (List A)) (R : residuals K) (u : List A) :
    (run (canonical K) R u).val = quo u R.val := by
  induction u generalizing R with
  | nil => rfl
  | cons a u ih =>
    change (run (canonical K) ((canonical K).next R a) u).val = _
    rw [ih]
    ext w
    rfl

theorem canonical_language {A : Type} (K : Set (List A)) : lang (canonical K)=K := by
  ext u
  change []∈(run (canonical K) (canonical K).start u).val ↔ u∈K
  rw [run_canonical]
  change u++[]∈K ↔ u∈K
  simp

theorem residual_count_is_minimum {A : Type} (K : Set (List A)) (n : ℕ)
    (eq : (residuals K).ncard=n) (hp : 0<n) : isMinimum K n := by
  have fin : (residuals K).Finite := Set.finite_of_ncard_ne_zero (by omega)
  letI : Fintype (residuals K) := fin.fintype
  constructor
  · intro Q _ M e
    rw [← eq,← e]
    have sub : residuals (lang M) ⊆ Set.range (rightLang M) := by
      rintro _ ⟨u,rfl⟩
      exact ⟨_,(quo_lang M u).symm⟩
    apply (Set.ncard_le_ncard sub (Set.finite_range _)).trans
    rw [← Set.image_univ]
    simpa [Nat.card_eq_fintype_card] using
      (Set.ncard_image_le (f:=rightLang M) (s:=(Set.univ : Set Q)))
  · exact ⟨residuals K,inferInstance,canonical K,canonical_language K,by
      rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,eq]⟩

theorem both_minima {L W : ℕ} (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) :
    let B := compiled (table (selectorIndex T card))
    isMinimum (lang B) (2*L+5*(W+1)+8) ∧
      isMinimum (List.reverse '' lang B) (9*2^W+2*(good T).ncard+2) ∧
      PairCodeLanguageClass.prefixFree (lang B) ∧ suffixFree (lang B) := by
  obtain ⟨f,pre,suf⟩ := chosen_selector_binary_theorem T card last
  refine ⟨residual_count_is_minimum _ _ f (by omega), ?_, pre, suf⟩
  exact residual_count_is_minimum _ _ (exact_shared_reverse_count T card last) (by omega)

end SharedSpectrumEndToEnd
#print axioms SharedSpectrumEndToEnd.both_minima
