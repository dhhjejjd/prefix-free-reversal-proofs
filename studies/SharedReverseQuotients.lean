import ReversalFormal.SharedReverseSimulation

namespace SharedReverseQuotients
open PairCodeMachine PairCodeResiduals BifixPaddingResiduals
open SharedForwardSignatures SharedForwardMinimal SharedReverseSimulation

private theorem map_swap_swap (w : List Letter) : (w.map swap).map swap=w := by
  induction w with
  | nil => rfl
  | cons a u ih => rcases a with ⟨x,y⟩; simp [swap,ih]

theorem backwards_swapped_injective {Q : Type*} (M : machine Letter Q)
    (hit : Function.Surjective (run M M.start)) :
    Function.Injective (rightLang (swapped (backwards M))) := by
  intro S U h
  apply backwards_injective M hit
  ext w
  have k := Set.ext_iff.mp h (w.map swap)
  change (swapped (backwards M)).accept (run (swapped (backwards M)) S _) ↔
    (swapped (backwards M)).accept (run (swapped (backwards M)) U _) at k
  rw [run_swapped,run_swapped,map_swap_swap] at k
  exact k

theorem swapped_reachable {Q : Type*} (M : machine Letter Q) (q : Q) :
    (∃ w, run (swapped M) M.start w=q) ↔ ∃ w, run M M.start w=q := by
  constructor
  · rintro ⟨w,h⟩
    exact ⟨w.map swap,(run_swapped M M.start w).symm ▸ h⟩
  · rintro ⟨w,h⟩
    exact ⟨w.map swap,by rw [run_swapped,map_swap_swap]; exact h⟩

def reached {Q : Type*} (M : machine Letter Q) : Set Q :=
  Set.range (run M M.start)

def sigs {Q : Type*} (M : machine Letter Q) (P : Set Q) : Set (Q×Q) :=
  {p | ∃ q∈P, ∃ b, p=signature M (q,b)}

theorem residuals_reached {Q : Type*} (M : machine Letter Q) :
    residuals (lang M) = rightLang M '' reached M := by
  ext P
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨_,⟨w,rfl⟩,(quo_lang M w).symm⟩
  · rintro ⟨_,⟨w,rfl⟩,rfl⟩
    exact ⟨w,quo_lang M w⟩

theorem pairs_reached {Q : Type*} (M : machine Letter Q) :
    pairs (lang M) = liftPair M '' sigs M (reached M) := by
  ext P
  constructor
  · rintro ⟨⟨w,b⟩,rfl⟩
    refine ⟨_,⟨_,⟨w,rfl⟩,b,rfl⟩,?_⟩
    simp [liftPair,signature,quo_lang,run]
  · rintro ⟨_,⟨_,⟨w,rfl⟩,b,rfl⟩,rfl⟩
    refine ⟨(w,b),?_⟩
    simp [liftPair,signature,quo_lang,run]

theorem binary_count_reached {Q : Type*} (M : machine Letter Q)
    (minimal : Function.Injective (rightLang M))
    (finite : (reached M).Finite)
    (dead : Q) (hd : dead∈reached M) (hd0 : rightLang M dead=∅) :
    (residuals (lang (compiled M))).ncard =
      (reached M).ncard + (sigs M (reached M) \ {(dead,dead)}).ncard := by
  rw [compiled_correct]
  have dm : (∅ : Lang)∈residuals (lang M) := by
    rw [residuals_reached]
    exact ⟨dead,hd,hd0⟩
  have fin : (residuals (lang M)).Finite := by
    rw [residuals_reached]
    exact finite.image _
  rw [PairCodeResiduals.exact_count _ dm fin,residuals_reached,
    Set.ncard_image_of_injective _ minimal]
  congr 1
  have ed : liftPair M (dead,dead)=((∅,∅) : Lang×Lang) := by simp [liftPair,hd0]
  have inj := liftPair_injective M minimal
  have eq : livePairs (lang M) = liftPair M '' (sigs M (reached M) \ {(dead,dead)}) := by
    unfold livePairs
    rw [pairs_reached]
    ext p
    constructor
    · rintro ⟨⟨q,hq,rfl⟩,notDead⟩
      refine ⟨q,⟨hq,?_⟩,rfl⟩
      rintro (e : q=(dead,dead))
      exact notDead (e ▸ ed)
    · rintro ⟨q,⟨hq,hnd⟩,rfl⟩
      exact ⟨⟨q,hq,rfl⟩,fun e => hnd (inj (e.trans ed.symm))⟩
  rw [eq,Set.ncard_image_of_injective _ inj]

variable {L W : ℕ}

noncomputable def reverseTable (T : Finset (Fin (L+1))) (card : T.card=W+1) :=
  swapped (backwards (table (selectorIndex T card)))

theorem reached_phase (T : Finset (Fin (L+1))) (card : T.card=W+1) (last : Fin.last L∈T) :
    reached (reverseTable T card) = {P | phase T P} := by
  ext P
  change (∃ u, run (swapped (backwards (table (selectorIndex T card)))) _ u=P) ↔ phase T P
  exact (swapped_reachable _ _).trans (exact_phases T card last P)

/-- Exact binary quotient count in terms of the phase set and its paired
successor signatures; both sets are computed from the actual table. -/
theorem exact_binary_phase_count (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) :
    let B := compiled (table (selectorIndex T card))
    (residuals (List.reverse '' lang B)).ncard =
       ({P : Set (State L W) | phase T P}).ncard +
       (sigs (reverseTable T card) {P | phase T P} \ {(∅,∅)}).ncard := by
  let idx := selectorIndex T card
  let R := reverseTable T card
  change (residuals (List.reverse '' lang (compiled (table idx)))).ncard = _
  rw [← reversal_binary_language]
  change (residuals (lang (compiled R))).ncard = _
  have hr := reached_phase T card last
  have hd : (∅ : Set (State L W))∈reached R := by
    rw [hr]
    exact Or.inr (Or.inr (Or.inl rfl))
  have hdead : rightLang R ∅ = ∅ := by
    have empty_run (u : List Letter) : run R ∅ u=∅ := by
      induction u with
      | nil => rfl
      | cons a u ih => exact ih
    ext u
    change (table idx).start∈run R ∅ u ↔ u∈(∅ : Lang)
    rw [empty_run]
    rfl
  have acc := accessible idx (selectorIndex_hit T card)
  have injective := backwards_swapped_injective (table idx) acc
  rw [binary_count_reached R injective (Set.toFinite _) ∅ hd hdead,hr]


open SharedRollingMask SharedUnaryTail

def finish (S : Finset ℕ) : Set (State L W) :=
  if 0∈S then {.start} else ∅

def tailPlacement (T : Finset (Fin (L+1))) (S : Finset ℕ) : Prop :=
  ∃ j, SharedSelectorSupports.placed (support T) S j

def sigPhase (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (p : Set (State L W) × Set (State L W)) : Prop :=
  p=(∅,∅) ∨ p=(∅,data (blank W)) ∨
  (∃ M, p=(data (shift M false),∅)) ∨
  (∃ M, p=(data (shift M true),query M)) ∨
  (∃ M, p=(query (advance M),unary (select (selectorIndex T card) M))) ∨
  ∃ S, tailPlacement T S ∧ p=(unary (strip S 1),finish S)

theorem sig_cases (T : Finset (Fin (L+1))) (card : T.card=W+1) (q : Set (State L W))
    (b : Bool) (h : phase T q) :
    sigPhase T card (signature (reverseTable T card) (q,b)) := by
  let idx := selectorIndex T card
  have showDef : signature (reverseTable T card) (q,b) =
      (pre idx (false,b) q,pre idx (true,b) q) := rfl
  rw [showDef]
  rcases h with rfl|rfl|rfl|⟨M,rfl⟩|⟨M,rfl⟩|⟨S,j,hS,rfl⟩
  · cases b <;> simp [pre_final, sigPhase]
  · simp [pre_start,sigPhase]
  · exact Or.inl rfl
  · cases b <;> simp only [pre_data,Bool.false_eq_true,if_false,if_true]
    · exact Or.inr (Or.inr (Or.inl ⟨M,rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M,rfl⟩)))
  · cases b <;> simp only [pre_query,Bool.false_eq_true,if_false,if_true]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M,rfl⟩))))
    · exact Or.inl rfl
  · have bound : ∀ i∈S, i≤L := fun i hi => by
      have := support_bound T _ (hS _ hi)
      omega
    cases b <;> simp only [pre_unary _ _ _ _ bound,Bool.false_eq_true,if_false,if_true]
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨S,⟨j,hS⟩,rfl⟩))))

theorem exact_signatures (T : Finset (Fin (L+1))) (card : T.card=W+1) :
    sigs (reverseTable T card) {q | phase T q} = {p | sigPhase T card p} := by
  let idx := selectorIndex T card
  ext p
  constructor
  · rintro ⟨q,hq,b,rfl⟩
    exact sig_cases T card q b hq
  · intro H
    change sigPhase T card p at H
    rcases H with rfl|rfl|⟨M,rfl⟩|⟨M,rfl⟩|⟨M,rfl⟩|⟨S,⟨j,hS⟩,rfl⟩
    · exact ⟨∅,Or.inr (Or.inr (Or.inl rfl)),false,rfl⟩
    · refine ⟨{.final},Or.inl rfl,true,?_⟩
      change _ = (pre idx (false,true) {.final},pre idx (true,true) {.final})
      simp [pre_final]
    · refine ⟨data M,Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))),false,?_⟩
      change _ = (pre idx (false,false) (data M),pre idx (true,false) (data M))
      simp [pre_data]
    · refine ⟨data M,Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))),true,?_⟩
      change _ = (pre idx (false,true) (data M),pre idx (true,true) (data M))
      simp [pre_data]
    · refine ⟨query M,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)))),false,?_⟩
      change _ = (pre idx (false,false) (query M),pre idx (true,false) (query M))
      simp [pre_query,idx]
    · have bound : ∀ i∈S, i≤L := fun i hi => by
        have := support_bound T _ (hS _ hi)
        omega
      refine ⟨unary S,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,j,hS,rfl⟩)))),true,?_⟩
      change _ = (pre idx (false,true) (unary S),pre idx (true,true) (unary S))
      simp [pre_unary _ _ _ _ bound,finish]

theorem exact_binary_signatures (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) :
    let B := compiled (table (selectorIndex T card))
    (residuals (List.reverse '' lang B)).ncard =
      ({P : Set (State L W) | phase T P}).ncard +
      ({p : Set (State L W) × Set (State L W) | sigPhase T card p} \ {(∅,∅)}).ncard := by
  simpa only [exact_signatures] using exact_binary_phase_count T card last

end SharedReverseQuotients
#print axioms SharedReverseQuotients.exact_binary_signatures
