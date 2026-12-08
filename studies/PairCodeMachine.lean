import ReversalFormal.PairCodeResiduals

namespace PairCodeMachine

open BifixPaddingResiduals PairCodeResiduals

structure machine (A Q : Type*) where
  start : Q
  accept : Q → Prop
  next : Q → A → Q

def run {A Q : Type*} (M : machine A Q) : Q → List A → Q
  | q, [] => q
  | q, a::w => run M (M.next q a) w

def rightLang {A Q : Type*} (M : machine A Q) (q : Q) : Set (List A) :=
  {w | M.accept (run M q w)}

def lang {A Q : Type*} (M : machine A Q) : Set (List A) := rightLang M M.start

@[simp] theorem run_append {A Q : Type*} (M : machine A Q) (q : Q) (v w : List A) :
    run M q (v++w) = run M (run M q v) w := by
  induction v generalizing q with
  | nil => rfl
  | cons a v ih => exact ih _

theorem quo_lang {A Q : Type*} (M : machine A Q) (w : List A) :
    quo w (lang M) = rightLang M (run M M.start w) := by
  ext x
  change M.accept (run M M.start (w++x)) ↔ M.accept (run M (run M M.start w) x)
  rw [run_append]

def compiled {Q : Type*} (M : machine Letter Q) : machine Bool (Q ⊕ (Q × Bool)) where
  start := .inl M.start
  accept q := match q with
    | .inl q => M.accept q
    | .inr _ => False
  next q b := match q with
    | .inl q => .inr (q,b)
    | .inr (q,a) => .inl (M.next q (a,b))

theorem run_compiled {Q : Type*} (M : machine Letter Q) (q : Q) (w : List Letter) :
    run (compiled M) (.inl q) (enc w) = .inl (run M q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    rcases a with ⟨x,y⟩
    exact ih _

/-- The actual binary transition table accepts exactly the fixed two-bit
encoding, and rejects incomplete codes. -/
theorem compiled_correct {Q : Type*} (M : machine Letter Q) :
    lang (compiled M) = code (lang M) := by
  ext z
  rcases bit_prefix_form z with ⟨w,rfl⟩ | ⟨w,b,rfl⟩
  · constructor
    · intro h
      refine ⟨w,?_,rfl⟩
      change M.accept (run M M.start w)
      change (compiled M).accept (run (compiled M) (.inl M.start) (enc w)) at h
      rw [run_compiled] at h
      exact h
    · rintro ⟨v,hv,h⟩
      have e := enc_inj h
      subst v
      change (compiled M).accept (run (compiled M) (.inl M.start) (enc w))
      rw [run_compiled]
      exact hv
  · constructor
    · intro h
      change (compiled M).accept (run (compiled M) (.inl M.start) (enc w++[b])) at h
      rw [run_append,run_compiled] at h
      exact h.elim
    · rintro ⟨v,_,e⟩
      have E := congrArg List.length e
      simp only [enc_length,List.length_append,List.length_cons,List.length_nil] at E
      omega

def signature {Q : Type*} (M : machine Letter Q) (p : Q×Bool) : Q×Q :=
  (M.next p.1 (p.2,false), M.next p.1 (p.2,true))

def liftPair {Q : Type*} (M : machine Letter Q) (p : Q×Q) : Lang×Lang :=
  (rightLang M p.1,rightLang M p.2)

theorem residuals_range {Q : Type*} (M : machine Letter Q)
    (accessible : Function.Surjective (run M M.start)) :
    residuals (lang M) = Set.range (rightLang M) := by
  ext L
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨run M M.start w,(quo_lang M w).symm⟩
  · rintro ⟨q,rfl⟩
    obtain ⟨w,rfl⟩ := accessible q
    exact ⟨w,quo_lang M w⟩

theorem signatures_range {Q : Type*} (M : machine Letter Q)
    (accessible : Function.Surjective (run M M.start)) :
    pairs (lang M) = liftPair M '' Set.range (signature M) := by
  ext P
  constructor
  · rintro ⟨⟨w,b⟩,rfl⟩
    refine ⟨signature M (run M M.start w,b), ⟨_,rfl⟩, ?_⟩
    change (rightLang M (M.next (run M M.start w) (b,false)), rightLang M (M.next (run M M.start w) (b,true))) =
      (quo (w++[(b,false)]) (lang M),quo (w++[(b,true)]) (lang M))
    simp [quo_lang,run]
  · rintro ⟨_,⟨⟨q,b⟩,rfl⟩,rfl⟩
    obtain ⟨w,rfl⟩ := accessible q
    refine ⟨(w,b),?_⟩
    change (quo (w++[(b,false)]) (lang M),quo (w++[(b,true)]) (lang M)) =
      (rightLang M (M.next (run M M.start w) (b,false)), rightLang M (M.next (run M M.start w) (b,true)))
    simp [quo_lang,run]

theorem liftPair_injective {Q : Type*} (M : machine Letter Q)
    (minimal : Function.Injective (rightLang M)) : Function.Injective (liftPair M) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  exact Prod.ext (minimal (congrArg Prod.fst h)) (minimal (congrArg Prod.snd h))

/-- Exact state count from the original accessible minimal transition table.
The signature set identifies collisions between different first bits. -/
theorem from_transition_count {Q : Type*} [Fintype Q] (M : machine Letter Q)
    (accessible : Function.Surjective (run M M.start))
    (minimal : Function.Injective (rightLang M))
    (dead : Q) (hdead : rightLang M dead=∅) :
    (residuals (lang (compiled M))).ncard =
      Fintype.card Q+((Set.range (signature M)) \ {(dead,dead)}).ncard := by
  rw [compiled_correct]
  have ranges := residuals_range M accessible
  have deadMem : (∅ : Lang) ∈ residuals (lang M) := by
    rw [ranges,←hdead]
    exact ⟨dead,rfl⟩
  have fin : (residuals (lang M)).Finite := by rw [ranges]; exact Set.finite_range _
  rw [PairCodeResiduals.exact_count (lang M) deadMem fin, ranges]
  have A : (Set.range (rightLang M)).ncard=Fintype.card Q := by
    rw [← Set.image_univ,Set.ncard_image_of_injective _ minimal,Set.ncard_univ,Nat.card_eq_fintype_card]
  rw [A]
  congr 1
  have f : livePairs (lang M) =
      liftPair M '' ((Set.range (signature M)) \ {(dead,dead)}) := by
    unfold livePairs
    rw [signatures_range M accessible]
    have ed : liftPair M (dead,dead) = ((∅,∅) : Lang×Lang) := by simp [liftPair,hdead]
    ext z
    constructor
    · rintro ⟨⟨p,hp,rfl⟩,hn⟩
      refine ⟨p,⟨hp,?_⟩,rfl⟩
      intro h
      have eq : p=(dead,dead) := h
      exact hn (by rw [eq,ed]; rfl)
    · rintro ⟨p,⟨hp,hn⟩,rfl⟩
      refine ⟨⟨p,hp,rfl⟩,?_⟩
      intro h
      have eq : liftPair M p=((∅,∅) : Lang×Lang) := h
      exact hn ((liftPair_injective M minimal) (eq.trans ed.symm))
  rw [f,Set.ncard_image_of_injective _ (liftPair_injective M minimal)]

end PairCodeMachine
#print axioms PairCodeMachine.compiled_correct
#print axioms PairCodeMachine.from_transition_count
