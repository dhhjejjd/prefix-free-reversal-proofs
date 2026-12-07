import ReversalFormal.BaseSemantics
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi

namespace ReversalFormal

section UniversalNormalForm
variable {Q : Type u} (D : DFA Q)

structure PrefixNormalForm where
  acceptState : Q
  sink : Q
  different : acceptState ≠ sink
  uniqueFinal : ∀ q, D.final q = true ↔ q = acceptState
  afterFinal : ∀ a, D.step acceptState a = sink
  sinkLoop : ∀ a, D.step sink a = sink

theorem final_no_continuation (acc : accessible D) (pf : prefixFree (accepts D))
    (q : Q) (hq : D.final q=true) (w : Word) (hw : w≠[]) :
    rightLang D q w = false := by
  obtain ⟨v,hv⟩ := acc q
  change D.final (run D q w) = false
  cases h : D.final (run D q w) with
  | false => rfl
  | true =>
    have hv' : accepts D v = true := by simpa [accepts,hv] using hq
    have hvw : accepts D (v++w) = true := by simpa [accepts,run_append,hv] using h
    exact (hw (pf v w hv' hvw)).elim

/-- Normal form for any accessible, separated complete binary DFA recognizing a
nonempty prefix-free language. Handles the singleton language of the empty word
as well, without assuming that the initial state lies in the core. -/
noncomputable def prefixNormalForm (acc : accessible D) (sep : separation D)
    (pf : prefixFree (accepts D)) (nonemptyLang : ∃ w, accepts D w = true) :
    PrefixNormalForm D := by
  let f := run D D.start (Classical.choose nonemptyLang)
  have hf : D.final f = true := Classical.choose_spec nonemptyLang
  let z := D.step f false
  have sinkRejects (w : Word) : rightLang D z w = false :=
    final_no_continuation D acc pf f hf (false::w) (by simp)
  refine ⟨f,z,?_,?_,?_,?_⟩
  · intro e
    have h := sinkRejects []
    change D.final z = false at h
    rw [←e,hf] at h
    contradiction
  · intro q
    constructor
    · intro hq
      apply sep
      intro w
      cases w with
      | nil => exact hq.trans hf.symm
      | cons a w =>
        exact (final_no_continuation D acc pf q hq (a::w) (by simp)).trans
          (final_no_continuation D acc pf f hf (a::w) (by simp)).symm
    · rintro rfl
      exact hf
  · intro a
    apply sep
    intro w
    exact (final_no_continuation D acc pf f hf (a::w) (by simp)).trans (sinkRejects w).symm
  · intro a
    apply sep
    intro w
    exact (sinkRejects (a::w)).trans (sinkRejects w).symm

theorem PrefixNormalForm.run_sink (F : PrefixNormalForm D) (w : Word) : run D F.sink w = F.sink := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [run_cons,F.sinkLoop,ih]

theorem PrefixNormalForm.reverse_core (F : PrefixNormalForm D) (w : Word) (hn : w ≠ []) :
    play D D.final w F.acceptState = false ∧ play D D.final w F.sink = false := by
  have hz : D.final F.sink = false := by
    cases h : D.final F.sink with
    | false => rfl
    | true => exact (F.different ((F.uniqueFinal _).1 h).symm).elim
  rw [play_spec,play_spec,F.run_sink]
  have hr : w.reverse ≠ [] := by simpa using hn
  cases e : w.reverse with
  | nil => exact (hr e).elim
  | cons a v => rw [run_cons,F.afterFinal,F.run_sink]; exact ⟨hz,hz⟩


def PrefixNormalForm.CoreState (F : PrefixNormalForm D) :=
  {x : Q // x ≠ F.acceptState ∧ x ≠ F.sink}

noncomputable instance (F : PrefixNormalForm D) [Fintype Q] : Fintype (F.CoreState D) := by
  classical
  unfold PrefixNormalForm.CoreState
  infer_instance

noncomputable def PrefixNormalForm.coreSplit (F : PrefixNormalForm D) :
    Q ≃ Unit ⊕ (Unit ⊕ F.CoreState D) := by
  classical
  refine ⟨fun x => if h : x=F.acceptState then .inl () else
      if h' : x=F.sink then .inr (.inl ()) else .inr (.inr ⟨x,h,h'⟩),
    fun z => match z with
      | .inl _ => F.acceptState
      | .inr (.inl _) => F.sink
      | .inr (.inr x) => x.val, ?_, ?_⟩
  · intro x
    by_cases f : x=F.acceptState
    · simp [f]
    · by_cases t : x=F.sink <;> simp [f,t,F.different.symm]
  · rintro (⟨⟩|⟨⟩|x)
    · simp
    · simp [F.different.symm]
    · rcases x with ⟨x,hx⟩; simp [hx.1,hx.2]

theorem PrefixNormalForm.card_core (F : PrefixNormalForm D) [Fintype Q] :
    Nat.card (F.CoreState D) = Nat.card Q - 2 := by
  rw [Nat.card_congr (F.coreSplit D),Nat.card_sum,Nat.card_sum]
  simp
  omega

noncomputable def PrefixNormalForm.code (F : PrefixNormalForm D) (X : Reached D) :
    Unit ⊕ (F.CoreState D → Bool) := by
  classical
  exact if X.val=D.final then .inl () else .inr (fun q => X.val q.val)

theorem PrefixNormalForm.code_injective (F : PrefixNormalForm D) :
    Function.Injective (F.code D) := by
  classical
  have zero (X : Reached D) (hx : X.val ≠ D.final) :
      X.val F.acceptState = false ∧ X.val F.sink = false := by
    obtain ⟨w,hw⟩ := X.2
    rw [←hw] at hx ⊢
    exact F.reverse_core D w (fun h => by subst w; exact hx rfl)
  intro X Y h
  by_cases hx : X.val=D.final <;> by_cases hy : Y.val=D.final
  · exact Subtype.ext (hx.trans hy.symm)
  · simp [PrefixNormalForm.code,hx,hy] at h
  · simp [PrefixNormalForm.code,hx,hy] at h
  · have eq : (fun q : F.CoreState D => X.val q.val) = fun q => Y.val q.val := by
      simpa [PrefixNormalForm.code,hx,hy] using h
    apply Subtype.ext
    funext q
    by_cases f : q=F.acceptState
    · exact f.symm ▸ (zero X hx).1.trans (zero Y hy).1.symm
    by_cases t : q=F.sink
    · exact t.symm ▸ (zero X hx).2.trans (zero Y hy).2.symm
    exact congrFun eq ⟨q,f,t⟩

theorem prefix_reverse_card_upper {S : Type} (D : DFA S) [Fintype S] (acc : accessible D) (sep : separation D)
    (pf : prefixFree (accepts D)) (nonemptyLang : ∃ w, accepts D w = true) :
    Nat.card (Residuals (reverseLang (accepts D))) ≤ 1 + 2 ^ (Nat.card S - 2) := by
  classical
  let F := prefixNormalForm D acc sep pf nonemptyLang
  letI : Fintype (Unit ⊕ (F.CoreState D → Bool)) := inferInstance
  let e := reversedEquiv D acc
  rw [←Nat.card_congr (Equiv.mk e.toFun e.invFun e.left_inv e.right_inv)]
  calc
    _ ≤ Nat.card (Unit ⊕ (F.CoreState D → Bool)) :=
      Nat.card_le_card_of_injective (F.code D) (F.code_injective D)
    _ = _ := by rw [Nat.card_sum,Nat.card_fun,F.card_core D]; simp

end UniversalNormalForm
end ReversalFormal
