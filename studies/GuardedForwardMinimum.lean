import ReversalFormal.GuardedReversePhases
import ReversalFormal.SharedSpectrumEndToEnd

namespace GuardedForwardMinimum
open PairCodeMachine GuardedSelectorMachine GuardedReversePhases
open SharedReverseSimulation (backwards backwards_run Mask blank support)
open SharedForwardMinimal (selectorIndex selectorIndex_hit)
open SharedRollingMask
open PairCodeResiduals (residuals)
open SharedSpectrumEndToEnd

variable {L W : ℕ}

def pin (i : Fin (W+1)) : Mask W := fun j => decide (j=i)

theorem query_pin (i : Fin (W+1)) : query (L:=L) (pin i)={.addr i} := by
  ext q
  cases q <;> simp [query,pin]

theorem data_blank : data (L:=L) (blank W)={.tail} := by
  ext q
  cases q <;> simp [data,blank]

theorem half_blank : halfData (L:=L) (shift (blank W) false)={.tailHalf} := by
  have e : shift (blank W) false=blank W := by
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> simp [shift,blank]
  rw [e]
  ext q
  cases q <;> simp [halfData,blank]

theorem read_test (i : Fin (W+1)) :
    data (L:=L) (pin i) \ data (blank W) = {.read i} := by
  ext q
  cases q <;> simp [data,pin,blank]

theorem half_shift_test (j : Fin W) :
    halfData (L:=L) (shift (pin j.castSucc) false) \
       halfData (shift (blank W) false) = {.half j.succ} := by
  rw [half_blank]
  ext q
  cases q with
  | half i =>
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [halfData,shift,pin]
      intro h
      have e := congrArg (fun i : Fin (W+1) => i.val) h
      simp at e
    · simp [halfData,shift,pin]
  | _ => simp [halfData]

theorem half_zero_test :
    halfOne (L:=L) (blank W) \ halfData (shift (blank W) false) = {.half 0} := by
  rw [half_blank]
  ext q
  cases q with
  | half i =>
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [halfOne,halfData,shift,blank]
  | _ => simp [halfOne,halfData,blank]

theorem mid_test (i : Fin (W+1)) :
    halfOne (L:=L) (pin i) \ (halfOne (blank W) ∪ halfData (shift (pin i) false)) = {.mid i} := by
  ext q
  cases q with
  | half j =>
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [halfOne,halfData,shift,pin,blank]
  | _ => simp [halfOne,halfData,pin,blank]

theorem unary_zero : unary (L:=L) (W:=W) {0}={.guard 4} := by
  ext q
  cases q with
  | guard j =>
    simp only [unary,Set.mem_setOf_eq,Finset.mem_singleton,Set.mem_singleton_iff,
      State.guard.injEq,and_true]
    exact ⟨fun h => Fin.ext h,fun h => by rw [h]; rfl⟩
  | _ => simp [unary]

theorem unary_sel (i : Fin (L+1)) :
    unary (W:=W) {i.val+1}={.sel i} := by
  ext q
  cases q <;> simp [unary,Fin.val_inj]

theorem reaches_unary_singleton (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) (n : ℕ) (hn : n≤L+1) :
    Reach (selectorIndex T card) (unary {n}) := by
  refine every_tail T card _ ⟨L+1-n,?_⟩
  intro z hz
  obtain rfl := Finset.mem_singleton.mp hz
  rw [Nat.add_comm,Nat.sub_add_cancel hn,mem_plusOne]
  exact Finset.mem_image.mpr ⟨Fin.last L,last,rfl⟩

theorem reaches_guard (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) (i : Fin 5) :
    Reach (selectorIndex T card) {.guard i} := by
  by_cases h : i.val<4
  · exact every_stop T card last ⟨i.val,h⟩
  · have e : i=4 := Fin.ext (by have := i.isLt; omega)
    rw [e,← unary_zero]
    exact reaches_unary_singleton T card last 0 (by omega)

theorem reaches_sel (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) (i : Fin (L+1)) :
    Reach (selectorIndex T card) {.sel i} := by
  rw [← unary_sel]
  exact reaches_unary_singleton T card last _ i.isLt

/-- Each nondead state is isolated by a Boolean combination of reachable
inverse images. This proves forward distinguishability without comparing
forward regular expressions or assuming reverse states are minimal. -/
theorem separate_by_tests (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) (q r : State L W) (live : q≠.dead)
    (same : ∀ P : Pool L W, Reach (selectorIndex T card) P → (q∈P ↔ r∈P)) :
    q=r := by
  let idx := selectorIndex T card
  have singleton (h : Reach idx {q}) : q=r :=
    ((Set.mem_singleton_iff).mp ((same _ h).mp rfl)).symm
  have diff (S U : Pool L W) (hs : Reach idx S) (hu : Reach idx U) (e : S\U={q}) : q=r := by
    have H := and_congr (same S hs) (not_congr (same U hu))
    change q∈S\U ↔ r∈S\U at H
    rw [e] at H
    exact ((Set.mem_singleton_iff).mp (H.mp rfl)).symm
  cases q with
  | dead => exact (live rfl).elim
  | guard i => exact singleton (reaches_guard T card last i)
  | sel i => exact singleton (reaches_sel T card last i)
  | addr i => exact singleton (by rw [←query_pin]; exact every_query idx _)
  | read i => exact diff _ _ (every_data idx _) (every_data idx _) (read_test i)
  | half i =>
    cases i using Fin.cases with
    | zero =>
      exact diff _ _ (every_half idx (blank W) true) (every_half idx (blank W) false) half_zero_test
    | succ j =>
      exact diff _ _ (every_half idx (pin j.castSucc) false) (every_half idx (blank W) false) (half_shift_test j)
  | mid i =>
    have a := same _ (every_half idx (pin i) true)
    have b := same _ (every_half idx (blank W) true)
    have c := same _ (every_half idx (pin i) false)
    have D := and_congr a (not_congr (or_congr b c))
    change .mid i ∈ halfOne (pin i) \ (halfOne (blank W) ∪ halfData (shift (pin i) false)) ↔
      r∈halfOne (pin i) \ (halfOne (blank W) ∪ halfData (shift (pin i) false)) at D
    rw [mid_test] at D
    exact ((Set.mem_singleton_iff).mp (D.mp rfl)).symm
  | tail => exact singleton (by rw [←data_blank]; exact every_data idx _)
  | tailHalf => exact singleton (by rw [←half_blank]; exact every_half idx _ false)
  | final => exact singleton ⟨_,boot_run idx 0⟩
  | endOne => exact singleton ⟨_,boot_run idx 1⟩
  | endTwo => exact singleton ⟨_,boot_run idx 2⟩

theorem guarded_minimal (T : Finset (Fin (L+1))) (card : T.card=W+1) (last : Fin.last L∈T) :
    Function.Injective (rightLang (table (selectorIndex T card))) := by
  let idx := selectorIndex T card
  intro q r eq
  have H (P : Pool L W) (h : Reach idx P) : q∈P ↔ r∈P := by
    obtain ⟨u,rfl⟩ := h
    rw [backwards_run,backwards_run]
    have E := Set.ext_iff.mp eq u.reverse
    exact E
  by_cases hq : q=.dead
  · by_cases hr : r=.dead
    · exact hq.trans hr.symm
    · exact (separate_by_tests T card last r q hr (fun P h => (H P h).symm)).symm
  · exact separate_by_tests T card last q r hq H

/-- The original guarded binary DFA has exactly the displayed number
of states and no equivalent complete DFA has fewer. -/
theorem guarded_forward_exact (T : Finset (Fin (L+1))) (card : T.card=W+1) (last : Fin.last L∈T) :
    (residuals (lang (table (selectorIndex T card)))).ncard = L+4*(W+1)+12 := by
  let idx := selectorIndex T card
  let M := table idx
  have acc := GuardedSelectorMachine.accessible idx (selectorIndex_hit T card)
  have eq : residuals (lang M) = Set.range (rightLang M) := by
    ext R
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,(quo_lang M u).symm⟩
    · rintro ⟨q,rfl⟩
      obtain ⟨u,rfl⟩ := acc q
      exact ⟨u,quo_lang M u⟩
  change (residuals (lang M)).ncard=_
  rw [eq,Set.ncard_range_of_injective (guarded_minimal T card last),Nat.card_eq_fintype_card,GuardedMarker.table_card]

theorem guarded_forward_minimum (T : Finset (Fin (L+1))) (card : T.card=W+1) (last : Fin.last L∈T) :
    let K := lang (table (selectorIndex T card))
    isMinimum K (L+4*(W+1)+12) ∧ PairCodeLanguageClass.prefixFree K ∧
      BifixPaddingResiduals.suffixFree K :=
  ⟨residual_count_is_minimum _ _ (guarded_forward_exact T card last) (by omega),
    guard_prefixFree _,GuardedMarker.guarded_suffixFree _⟩

end GuardedForwardMinimum
#print axioms GuardedForwardMinimum.guarded_forward_minimum
