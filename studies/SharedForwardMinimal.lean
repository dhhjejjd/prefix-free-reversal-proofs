import ReversalFormal.SharedForwardSignatures
import ReversalFormal.PairCodeLanguageClass
import Mathlib.Data.Finset.Sort

namespace SharedForwardMinimal
open SharedForwardSignatures PairCodeMachine PairCodeResiduals

variable {L W : ℕ}
abbrev A : Letter := (false,false)
abbrev B : Letter := (false,true)
abbrev D : Letter := (true,false)
abbrev H : Letter := (true,true)

private theorem run_dead (idx : Fin (L+1) → Option (Fin (W+1))) (u : List Letter) :
    run (table idx) .dead u = .dead := by
  induction u with
  | nil => rfl
  | cons a u ih => exact ih

private theorem addr_run (idx : Fin (L+1) → Option (Fin (W+1)))
    (i : Fin (W+1)) (k : ℕ) (h : i.val+k ≤ W) :
    run (table idx) (.addr i) (List.replicate k A) =
      .addr ⟨i.val+k,by omega⟩ := by
  induction k generalizing i with
  | zero => simp [run]
  | succ k ih =>
    have e : i.val < W := by omega
    rw [List.replicate_succ]
    change run (table idx) ((table idx).next (.addr i) A) (List.replicate k A) = _
    have N : (table idx).next (.addr i) A =
        .addr (Fin.succ ⟨i.val,e⟩) := by simp [table,e]
    rw [N,ih _ (by simp; omega)]
    congr 1
    apply Fin.ext
    simp
    omega

private theorem addr_over (idx : Fin (L+1) → Option (Fin (W+1)))
    (i : Fin (W+1)) (k : ℕ) (h : W < i.val+k) :
    run (table idx) (.addr i) (List.replicate k A) = .dead := by
  induction k generalizing i with
  | zero => have e:=i.isLt; omega
  | succ k ih =>
    rw [List.replicate_succ]
    change run (table idx) ((table idx).next (.addr i) A) (List.replicate k A) = _
    by_cases e : i.val < W
    · have N : (table idx).next (.addr i) A =
          .addr (Fin.succ ⟨i.val,e⟩) := by simp [table,e]
      rw [N,ih _ (by simp; omega)]
    · have N : (table idx).next (.addr i) A = .dead := by simp [table,e]
      rw [N,run_dead]

private theorem sel_over (idx : Fin (L+1) → Option (Fin (W+1)))
    (i : Fin (L+1)) (k : ℕ) (h : L < i.val+k) :
    run (table idx) (.selector i) (List.replicate k B) = .dead := by
  induction k generalizing i with
  | zero => have e:=i.isLt; omega
  | succ k ih =>
    rw [List.replicate_succ]
    change run (table idx) ((table idx).next (.selector i) B) (List.replicate k B) = _
    by_cases e : i.val < L
    · have N : (table idx).next (.selector i) B =
          .selector (Fin.succ ⟨i.val,e⟩) := by simp [table,e]
      rw [N,ih _ (by simp; omega)]
    · have N : (table idx).next (.selector i) B = .dead := by simp [table,e]
      rw [N,run_dead]

private def finish (i : Fin (W+1)) : List Letter :=
  List.replicate i.val A++[B,H]

private theorem read_finish (idx : Fin (L+1) → Option (Fin (W+1))) (i : Fin (W+1)) :
    finish i∈rightLang (table idx) (.read i) := by
  generalize E : i.val = n
  induction n generalizing i with
  | zero =>
    have eq : i=0 := Fin.ext E
    subst i
    rfl
  | succ n ih =>
    have jlt : n<W := by have v:=i.isLt; omega
    let j : Fin W := ⟨n,jlt⟩
    have eq : j.succ=i := Fin.ext (by simpa [j] using E.symm)
    subst i
    change run (table idx) (.read j.succ) (finish j.succ) = .final
    change run (table idx) (.read j.succ) (A::(List.replicate j.val A++[B,H])) = .final
    change run (table idx) ((table idx).next (.read j.succ) A)
      (List.replicate j.val A++[B,H]) = .final
    have N : (table idx).next (.read j.succ) A=.read j.castSucc := by simp [table]
    rw [N]
    exact ih j.castSucc rfl

private theorem address_witness (idx : Fin (L+1) → Option (Fin (W+1)))
    (i : Fin (W+1)) :
    List.replicate (W-i.val) A++[H]++finish (Fin.last W) ∈
      rightLang (table idx) (.addr i) := by
  change run (table idx) (.addr i)
      (List.replicate (W-i.val) A++[H]++finish (Fin.last W)) = .final
  have z := addr_run idx i (W-i.val) (by have v:=i.isLt; omega)
  have eq : run (table idx) (.addr i) (List.replicate (W-i.val) A)
      = .addr (Fin.last W) := by
    rw [z]
    congr 1
    apply Fin.ext
    simp
    have e:=i.isLt
    omega
  rw [run_append,run_append,eq]
  exact read_finish idx (Fin.last W)

private theorem selector_witness (idx : Fin (L+1)→Option (Fin (W+1)))
    (j : Fin (W+1)) (last_hit : idx (Fin.last L)=some j) (i : Fin (L+1)) :
    List.replicate (L-i.val) B++[D,H]++finish j ∈
      rightLang (table idx) (.selector i) := by
  change run (table idx) (.selector i)
      (List.replicate (L-i.val) B++[D,H]++finish j) = .final
  have z := selector_run idx i (L-i.val) (by have v:=i.isLt; omega)
  have eq : run (table idx) (.selector i) (List.replicate (L-i.val) B)
      = .selector (Fin.last L) := by
    rw [z]
    congr 1
    apply Fin.ext
    simp
    have e:=i.isLt
    omega
  rw [run_append,run_append,eq]
  have N : run (table idx) (.selector (Fin.last L)) [D,H] = .read j := by
    simp [run,table,last_hit]
  rw [N]
  exact read_finish idx j

private theorem accepting_nonempty (idx : Fin (L+1)→Option (Fin (W+1)))
    (j : Fin (W+1)) (last_hit : idx (Fin.last L)=some j) (q : State L W)
    (h : q ≠ .dead) : (rightLang (table idx) q).Nonempty := by
  cases q with
  | dead => exact (h rfl).elim
  | final => exact ⟨[],rfl⟩
  | tail => exact ⟨[H],rfl⟩
  | read i => exact ⟨_,read_finish idx i⟩
  | addr i => exact ⟨_,address_witness idx i⟩
  | selector i => exact ⟨_,selector_witness idx j last_hit i⟩
  | start =>
    have z := selector_witness idx j last_hit 0
    exact ⟨H::_,z⟩

private def hashCap : State L W → ℕ
  | .start => 3
  | .selector _ | .addr _ => 2
  | .read _ | .tail => 1
  | _ => 0

private def delimCap : State L W → ℕ
  | .start | .selector _ => 1
  | _ => 0

private def need : State L W → ℕ
  | .read i => i.val+2
  | .tail => 1
  | _ => 0

private def tally (a : Letter) : List Letter→ℕ
  | [] => 0
  | b::w => (if b=a then 1 else 0)+tally a w

private theorem edge_caps (idx : Fin (L+1)→Option (Fin (W+1)))
    (q : State L W) (a : Letter) (hd : (table idx).next q a ≠ .dead) :
    hashCap q = hashCap ((table idx).next q a) + (if a=H then 1 else 0) ∧
    delimCap q = delimCap ((table idx).next q a) + (if a=D then 1 else 0) ∧
    need q ≤ need ((table idx).next q a)+1 := by
  rcases a with ⟨x,y⟩
  cases q with
  | selector i =>
    cases e : idx i <;> by_cases h : i.val < L <;> cases x <;> cases y <;>
      simp [table,e,h,hashCap,delimCap,need,H,D] at *
  | addr i =>
    by_cases h : i.val < W <;> cases x <;> cases y <;>
      simp [table,h,hashCap,delimCap,need,H,D] at *
  | read i =>
    revert hd
    refine Fin.cases ?_ (fun j => ?_) i
    all_goals cases x <;> cases y <;> simp [table,hashCap,delimCap,need,H,D]
  | start => cases x <;> cases y <;> simp [table,hashCap,delimCap,need,H,D] at *
  | tail => cases x <;> cases y <;> simp [table,hashCap,delimCap,need,H,D] at *
  | final => cases x <;> cases y <;> simp [table,hashCap,delimCap,need,H,D] at *
  | dead => cases x <;> cases y <;> simp [table,hashCap,delimCap,need,H,D] at *

private theorem accepted_caps (idx : Fin (L+1)→Option (Fin (W+1)))
    (q : State L W) (w : List Letter) (acc : w∈rightLang (table idx) q) :
    tally H w=hashCap q ∧ tally D w=delimCap q ∧ need q ≤ w.length := by
  induction w generalizing q with
  | nil =>
    have e : q=.final := acc
    subst q
    simp [tally,hashCap,delimCap,need]
  | cons a w ih =>
    have acc' : w∈rightLang (table idx) ((table idx).next q a) := acc
    have nd : (table idx).next q a ≠ .dead := by
      intro e
      rw [e,dead_right] at acc'
      exact acc'
    obtain ⟨x,y,z⟩ := edge_caps idx q a nd
    obtain ⟨x',y',z'⟩ := ih _ acc'
    simp only [tally,List.length_cons]
    exact ⟨by omega,by omega,by omega⟩

private theorem selectors_sep (idx : Fin (L+1)→Option (Fin (W+1)))
    (j : Fin (W+1)) (last_hit : idx (Fin.last L)=some j)
    (a b : Fin (L+1)) (lt : a.val<b.val) :
    rightLang (table idx) (.selector a) ≠ rightLang (table idx) (.selector b) := by
  intro e
  have acc := selector_witness idx j last_hit a
  rw [e] at acc
  change run (table idx) (.selector b)
    (List.replicate (L-a.val) B++[D,H]++finish j)=.final at acc
  have bad := sel_over idx b (L-a.val) (by have ha:=a.isLt; omega)
  rw [run_append,run_append,bad,run_dead] at acc
  simp [run_dead] at acc

private theorem addresses_sep (idx : Fin (L+1)→Option (Fin (W+1)))
    (a b : Fin (W+1)) (lt : a.val<b.val) :
    rightLang (table idx) (.addr a) ≠ rightLang (table idx) (.addr b) := by
  intro e
  have acc := address_witness idx a
  rw [e] at acc
  change run (table idx) (.addr b)
    (List.replicate (W-a.val) A++[H]++finish (Fin.last W))=.final at acc
  have bad := addr_over idx b (W-a.val) (by have ha:=a.isLt; omega)
  rw [run_append,run_append,bad,run_dead] at acc
  simp [run_dead] at acc

private theorem reads_sep (idx : Fin (L+1)→Option (Fin (W+1))) (a b : Fin (W+1))
    (lt : a.val<b.val) :
    rightLang (table idx) (.read a) ≠ rightLang (table idx) (.read b) := by
  intro e
  have acc := read_finish idx a
  rw [e] at acc
  have hn := (accepted_caps idx (.read b) (finish a) acc).2.2
  simp [need,finish] at hn
  omega

private theorem tail_read_sep (idx : Fin (L+1)→Option (Fin (W+1))) (a : Fin (W+1)) :
    rightLang (table idx) .tail ≠ rightLang (table idx) (.read a) := by
  intro e
  have acc : [H]∈rightLang (table idx) .tail := rfl
  rw [e] at acc
  have h := (accepted_caps idx (.read a) [H] acc).2.2
  simp [need] at h

theorem original_minimal (idx : Fin (L+1)→Option (Fin (W+1)))
    (j : Fin (W+1)) (last_hit : idx (Fin.last L)=some j) :
    Function.Injective (rightLang (table idx)) := by
  intro q q' e
  by_cases hd : q=.dead
  · subst q
    by_contra hn
    have ne := accepting_nonempty idx j last_hit q' (by exact Ne.symm hn)
    rw [←e,dead_right] at ne
    exact ne.ne_empty rfl
  have hdp : q'≠.dead := by
    intro h
    subst q'
    have ne := accepting_nonempty idx j last_hit q hd
    rw [e,dead_right] at ne
    exact ne.ne_empty rfl
  obtain ⟨w,hw⟩ := accepting_nonempty idx j last_hit q hd
  have hw' := e ▸ hw
  obtain ⟨a,b,_⟩ := accepted_caps idx q w hw
  obtain ⟨a',b',_⟩ := accepted_caps idx q' w hw'
  have E1 := a.symm.trans a'
  have E2 := b.symm.trans b'
  cases q <;> cases q' <;> simp_all [hashCap,delimCap]
  all_goals
    first
    | exact False.elim (tail_read_sep idx _ e)
    | exact False.elim (tail_read_sep idx _ e.symm)
    | apply Fin.ext
      by_contra h
      rcases lt_or_gt_of_ne h with U|U
      · first
        | exact selectors_sep idx j last_hit _ _ U e
        | exact addresses_sep idx _ _ U e
        | exact reads_sep idx _ _ U e
      · first
        | exact selectors_sep idx j last_hit _ _ U e.symm
        | exact addresses_sep idx _ _ U e.symm
        | exact reads_sep idx _ _ U e.symm

theorem shared_forward_exact (idx : Fin (L+1)→Option (Fin (W+1)))
    (hit : ∀ i, ∃ j, idx j=some i)
    (j : Fin (W+1)) (last_hit : idx (Fin.last L)=some j) :
    (residuals (lang (compiled (table idx)))).ncard = 2*L+5*(W+1)+8 :=
  count_from_minimal_base idx hit (original_minimal idx j last_hit)

noncomputable def selectorIndex (T : Finset (Fin (L+1))) (hcard : T.card=W+1)
    (i : Fin (L+1)) : Option (Fin (W+1)) :=
  if h : i∈T then some ((T.orderIsoOfFin hcard).symm ⟨i,h⟩) else none

theorem selectorIndex_hit (T : Finset (Fin (L+1))) (hcard : T.card=W+1) :
    ∀ j, ∃ i, selectorIndex T hcard i=some j := by
  intro j
  let t := T.orderIsoOfFin hcard j
  refine ⟨t.val,?_⟩
  unfold selectorIndex
  rw [dif_pos t.property]
  exact congrArg some ((T.orderIsoOfFin hcard).symm_apply_apply j)

theorem chosen_selector_exact (T : Finset (Fin (L+1))) (hcard : T.card=W+1)
    (lastMem : Fin.last L∈T) :
    (residuals (lang (compiled (table (selectorIndex T hcard))))).ncard =
      2*L+5*(W+1)+8 := by
  apply shared_forward_exact (selectorIndex T hcard) (selectorIndex_hit T hcard)
    ((T.orderIsoOfFin hcard).symm ⟨Fin.last L,lastMem⟩)
  simp [selectorIndex,lastMem]

private theorem tally_append (a : Letter) (u v : List Letter) :
    tally a (u++v) = tally a u+tally a v := by
  induction u with
  | nil => simp [tally]
  | cons b u ih => simp [tally,ih,Nat.add_assoc]

theorem forward_prefix_free (idx : Fin (L+1)→Option (Fin (W+1))) :
    PairCodeLanguageClass.prefixFree (lang (table idx)) := by
  intro u w hu huw
  change run (table idx) .start u=.final at hu
  change run (table idx) .start (u++w)=.final at huw
  rw [run_append,hu] at huw
  cases w with
  | nil => rfl
  | cons a w =>
    have h : run (table idx) .dead w=.final := huw
    simp [run_dead] at h

private theorem first_hash (idx : Fin (L+1)→Option (Fin (W+1))) (u : List Letter)
    (acc : u∈lang (table idx)) : ∃ v, u=H::v := by
  cases u with
  | nil =>
    change (State.start : State L W) = .final at acc
    contradiction
  | cons a u =>
    by_cases ha : a=H
    · exact ⟨u,by simp [ha]⟩
    · have e : (table idx).next .start a=.dead := by
        rcases a with ⟨a,b⟩
        cases a <;> cases b <;> simp_all [table,H]
      have h : run (table idx) ((table idx).next .start a) u=.final := acc
      rw [e,run_dead] at h
      contradiction

theorem forward_suffix_free (idx : Fin (L+1)→Option (Fin (W+1))) :
    BifixPaddingResiduals.suffixFree (lang (table idx)) := by
  intro u w hw huw
  have h₁ := (accepted_caps idx .start w hw).1
  have h₂ := (accepted_caps idx .start (u++w) huw).1
  have z : tally H u=0 := by
    rw [tally_append] at h₂
    omega
  cases u with
  | nil => rfl
  | cons a u =>
    obtain ⟨v,eq⟩ := first_hash idx (a::u++w) huw
    simp only [List.cons_append,List.cons.injEq] at eq
    obtain ⟨rfl,_⟩ := eq
    simp [tally] at z

/-- Actual binary DFA for arbitrary finite selectors, with both its exact
quotient count and its bifix-free language certified. -/
theorem chosen_selector_binary_theorem (T : Finset (Fin (L+1))) (hcard : T.card=W+1)
    (lastMem : Fin.last L∈T) :
    let M := compiled (table (selectorIndex T hcard))
    (residuals (lang M)).ncard = 2*L+5*(W+1)+8 ∧
      PairCodeLanguageClass.prefixFree (lang M) ∧
      BifixPaddingResiduals.suffixFree (lang M) := by
  dsimp
  refine ⟨chosen_selector_exact T hcard lastMem,?_⟩
  rw [compiled_correct]
  exact ⟨PairCodeLanguageClass.code_prefix_free _ (forward_prefix_free _),
    PairCodeLanguageClass.code_suffix_free _ (forward_suffix_free _)⟩

end SharedForwardMinimal
#print axioms SharedForwardMinimal.shared_forward_exact

#print axioms SharedForwardMinimal.chosen_selector_binary_theorem
