import ReversalFormal.SharedForwardMinimal

namespace GuardedSelectorMachine
open PairCodeMachine
open PairCodeLanguageClass

inductive State (L W : ℕ) where
  | guard : Fin 5 → State L W
  | sel : Fin (L+1) → State L W
  | addr : Fin (W+1) → State L W
  | mid : Fin (W+1) → State L W
  | read : Fin (W+1) → State L W
  | half : Fin (W+1) → State L W
  | tail
  | tailHalf
  | endTwo
  | endOne
  | final
  | dead
  deriving DecidableEq

variable {L W : ℕ}

def table (idx : Fin (L+1)→Option (Fin (W+1))) : machine Bool (State L W) where
  start := .guard 0
  accept s := s=.final
  next s b := match s with
    | .guard i =>
      if h : i.val<4 then
        if b then .guard ⟨i.val+1,by omega⟩ else .dead
      else if b then .dead else .sel 0
    | .sel i =>
      if b then (idx i).elim .dead .addr
      else if h : i.val<L then .sel (Fin.succ ⟨i.val,h⟩) else .dead
    | .addr i =>
      if b then .mid i
      else if h : i.val<W then .addr (Fin.succ ⟨i.val,h⟩) else .dead
    | .mid i => if b then .read i else .dead
    | .read i => if b then .dead else .half i
    | .half i => Fin.cases (if b then .tail else .dead) (fun j => .read j.castSucc) i
    | .tail => if b then .endTwo else .tailHalf
    | .tailHalf => .tail
    | .endTwo => if b then .endOne else .dead
    | .endOne => if b then .final else .dead
    | .final | .dead => .dead

theorem run_dead (idx : Fin (L+1)→Option (Fin (W+1))) (u : List Bool) :
    run (table idx) .dead u=.dead := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem guard_prefixFree (idx : Fin (L+1)→Option (Fin (W+1))) :
    prefixFree (lang (table idx)) := by
  intro u v hu huv
  change run (table idx) (.guard 0) u=.final at hu
  change run (table idx) (.guard 0) (u++v)=.final at huv
  rw [run_append,hu] at huv
  cases v with
  | nil => rfl
  | cons a v =>
    change run (table idx) .dead v=.final at huv
    rw [run_dead] at huv
    contradiction

theorem guard_reaches (idx : Fin (L+1)→Option (Fin (W+1))) (i : ℕ) (hi : i<5) :
    run (table idx) (.guard 0) (List.replicate i true)=.guard ⟨i,hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ',run_append,ih (by omega)]
    change (table idx).next (.guard ⟨i,by omega⟩) true=_
    simp [table,show i<4 by omega]

theorem guard_reaches_zero_sel (idx : Fin (L+1)→Option (Fin (W+1))) :
    run (table idx) (.guard 0) [true,true,true,true,false]=.sel 0 := rfl

theorem selector_reaches (idx : Fin (L+1)→Option (Fin (W+1))) (i : ℕ) (hi : i≤L) :
    run (table idx) (.sel 0) (List.replicate i false)=.sel ⟨i,Nat.lt_succ_of_le hi⟩ := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ',run_append,ih (by omega)]
    change (table idx).next (.sel ⟨i,by omega⟩) false=_
    simp [table,show i<L by omega,Fin.succ]

theorem accessible (idx : Fin (L+1)→Option (Fin (W+1)))
    (hit : ∀ j,∃ i, idx i=some j) : Function.Surjective (run (table idx) (table idx).start) := by
  have sel (i : Fin (L+1)) : ∃ u, run (table idx) (.guard 0) u=.sel i := by
    refine ⟨[true,true,true,true,false]++List.replicate i.val false,?_⟩
    rw [run_append,guard_reaches_zero_sel,selector_reaches idx i.val (Nat.le_of_lt_succ i.isLt)]
  have addr (i : Fin (W+1)) : ∃ u, run (table idx) (.guard 0) u=.addr i := by
    obtain ⟨j,h⟩ := hit i
    obtain ⟨u,hu⟩ := sel j
    refine ⟨u++[true],?_⟩
    rw [run_append,hu]
    simp [run,table,h]
  have read (i : Fin (W+1)) : ∃ u, run (table idx) (.guard 0) u=.read i := by
    obtain ⟨u,hu⟩ := addr i
    exact ⟨u++[true,true],by rw [run_append,hu]; rfl⟩
  obtain ⟨u,hu⟩ := read 0
  have ht : run (table idx) (.guard 0) (u++[false,true])=.tail := by rw [run_append,hu]; rfl
  intro q
  change ∃ v, run (table idx) (.guard 0) v=q
  cases q with
  | guard i => exact ⟨_,guard_reaches idx i.val i.isLt⟩
  | sel i => exact sel i
  | addr i => exact addr i
  | mid i =>
    obtain ⟨v,hv⟩ := addr i
    exact ⟨v++[true],by rw [run_append,hv]; rfl⟩
  | read i => exact read i
  | half i =>
    obtain ⟨v,hv⟩ := read i
    exact ⟨v++[false],by rw [run_append,hv]; rfl⟩
  | tail => exact ⟨_,ht⟩
  | tailHalf => exact ⟨(u++[false,true])++[false],by rw [run_append,ht]; rfl⟩
  | endTwo => exact ⟨(u++[false,true])++[true],by rw [run_append,ht]; rfl⟩
  | endOne => exact ⟨(u++[false,true])++[true,true],by rw [run_append,ht]; rfl⟩
  | final => exact ⟨(u++[false,true])++[true,true,true],by rw [run_append,ht]; rfl⟩
  | dead => exact ⟨[false],rfl⟩

end GuardedSelectorMachine
#print axioms GuardedSelectorMachine.guard_prefixFree
#print axioms GuardedSelectorMachine.accessible
