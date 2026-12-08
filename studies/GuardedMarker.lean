import ReversalFormal.GuardedSelectorLanguage

namespace GuardedMarker
open PairCodeMachine GuardedSelectorMachine GuardedSelectorLanguage
open BifixPaddingResiduals

variable {L W : ℕ}

theorem step_ne_start (idx : Fin (L+1)→Option (Fin (W+1))) (q : State L W) (b : Bool) :
    (table idx).next q b≠.guard 0 := by
  cases q with
  | guard i =>
    cases b <;> by_cases h : i.val<4 <;> simp [table,h] <;> omega
  | sel i =>
    cases e : idx i <;> by_cases h : i.val<L <;> cases b <;> simp [table,e,h]
  | addr i =>
    by_cases h : i.val<W <;> cases b <;> simp [table,h]
  | half i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> cases b <;> simp [table]
  | _ => cases b <;> simp [table]

theorem run_ne_start (idx : Fin (L+1)→Option (Fin (W+1))) (q : State L W)
    (u : List Bool) (hu : u≠[]) : run (table idx) q u≠.guard 0 := by
  induction u using List.reverseRecOn generalizing q with
  | nil => exact (hu rfl).elim
  | append_singleton u a ih =>
    rw [run_append]
    exact step_ne_start idx _ a

/-- From every nonstart state the five-bit guard leads straight to the
sink. Literal comparison of the guard works even in the partial
payload states and when an address has no zeros left. -/
theorem guard_rejects_nonstart (idx : Fin (L+1)→Option (Fin (W+1))) (q : State L W)
    (hq : q≠.guard 0) : run (table idx) q guard=.dead := by
  cases q with
  | guard i =>
    fin_cases i <;> first | exact (hq rfl).elim | rfl
  | sel i => cases h : idx i <;> simp [run,table,GuardedSelectorLanguage.guard,h]
  | addr i => rfl
  | half i => refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  | _ => rfl

theorem guarded_suffixFree (idx : Fin (L+1)→Option (Fin (W+1))) :
    suffixFree (lang (table idx)) := by
  intro u w hw huw
  change term idx (.guard 0) w at hw
  obtain ⟨v,_,rfl⟩ := (guard_language idx 0 w).mp hw
  have e : preGuard 0=guard := rfl
  rw [e] at huw
  by_contra! ne
  change run (table idx) (.guard 0) (u++(guard++v))=.final at huw
  rw [run_append,run_append,guard_rejects_nonstart,
    run_dead] at huw
  · contradiction
  · exact run_ne_start idx _ _ ne

def stateEquiv : State L W ≃ Fin 5 ⊕ Fin (L+1) ⊕ Fin (W+1) ⊕ Fin (W+1) ⊕ Fin (W+1) ⊕ Fin (W+1) ⊕ Fin 6 where
  toFun q := match q with
    | .guard i => .inl i
    | .sel i => .inr (.inl i)
    | .addr i => .inr (.inr (.inl i))
    | .mid i => .inr (.inr (.inr (.inl i)))
    | .read i => .inr (.inr (.inr (.inr (.inl i))))
    | .half i => .inr (.inr (.inr (.inr (.inr (.inl i)))))
    | .tail => .inr (.inr (.inr (.inr (.inr (.inr 0)))))
    | .tailHalf => .inr (.inr (.inr (.inr (.inr (.inr 1)))))
    | .endTwo => .inr (.inr (.inr (.inr (.inr (.inr 2)))))
    | .endOne => .inr (.inr (.inr (.inr (.inr (.inr 3)))))
    | .final => .inr (.inr (.inr (.inr (.inr (.inr 4)))))
    | .dead => .inr (.inr (.inr (.inr (.inr (.inr 5)))))
  invFun
    | .inl i => .guard i
    | .inr (.inl i) => .sel i
    | .inr (.inr (.inl i)) => .addr i
    | .inr (.inr (.inr (.inl i))) => .mid i
    | .inr (.inr (.inr (.inr (.inl i)))) => .read i
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .half i
    | .inr (.inr (.inr (.inr (.inr (.inr i))))) =>
        ![State.tail,State.tailHalf,State.endTwo,State.endOne,State.final,State.dead] i
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with i | (i | (i | (i | (i | (i | i))))) <;> try rfl
    fin_cases i <;> rfl

instance : Fintype (State L W) := Fintype.ofEquiv _ stateEquiv.symm

theorem table_card : Fintype.card (State L W) = L+4*(W+1)+12 := by
  rw [Fintype.card_congr stateEquiv]
  simp
  omega

end GuardedMarker
#print axioms GuardedMarker.guarded_suffixFree
#print axioms GuardedMarker.table_card
