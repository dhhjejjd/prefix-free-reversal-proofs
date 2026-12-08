import ReversalFormal.PairCodeMachine

namespace SharedForwardSignatures
open PairCodeMachine
open PairCodeResiduals

inductive State (L W : ℕ) where
  | start
  | selector : Fin (L+1) → State L W
  | addr : Fin (W+1) → State L W
  | read : Fin (W+1) → State L W
  | tail
  | final
  | dead
  deriving DecidableEq

variable {L W : ℕ}
abbrev St := State L W

def table (idx : Fin (L+1) → Option (Fin (W+1))) : machine Letter (State L W) where
  start := .start
  accept := fun s => s = .final
  next := fun s a =>
    match s, a with
    | .start, (true,true) => .selector 0
    | .selector i, (false,true) =>
        if u : i.val < L then .selector (Fin.succ ⟨i.val,u⟩) else .dead
    | .selector i, (true,false) => (idx i).elim .dead .addr
    | .addr i, (false,false) =>
        if u : i.val < W then .addr (Fin.succ ⟨i.val,u⟩) else .dead
    | .addr i, (true,true) => .read i
    | .read i, (false,b) => Fin.cases (if b then .tail else .dead)
        (fun j => .read j.castSucc) i
    | .tail, (false,_) => .tail
    | .tail, (true,true) => .final
    | _,_ => .dead

/-- Each class represents a distinct nondead second-bit signature. -/
inductive Kind (L W : ℕ) where
  | selector : Fin L → Kind L W
  | addr : Fin (W+1) → Kind L W
  | read : Fin (W+1) → Kind L W
  | readDiag : Fin W → Kind L W
  | tailRec
  | tailIn
  | finalIn
  | startIn
  deriving DecidableEq

def display : Kind L W → State L W × State L W
  | .selector i => (.dead,.selector i.succ)
  | .addr i => (.addr i,.dead)
  | .read i => (.dead,.read i)
  | .readDiag i => (.read i.castSucc,.read i.castSucc)
  | .tailRec => (.tail,.tail)
  | .tailIn => (.dead,.tail)
  | .finalIn => (.dead,.final)
  | .startIn => (.dead,.selector 0)

theorem display_inj : Function.Injective (display (L:=L) (W:=W)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [display,Fin.succ_ne_zero,Eq.comm]
  all_goals first
    | exact Fin.ext (by first | omega | assumption)
    | exact Fin.ext (by omega)
    | omega

theorem display_live (x : Kind L W) :
    display x ≠ ((.dead,.dead) : State L W × State L W) := by
  cases x <;> simp [display]

private theorem sig_cases (idx : Fin (L+1) → Option (Fin (W+1)))
    (q : State L W) (a : Bool) :
    signature (table idx) (q,a) = (.dead,.dead) ∨
      ∃ x, display x=signature (table idx) (q,a) := by
  cases q with
  | start => cases a <;> simp [signature,table,display] <;> exact ⟨.startIn,rfl⟩
  | final => cases a <;> exact Or.inl rfl
  | dead => cases a <;> exact Or.inl rfl
  | tail =>
    cases a
    · exact Or.inr ⟨.tailRec,rfl⟩
    · exact Or.inr ⟨.finalIn,rfl⟩
  | selector i =>
    cases a
    · by_cases h : i.val < L
      · exact Or.inr ⟨.selector ⟨i.val,h⟩,by simp [signature,table,display,h]⟩
      · exact Or.inl (by simp [signature,table,h])
    · cases e : idx i with
      | none => exact Or.inl (by simp [signature,table,e])
      | some j => exact Or.inr ⟨.addr j,by simp [signature,table,display,e]⟩
  | addr i =>
    cases a
    · by_cases h : i.val < W
      · exact Or.inr ⟨.addr (Fin.succ ⟨i.val,h⟩),by simp [signature,table,display,h]⟩
      · exact Or.inl (by simp [signature,table,h])
    · exact Or.inr ⟨.read i,rfl⟩
  | read i =>
    cases a
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact Or.inr ⟨.tailIn,rfl⟩
      · exact Or.inr ⟨.readDiag j,by simp [signature,table,display]⟩
    · exact Or.inl rfl

private theorem display_seen (idx : Fin (L+1) → Option (Fin (W+1)))
    (hit : ∀ i, ∃ j, idx j = some i) (x : Kind L W) :
    display x ∈ Set.range (signature (table idx)) := by
  cases x with
  | selector i =>
    refine ⟨(.selector i.castSucc,false),?_⟩
    simp [signature,table,display,i.isLt]
    apply Fin.ext
    rfl
  | addr i =>
    obtain ⟨j,hj⟩ := hit i
    exact ⟨(.selector j,true),by simp [signature,table,display,hj]⟩
  | read i => exact ⟨(.addr i,true),rfl⟩
  | readDiag i => exact ⟨(.read i.succ,false),by simp [signature,table,display]⟩
  | tailRec => exact ⟨(.tail,false),rfl⟩
  | tailIn => exact ⟨(.read 0,false),rfl⟩
  | finalIn => exact ⟨(.tail,true),rfl⟩
  | startIn => exact ⟨(.start,true),rfl⟩

theorem actual_signatures (idx : Fin (L+1) → Option (Fin (W+1)))
    (hit : ∀ i, ∃ j, idx j=some i) :
    (Set.range (signature (table idx)) \ {(.dead,.dead)}) =
      Set.range (display (L:=L) (W:=W)) := by
  ext p
  constructor
  · rintro ⟨⟨⟨q,a⟩,rfl⟩,hne⟩
    rcases sig_cases idx q a with h|h
    · exact False.elim (hne h)
    · exact h
  · rintro ⟨x,rfl⟩
    exact ⟨display_seen idx hit x,display_live x⟩

def kindEquiv : Kind L W ≃ Fin L ⊕ Fin (W+1) ⊕ Fin (W+1) ⊕ Fin W ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .selector i => .inl (i)
    | .addr i => .inr (.inl (i))
    | .read i => .inr (.inr (.inl (i)))
    | .readDiag i => .inr (.inr (.inr (.inl (i))))
    | .tailRec => .inr (.inr (.inr (.inr (.inl (())))))
    | .tailIn => .inr (.inr (.inr (.inr (.inr (.inl (()))))))
    | .finalIn => .inr (.inr (.inr (.inr (.inr (.inr (.inl (())))))))
    | .startIn => .inr (.inr (.inr (.inr (.inr (.inr (.inr (())))))))
  invFun
    | .inl (i) => .selector i
    | .inr (.inl (i)) => .addr i
    | .inr (.inr (.inl (i))) => .read i
    | .inr (.inr (.inr (.inl (i)))) => .readDiag i
    | .inr (.inr (.inr (.inr (.inl (()))))) => .tailRec
    | .inr (.inr (.inr (.inr (.inr (.inl (())))))) => .tailIn
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (()))))))) => .finalIn
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (()))))))) => .startIn
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (i|(i|(i|(i|(⟨⟩|(⟨⟩|(⟨⟩|⟨⟩))))))) <;> rfl

instance : Fintype (Kind L W) := Fintype.ofEquiv _ kindEquiv.symm

theorem signature_count (idx : Fin (L+1) → Option (Fin (W+1)))
    (hit : ∀ i, ∃ j, idx j=some i) :
    ((Set.range (signature (table idx))) \ {(.dead,.dead)}).ncard = L+3*(W+1)+3 := by
  rw [actual_signatures idx hit,← Set.image_univ,Set.ncard_image_of_injective _ display_inj,
    Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_congr kindEquiv]
  simp
  omega

def stateEquiv : State L W ≃ Fin (L+1) ⊕ Fin (W+1) ⊕ Fin (W+1) ⊕ Unit ⊕ Unit ⊕ Unit ⊕ Unit where
  toFun
    | .selector i => .inl (i)
    | .addr i => .inr (.inl (i))
    | .read i => .inr (.inr (.inl (i)))
    | .start => .inr (.inr (.inr (.inl (()))))
    | .tail => .inr (.inr (.inr (.inr (.inl (())))))
    | .final => .inr (.inr (.inr (.inr (.inr (.inl (()))))))
    | .dead => .inr (.inr (.inr (.inr (.inr (.inr (()))))))
  invFun
    | .inl (i) => .selector i
    | .inr (.inl (i)) => .addr i
    | .inr (.inr (.inl (i))) => .read i
    | .inr (.inr (.inr (.inl (())))) => .start
    | .inr (.inr (.inr (.inr (.inl (()))))) => .tail
    | .inr (.inr (.inr (.inr (.inr (.inl (())))))) => .final
    | .inr (.inr (.inr (.inr (.inr (.inr (())))))) => .dead
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (i|(i|(i|(⟨⟩|(⟨⟩|(⟨⟩|⟨⟩)))))) <;> rfl

instance : Fintype (State L W) := Fintype.ofEquiv _ stateEquiv.symm

theorem state_count : Fintype.card (State L W) = L+2*(W+1)+5 := by
  rw [Fintype.card_congr stateEquiv]
  simp
  omega

private theorem selector_run (idx : Fin (L+1) → Option (Fin (W+1)))
    (i : Fin (L+1)) (k : ℕ) (h : i.val+k ≤ L) :
    run (table idx) (.selector i) (List.replicate k (false,true)) =
      .selector ⟨i.val+k,by omega⟩ := by
  induction k generalizing i with
  | zero => simp [run]
  | succ k ih =>
    have e : i.val < L := by omega
    rw [List.replicate_succ]
    change run (table idx) ((table idx).next (.selector i) (false,true))
      (List.replicate k (false,true)) = _
    have N : (table idx).next (.selector i) (false,true) =
        .selector (Fin.succ ⟨i.val,e⟩) := by simp [table,e]
    rw [N,ih _ (by simp; omega)]
    congr 1
    apply Fin.ext
    simp
    omega

theorem accessible (idx : Fin (L+1) → Option (Fin (W+1)))
    (hit : ∀ i, ∃ j, idx j=some i) :
    Function.Surjective (run (table idx) (table idx).start) := by
  have b (i : Fin (L+1)) :
      ∃ w, run (table idx) (table idx).start w = .selector i := by
    refine ⟨(true,true)::List.replicate i.val (false,true),?_⟩
    change run (table idx) (.selector 0) (List.replicate i.val (false,true)) = _
    simpa using selector_run idx 0 i.val (by simpa using Nat.le_of_lt_succ i.isLt)
  have a (i : Fin (W+1)) :
      ∃ w, run (table idx) (table idx).start w = .addr i := by
    obtain ⟨j,hj⟩ := hit i
    obtain ⟨w,hw⟩ := b j
    refine ⟨w++[(true,false)],?_⟩
    rw [run_append,hw]
    simp [table,run,hj]
  have r (i : Fin (W+1)) :
      ∃ w, run (table idx) (table idx).start w = .read i := by
    obtain ⟨w,hw⟩ := a i
    exact ⟨w++[(true,true)],by rw [run_append,hw]; rfl⟩
  have t : ∃ w, run (table idx) (table idx).start w = .tail := by
    obtain ⟨w,hw⟩ := r 0
    exact ⟨w++[(false,true)],by rw [run_append,hw]; rfl⟩
  intro q
  cases q with
  | start => exact ⟨[],rfl⟩
  | selector j => exact b j
  | addr i => exact a i
  | read i => exact r i
  | tail => exact t
  | final =>
    obtain ⟨w,hw⟩ := t
    exact ⟨w++[(true,true)],by rw [run_append,hw]; rfl⟩
  | dead => exact ⟨[(false,false)],rfl⟩

theorem dead_right (idx : Fin (L+1) → Option (Fin (W+1))) :
    rightLang (table idx) (.dead : State L W) = ∅ := by
  have h (w : List Letter) : run (table idx) .dead w = .dead := by
    induction w with
    | nil => rfl
    | cons a w ih => exact ih
  ext w
  change (run (table idx) .dead w = .final) ↔ False
  simp [h]

/-- Actual numerical count. Only original four-letter distinguishability
is an input here; reachability, dead state and binary accounting are proved. -/
theorem count_from_minimal_base (idx : Fin (L+1) → Option (Fin (W+1)))
    (hit : ∀ i, ∃ j, idx j=some i)
    (minimal : Function.Injective (rightLang (table idx))) :
    (residuals (lang (compiled (table idx)))).ncard = 2*L+5*(W+1)+8 := by
  rw [from_transition_count (table idx) (accessible idx hit) minimal .dead (dead_right idx),
    signature_count idx hit,state_count]
  omega

end SharedForwardSignatures
#print axioms SharedForwardSignatures.actual_signatures

#print axioms SharedForwardSignatures.signature_count

#print axioms SharedForwardSignatures.count_from_minimal_base
