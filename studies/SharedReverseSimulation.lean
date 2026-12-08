import ReversalFormal.SharedForwardMinimal
import ReversalFormal.SharedRollingMask
import ReversalFormal.SharedUnaryTail

namespace SharedReverseSimulation
open PairCodeMachine PairCodeResiduals SharedForwardSignatures SharedRollingMask SharedUnaryTail

def backwards {A Q : Type*} (M : machine A Q) : machine A (Set Q) where
  start := {q | M.accept q}
  accept S := M.start∈S
  next S a := (fun q => M.next q a) ⁻¹' S

theorem backwards_run {A Q : Type*} (M : machine A Q) (S : Set Q)
    (u : List A) (q : Q) : q∈run (backwards M) S u ↔ run M q u.reverse∈S := by
  induction u generalizing S with
  | nil => rfl
  | cons a u ih =>
    rw [List.reverse_cons,run_append]
    exact ih ((backwards M).next S a)

theorem backwards_language {A Q : Type*} (M : machine A Q) :
    lang (backwards M) = List.reverse '' lang M := by
  ext u
  change M.start∈run (backwards M) (backwards M).start u ↔ _
  rw [backwards_run]
  constructor
  · intro h
    exact ⟨u.reverse,h,List.reverse_reverse u⟩
  · rintro ⟨v,h,rfl⟩
    rw [List.reverse_reverse]
    exact h

theorem backwards_injective {A Q : Type*} (M : machine A Q)
    (accessible : Function.Surjective (run M M.start)) :
    Function.Injective (rightLang (backwards M)) := by
  intro S T e
  ext q
  obtain ⟨u,rfl⟩ := accessible q
  have H (U : Set Q) :
      u.reverse∈rightLang (backwards M) U ↔ run M M.start u∈U := by
    change M.start∈run (backwards M) U u.reverse ↔ _
    rw [backwards_run,List.reverse_reverse]
  rw [← H S, ← H T, e]

def swap (a : Letter) : Letter := (a.2,a.1)

theorem enc_reverse (u : List Letter) :
    (enc u).reverse = enc (u.reverse.map swap) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rcases a with ⟨x,y⟩
    simp [enc,swap,ih]

def swapped {Q : Type*} (M : machine Letter Q) : machine Letter Q :=
  {M with next := fun q a => M.next q (swap a)}

theorem run_swapped {Q : Type*} (M : machine Letter Q) (q : Q) (u : List Letter) :
    run (swapped M) q u = run M q (u.map swap) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih _

theorem reversal_binary_language {Q : Type*} (M : machine Letter Q) :
    lang (compiled (swapped (backwards M))) = List.reverse '' lang (compiled M) := by
  have inv (u : List Letter) : (u.map swap).map swap=u := by
    induction u with
    | nil => rfl
    | cons a u ih => rcases a with ⟨x,y⟩; simp [swap,ih]
  rw [compiled_correct,compiled_correct]
  ext z
  constructor
  · rintro ⟨u,h,rfl⟩
    change M.start∈run (swapped (backwards M)) (backwards M).start u at h
    rw [run_swapped,backwards_run] at h
    refine ⟨enc (u.map swap).reverse,⟨_,h,rfl⟩,?_⟩
    rw [enc_reverse,List.reverse_reverse,inv]
  · rintro ⟨_,⟨u,h,rfl⟩,rfl⟩
    rw [enc_reverse]
    refine ⟨_,?_,rfl⟩
    change M.start∈run (swapped (backwards M)) (backwards M).start (u.reverse.map swap)
    rw [run_swapped,inv,backwards_run,List.reverse_reverse]
    exact h

variable {L W : ℕ}
abbrev Mask (W : ℕ) := Fin (W+1) → Bool

def data (M : Mask W) : Set (State L W) :=
  {q | match q with
       | .tail => True
       | .read i => M i = true
       | _ => False}

def query (M : Mask W) : Set (State L W) :=
  {q | match q with
       | .addr i => M i = true
       | _ => False}

def unary (S : Finset ℕ) : Set (State L W) :=
  {q | match q with
       | .selector i => i.val∈S
       | _ => False}

def blank (W : ℕ) : Mask W := fun _ => false

def advance (M : Mask W) : Mask W :=
  fun i => if hi : i.val < W then M (Fin.succ ⟨i.val,hi⟩) else false

noncomputable def select (idx : Fin (L+1) → Option (Fin (W+1))) (M : Mask W) : Finset ℕ :=
  (Finset.univ.filter fun i => (idx i).any M).image Fin.val

def pre (idx : Fin (L+1) → Option (Fin (W+1))) (a : Letter) (S : Set (State L W)) :
    Set (State L W) := (backwards (table idx)).next S a

theorem pre_final (idx : Fin (L+1) → Option (Fin (W+1))) (a : Letter) :
    pre idx a {.final} = if a=(true,true) then data (blank W) else ∅ := by
  rcases a with ⟨x,y⟩
  ext q
  cases q with
  | read i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> cases x <;> cases y <;> simp [pre,backwards,table,data,blank]
  | selector i =>
    cases idxEq : idx i <;> by_cases b : i.val < L <;> cases x <;> cases y <;>
      simp [pre,backwards,table,data,blank,idxEq,b]
  | addr i =>
    by_cases b : i.val < W <;> cases x <;> cases y <;> simp [pre,backwards,table,data,blank,b]
  | _ => cases x <;> cases y <;> simp [pre,backwards,table,data,blank]

theorem pre_data (idx : Fin (L+1) → Option (Fin (W+1))) (x y : Bool) (M : Mask W) :
    pre idx (x,y) (data M) =
      if x then (if y then query M else ∅) else data (shift M y) := by
  ext q
  cases q with
  | read i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases x <;> cases y <;> simp [pre,backwards,table,data,query,shift]
    · cases x <;> cases y <;> simp [pre,backwards,table,data,query,shift]
  | selector i =>
    cases e : idx i <;> by_cases b : i.val < L <;> cases x <;> cases y <;>
      simp [pre,backwards,table,data,query,e,b]
  | addr i =>
    by_cases b : i.val < W <;> cases x <;> cases y <;> simp [pre,backwards,table,data,query,b]
  | _ => cases x <;> cases y <;> simp [pre,backwards,table,data,query]

theorem pre_query (idx : Fin (L+1) → Option (Fin (W+1))) (x y : Bool) (M : Mask W) :
    pre idx (x,y) (query M) =
      if y then ∅ else if x then unary (select idx M) else query (advance M) := by
  ext q
  cases q with
  | selector i =>
    cases e : idx i <;> by_cases b : i.val < L <;> cases x <;> cases y <;>
      simp [pre,backwards,table,query,unary,select,advance,e,b,Fin.val_inj]
  | addr i =>
    by_cases b : i.val < W <;> cases x <;> cases y <;>
      simp [pre,backwards,table,query,unary,advance,b]
  | read i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> cases x <;> cases y <;>
      simp [pre,backwards,table,query,unary]
  | _ => cases x <;> cases y <;> simp [pre,backwards,table,query,unary]

theorem pre_unary (idx : Fin (L+1) → Option (Fin (W+1))) (x y : Bool) (S : Finset ℕ)
    (bound : ∀ s∈S, s≤L) :
    pre idx (x,y) (unary (W:=W) S) =
      if y then (if x then (if 0∈S then {.start} else ∅) else unary (strip S 1)) else ∅ := by
  ext q
  cases q with
  | start =>
    cases x <;> cases y <;> simp [pre,backwards,table,unary] <;>
      by_cases h : 0∈S <;> simp [h]
  | selector i =>
    have tooLarge (h : ¬i.val < L) : i.val+1∉S := fun m => by
      have := bound _ m
      omega
    cases e : idx i <;> by_cases b : i.val < L <;> by_cases h : 0∈S <;> cases x <;> cases y <;>
      simp [pre,backwards,table,unary,e,b,h,mem_strip_iff,tooLarge]
  | read i =>
    refine Fin.cases ?_ (fun j => ?_) i <;>
      by_cases h : 0∈S <;> cases x <;> cases y <;> simp [pre,backwards,table,unary,h]
  | addr i =>
    by_cases b : i.val < W <;> by_cases h : 0∈S <;> cases x <;> cases y <;>
      simp [pre,backwards,table,unary,b,h]
  | _ =>
    by_cases h : 0∈S <;> cases x <;> cases y <;> simp [pre,backwards,table,unary,h]

theorem pre_start (idx : Fin (L+1) → Option (Fin (W+1))) (a : Letter) :
    pre idx a {.start} = ∅ := by
  ext q
  rcases a with ⟨x,y⟩
  cases q with
  | read i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> cases x <;> cases y <;> simp [pre,backwards,table]
  | selector i =>
    cases e : idx i <;> by_cases b : i.val < L <;> cases x <;> cases y <;>
      simp [pre,backwards,table,e,b]
  | addr i =>
    by_cases b : i.val < W <;> cases x <;> cases y <;> simp [pre,backwards,table,b]
  | _ => cases x <;> cases y <;> simp [pre,backwards,table]

private theorem run_bits (idx : Fin (L+1) → Option (Fin (W+1))) (u : List Bool) :
    run (backwards (table idx)) (data (blank W)) (u.map (false,·)) =
      data (readMask (W+1) u) := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u b ih =>
    rw [List.map_append,run_append,ih,read_after_bit]
    change pre idx (false,b) (data (readMask (W+1) u)) = _
    simp [pre_data]

theorem every_data (idx : Fin (L+1) → Option (Fin (W+1))) (M : Mask W) :
    ∃ u, run (backwards (table idx)) (backwards (table idx)).start u = data M := by
  obtain ⟨u,_,eq⟩ := all_masks_at_width (W+1) M
  refine ⟨(true,true)::u.map (false,·),?_⟩
  have h : pre idx (true,true) {.final} = data (blank W) := by simp [pre_final]
  change run (backwards (table idx)) (pre idx (true,true) {.final}) _ = _
  rw [h,run_bits,eq]

theorem every_query (idx : Fin (L+1) → Option (Fin (W+1))) (M : Mask W) :
    ∃ u, run (backwards (table idx)) (backwards (table idx)).start u = query M := by
  obtain ⟨u,hu⟩ := every_data idx M
  refine ⟨u++[(true,true)],?_⟩
  rw [run_append,hu]
  change pre idx (true,true) (data M) = _
  simp [pre_data]


open SharedForwardMinimal

theorem mem_select (idx : Fin (L+1) → Option (Fin (W+1))) (M : Mask W)
    (x : ℕ) : x∈select idx M ↔ ∃ i, i.val=x ∧ (idx i).any M=true := by
  simp [select,Finset.mem_image,Finset.mem_filter,and_comm]

def support (T : Finset (Fin (L+1))) : Finset ℕ := T.image Fin.val

theorem select_subset (T : Finset (Fin (L+1))) (hcard : T.card=W+1) (M : Mask W) :
    select (selectorIndex T hcard) M ⊆ support T := by
  intro x hx
  obtain ⟨i,rfl,hm⟩ := (mem_select _ _ _).mp hx
  by_cases hi : i∈T
  · exact Finset.mem_image.mpr ⟨i,hi,rfl⟩
  · simp [selectorIndex,hi] at hm

theorem select_surj (T : Finset (Fin (L+1))) (hcard : T.card=W+1) (S : Finset ℕ)
    (hS : S⊆support T) :
    ∃ M : Mask W, select (selectorIndex T hcard) M=S := by
  let M : Mask W := fun j => decide ((T.orderIsoOfFin hcard j).val.val∈S)
  have on (i : Fin (L+1)) (hi : i∈T) :
      (selectorIndex T hcard i).any M=true ↔ i.val∈S := by
    rw [selectorIndex,dif_pos hi]
    change decide (((T.orderIsoOfFin hcard) ((T.orderIsoOfFin hcard).symm ⟨i,hi⟩)).val.val∈S)=true ↔ _
    rw [(T.orderIsoOfFin hcard).apply_symm_apply]
    simp
  refine ⟨M,?_⟩
  ext x
  rw [mem_select]
  constructor
  · rintro ⟨i,rfl,hi⟩
    by_cases m : i∈T
    · exact (on i m).mp hi
    · simp [selectorIndex,m] at hi
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hS hx)
    exact ⟨i,rfl,(on i hi).mpr hx⟩

theorem support_bound (T : Finset (Fin (L+1))) : ∀ x∈support T, x≤L := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact Nat.le_of_lt_succ i.isLt

theorem strip_bound {S : Finset ℕ} {j : ℕ} (bound : ∀ x∈S, x≤L) :
    ∀ x∈strip S j, x≤L := by
  intro x hx
  have H := bound _ ((mem_strip_iff _ _ _).mp hx)
  omega

theorem run_unary (idx : Fin (L+1) → Option (Fin (W+1))) (S : Finset ℕ)
    (bound : ∀ x∈S, x≤L) (j : ℕ) :
    run (backwards (table idx)) (unary S) (List.replicate j (false,true)) =
      unary (strip S j) := by
  induction j generalizing S with
  | zero =>
    simp only [List.replicate_zero,run]
    congr 1
    ext x
    simp [mem_strip_iff]
  | succ j ih =>
    rw [List.replicate_succ]
    change run (backwards (table idx)) (pre idx (false,true) (unary S)) _ = _
    rw [pre_unary idx _ _ S bound]
    simp only [Bool.false_eq_true,if_false,if_true]
    rw [ih _ (strip_bound bound),strip_add,Nat.add_comm]

theorem every_tail (T : Finset (Fin (L+1))) (hcard : T.card=W+1) (S : Finset ℕ)
    (reach : ∃ j, SharedSelectorSupports.placed (support T) S j) :
    let R := backwards (table (selectorIndex T hcard))
    ∃ u, run R R.start u = unary S := by
  let idx := selectorIndex T hcard
  obtain ⟨U,sub,j,rfl⟩ := (exact_reachable (support T) S).mpr reach
  obtain ⟨M,eq⟩ := select_surj T hcard U sub
  obtain ⟨u,hu⟩ := every_query idx M
  refine ⟨(u++[(true,false)])++List.replicate j (false,true),?_⟩
  rw [run_append,run_append,hu]
  change run (backwards (table idx)) (pre idx (true,false) (query M)) _ = _
  simp only [pre_query,Bool.false_eq_true,if_false,if_true]
  rw [eq,run_unary _ _ (fun x hx => support_bound T x (sub hx))]


def phase (T : Finset (Fin (L+1))) (P : Set (State L W)) : Prop :=
  P={.final} ∨ P={.start} ∨ P=∅ ∨
    (∃ M, P=data M) ∨ (∃ M, P=query M) ∨
    ∃ S j, SharedSelectorSupports.placed (support T) S j ∧ P=unary S

theorem phase_step (T : Finset (Fin (L+1))) (hcard : T.card=W+1)
    (P : Set (State L W)) (a : Letter) (h : phase T P) :
    phase T (pre (selectorIndex T hcard) a P) := by
  rcases a with ⟨x,y⟩
  rcases h with rfl|rfl|rfl|⟨M,rfl⟩|⟨M,rfl⟩|⟨S,j,hS,rfl⟩
  · rw [pre_final]
    split
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl rfl))
  · rw [pre_start]
    exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))
  · rw [pre_data]
    cases x <;> cases y <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))))
  · rw [pre_query]
    cases x <;> cases y <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_,rfl⟩))))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,0,?_,rfl⟩))))
      intro i hi
      simpa using select_subset T hcard M hi
    · exact Or.inr (Or.inr (Or.inl rfl))
  · have bound : ∀ i∈S, i≤L := fun i hi => by
      have := support_bound T _ (hS _ hi)
      omega
    rw [pre_unary _ _ _ _ bound]
    cases x <;> cases y <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact Or.inr (Or.inr (Or.inl rfl))
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_,j+1,?_,rfl⟩))))
      intro i hi
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using hS (i+1) ((mem_strip_iff _ _ _).mp hi)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · split
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))

private theorem run_phase (T : Finset (Fin (L+1))) (hcard : T.card=W+1)
    (P : Set (State L W)) (u : List Letter) (h : phase T P) :
    phase T (run (backwards (table (selectorIndex T hcard))) P u) := by
  induction u generalizing P with
  | nil => exact h
  | cons a u ih => exact ih _ (phase_step T hcard P a h)

theorem exact_phases (T : Finset (Fin (L+1))) (hcard : T.card=W+1)
    (lastMem : Fin.last L∈T) (P : Set (State L W)) :
    let R := backwards (table (selectorIndex T hcard))
    (∃ u, run R R.start u=P) ↔ phase T P := by
  let idx := selectorIndex T hcard
  constructor
  · rintro ⟨u,rfl⟩
    exact run_phase T hcard {.final} u (Or.inl rfl)
  · intro h
    rcases h with rfl|rfl|rfl|⟨M,rfl⟩|⟨M,rfl⟩|⟨S,j,hS,rfl⟩
    · exact ⟨[],rfl⟩
    · have subsetL : L∈support T := Finset.mem_image.mpr ⟨Fin.last L,lastMem,rfl⟩
      have placed0 : SharedSelectorSupports.placed (support T) {0} L := by
        intro i hi
        simpa [Finset.mem_singleton.mp hi] using subsetL
      obtain ⟨u,hu⟩ := every_tail T hcard {0} ⟨L,placed0⟩
      refine ⟨u++[(true,true)],?_⟩
      rw [run_append,hu]
      change pre idx (true,true) (unary {0}) = _
      rw [pre_unary _ _ _ _ (by simp)]
      simp
    · refine ⟨[(false,false)],?_⟩
      change pre idx (false,false) {.final} = _
      simp [pre_final]
    · exact every_data idx M
    · exact every_query idx M
    · exact every_tail T hcard S ⟨j,hS⟩

end SharedReverseSimulation
#print axioms SharedReverseSimulation.reversal_binary_language
#print axioms SharedReverseSimulation.backwards_injective
#print axioms SharedReverseSimulation.exact_phases
