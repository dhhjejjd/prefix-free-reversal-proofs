import ReversalFormal.GuardedMarker
import ReversalFormal.SharedReverseCardinality

namespace GuardedReversePhases
open PairCodeMachine GuardedSelectorMachine
open SharedRollingMask SharedUnaryTail
open SharedReverseSimulation (backwards backwards_run backwards_injective Mask blank advance select support)
open SharedForwardMinimal (selectorIndex selectorIndex_hit)

variable {L W : ℕ}
abbrev Pool (L W : ℕ) := Set (State L W)

def predBit (idx : Fin (L+1)→Option (Fin (W+1))) (b : Bool) (P : Pool L W) : Pool L W :=
  (backwards (table idx)).next P b

def data (M : Mask W) : Pool L W :=
  {q | match q with | .tail => True | .read i => M i=true | _ => False}

def halfData (N : Mask W) : Pool L W :=
  {q | match q with | .tailHalf => True | .half i => N i=true | _ => False}

def halfOne (M : Mask W) : Pool L W :=
  halfData (shift M true) ∪ {q | match q with | .mid i => M i=true | _ => False}

def query (M : Mask W) : Pool L W :=
  {q | match q with | .addr i => M i=true | _ => False}

def unary (S : Finset ℕ) : Pool L W :=
  {q | match q with
       | .guard i => i.val=4 ∧ 0∈S
       | .sel i => i.val+1∈S
       | _ => False}

def plusOne (S : Finset ℕ) : Finset ℕ := S.image (·+1)

theorem mem_plusOne (S : Finset ℕ) (i : ℕ) : i+1∈plusOne S ↔ i∈S := by simp [plusOne]
theorem zero_not_plusOne (S : Finset ℕ) : 0∉plusOne S := by simp [plusOne]

theorem pred_data (idx : Fin (L+1)→Option (Fin (W+1))) (M : Mask W) (b : Bool) :
    predBit idx b (data M) = if b then halfOne M else halfData (shift M false) := by
  ext q
  cases q with
  | guard i => by_cases h : i.val<4 <;> cases b <;> simp [predBit,backwards,table,data,halfData,halfOne,h]
  | sel i => cases e : idx i <;> by_cases h : i.val<L <;> cases b <;>
      simp [predBit,backwards,table,data,halfData,halfOne,e,h]
  | addr i => by_cases h : i.val<W <;> cases b <;> simp [predBit,backwards,table,data,halfData,halfOne,h]
  | half i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> cases b <;>
      simp [predBit,backwards,table,data,halfData,halfOne,shift]
  | _ => cases b <;> simp [predBit,backwards,table,data,halfData,halfOne]

theorem pred_half (idx : Fin (L+1)→Option (Fin (W+1))) (N : Mask W) (b : Bool) :
    predBit idx b (halfData N) = if b then ∅ else data N := by
  ext q
  cases q with
  | guard i => by_cases h : i.val<4 <;> cases b <;> simp [predBit,backwards,table,data,halfData,h]
  | sel i => cases e : idx i <;> by_cases h : i.val<L <;> cases b <;>
      simp [predBit,backwards,table,data,halfData,e,h]
  | addr i => by_cases h : i.val<W <;> cases b <;> simp [predBit,backwards,table,data,halfData,h]
  | half i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> cases b <;>
      simp [predBit,backwards,table,data,halfData]
  | _ => cases b <;> simp [predBit,backwards,table,data,halfData]

theorem pred_mid (idx : Fin (L+1)→Option (Fin (W+1))) (M : Mask W) (b : Bool) :
    predBit idx b {q | match q with | .mid i => M i=true | _ => False} =
      if b then query M else ∅ := by
  ext q
  cases q with
  | guard i => by_cases h : i.val<4 <;> cases b <;> simp [predBit,backwards,table,query,h]
  | sel i => cases e : idx i <;> by_cases h : i.val<L <;> cases b <;>
      simp [predBit,backwards,table,query,e,h]
  | addr i => by_cases h : i.val<W <;> cases b <;> simp [predBit,backwards,table,query,h]
  | half i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> cases b <;> simp [predBit,backwards,table,query]
  | _ => cases b <;> simp [predBit,backwards,table,query]

theorem pred_halfOne (idx : Fin (L+1)→Option (Fin (W+1))) (M : Mask W) (b : Bool) :
    predBit idx b (halfOne M) = if b then query M else data (shift M true) := by
  have du (S T : Pool L W) : predBit idx b (S∪T)=predBit idx b S∪predBit idx b T := rfl
  unfold halfOne
  rw [du,pred_half,pred_mid]
  cases b <;> simp

theorem pred_query (idx : Fin (L+1)→Option (Fin (W+1))) (M : Mask W) (b : Bool) :
    predBit idx b (query M) = if b then unary (plusOne (select idx M)) else query (advance M) := by
  have selTest (i : Fin (L+1)) : i.val∈select idx M ↔ (idx i).any M = true := by
    rw [SharedReverseSimulation.mem_select]
    constructor
    · rintro ⟨j,h,yes⟩
      have eq : j=i := Fin.ext h
      simpa [eq] using yes
    · exact fun h => ⟨i,rfl,h⟩
  ext q
  cases q with
  | guard i =>
    by_cases h : i.val<4 <;> cases b <;>
      simp [predBit,backwards,table,query,unary,zero_not_plusOne,h]
  | sel i =>
    cases e : idx i <;> by_cases h : i.val<L <;> cases b <;>
      simp [predBit,backwards,table,query,unary,mem_plusOne,selTest,e,h]
  | addr i =>
    by_cases h : i.val<W <;> cases b <;> simp [predBit,backwards,table,query,unary,advance,h]
  | half i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> cases b <;> simp [predBit,backwards,table,query,unary]
  | _ => cases b <;> simp [predBit,backwards,table,query,unary]

/-- A unary support records one more zero than the selector index:
the zero of the opening guard. -/
theorem pred_unary (idx : Fin (L+1)→Option (Fin (W+1))) (S : Finset ℕ)
    (bound : ∀ i∈S, i≤L+1) (b : Bool) :
    predBit idx b (unary S) =
      if b then (if 0∈S then {.guard 3} else ∅) else unary (strip S 1) := by
  ext q
  cases q with
  | guard i =>
    by_cases h : i.val<4 <;> by_cases m : 0∈S <;> cases b <;>
      simp [predBit,backwards,table,unary,mem_strip_iff,h,m,Fin.ext_iff] <;> omega
  | sel i =>
    have tool (h : ¬ i.val<L) : i.val+1+1∉S := by
      intro m
      have Z := bound _ m
      omega
    cases e : idx i <;> by_cases h : i.val<L <;> by_cases m : 0∈S <;> cases b <;>
      simp [predBit,backwards,table,unary,mem_strip_iff,h,m,e,tool]
  | addr i =>
    by_cases h : i.val<W <;> by_cases m : 0∈S <;> cases b <;>
      simp [predBit,backwards,table,unary,h,m]
  | half i =>
    refine Fin.cases ?_ (fun j => ?_) i <;> by_cases m : 0∈S <;> cases b <;>
      simp [predBit,backwards,table,unary,m]
  | _ => by_cases m : 0∈S <;> cases b <;> simp [predBit,backwards,table,unary,m]


def boot (i : Fin 3) : State L W := ![State.final,State.endOne,State.endTwo] i

theorem pred_boot (idx : Fin (L+1)→Option (Fin (W+1))) (i : Fin 3) (b : Bool) :
    predBit idx b {boot i} =
      if b then (if h : i.val<2 then {boot ⟨i.val+1,by omega⟩} else data (blank W)) else ∅ := by
  ext q
  cases q with
  | guard j =>
    by_cases h : j.val<4 <;> fin_cases i <;> cases b <;>
      simp [predBit,backwards,table,boot,data,blank,h]
  | sel j =>
    by_cases h : j.val<L <;> cases e : idx j <;> fin_cases i <;> cases b <;>
      simp [predBit,backwards,table,boot,data,blank,e,h]
  | addr j =>
    by_cases h : j.val<W <;> fin_cases i <;> cases b <;>
      simp [predBit,backwards,table,boot,data,blank,h]
  | half j =>
    refine Fin.cases ?_ (fun k => ?_) j <;> fin_cases i <;> cases b <;>
      simp [predBit,backwards,table,boot,data,blank]
  | _ => fin_cases i <;> cases b <;> simp [predBit,backwards,table,boot,data,blank]

theorem pred_final_guard (idx : Fin (L+1)→Option (Fin (W+1))) (i : Fin 4) (b : Bool) :
    predBit idx b {.guard i.castSucc} =
      if b then (if h : 0 < i.val then {.guard ⟨i.val-1,by omega⟩} else ∅) else ∅ := by
  ext q
  cases q with
  | guard j =>
    by_cases h : j.val<4 <;> by_cases e : 0 < i.val <;> cases b <;>
      simp [predBit,backwards,table,h,e,Fin.ext_iff] <;> omega
  | sel j =>
    by_cases h : j.val<L <;> cases e : idx j <;> by_cases f : 0 < i.val <;> cases b <;>
      simp [predBit,backwards,table,h,e,f]
  | addr j =>
    by_cases h : j.val<W <;> by_cases f : 0 < i.val <;> cases b <;>
      simp [predBit,backwards,table,h,f]
  | half j =>
    refine Fin.cases ?_ (fun k => ?_) j <;> by_cases f : 0 < i.val <;> cases b <;>
      simp [predBit,backwards,table,f]
  | _ => by_cases f : 0 < i.val <;> cases b <;> simp [predBit,backwards,table,f]

theorem boot_run (idx : Fin (L+1)→Option (Fin (W+1))) (i : Fin 3) :
    run (backwards (table idx)) (backwards (table idx)).start
      (List.replicate i.val true)={boot i} := by
  fin_cases i
  · rfl
  · change predBit idx true {boot 0} = _
    simp [pred_boot]
  · change predBit idx true (predBit idx true {boot 0}) = _
    simp [pred_boot]

theorem data_seed (idx : Fin (L+1)→Option (Fin (W+1))) :
    run (backwards (table idx)) (backwards (table idx)).start [true,true,true] = data (blank W) := by
  rw [show ([true,true,true] : List Bool)=(List.replicate (2 : Fin 3).val true)++[true] by decide,run_append,boot_run]
  change predBit idx true {boot 2}=_
  simp [pred_boot]

def reverseTokens (u : List Bool) : List Bool := u.flatMap (fun b => [b,false])

theorem data_bits (idx : Fin (L+1)→Option (Fin (W+1))) (u : List Bool) :
    run (backwards (table idx)) (data (blank W)) (reverseTokens u)=data (readMask (W+1) u) := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    have E : reverseTokens (v++[b])=reverseTokens v++[b,false] := by simp [reverseTokens]
    rw [E,run_append,ih,read_after_bit]
    change predBit idx false (predBit idx b (data (readMask (W+1) v)))=_
    cases b <;> simp [pred_data,pred_half,pred_halfOne]

def Reach (idx : Fin (L+1)→Option (Fin (W+1))) (P : Pool L W) : Prop :=
  ∃ u, run (backwards (table idx)) (backwards (table idx)).start u=P

theorem Reach.extend (idx : Fin (L+1)→Option (Fin (W+1))) (P : Pool L W)
    (h : Reach idx P) (b : Bool) : Reach idx (predBit idx b P) := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨u++[b],by rw [run_append]; rfl⟩

theorem every_data (idx : Fin (L+1)→Option (Fin (W+1))) (M : Mask W) :
    Reach idx (data M) := by
  obtain ⟨u,_,e⟩ := all_masks_at_width (W+1) M
  exact ⟨[true,true,true]++reverseTokens u,by rw [run_append,data_seed,data_bits,e]⟩

theorem every_half (idx : Fin (L+1)→Option (Fin (W+1))) (M : Mask W) (b : Bool) :
    Reach idx (if b then halfOne M else halfData (shift M false)) := by
  rw [←pred_data idx M b]
  exact Reach.extend idx _ (every_data idx M) b

theorem every_query (idx : Fin (L+1)→Option (Fin (W+1))) (M : Mask W) :
    Reach idx (query M) := by
  have rr : Reach idx (halfOne M) := every_half idx M true
  have s := Reach.extend idx _ rr true
  simpa [pred_halfOne] using s

theorem support_bound {L : ℕ} (T : Finset (Fin (L+1))) (x : ℕ) (h : x∈plusOne (support T)) :
    x≤L+1 := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp h
  exact Nat.add_le_add_right (SharedReverseSimulation.support_bound T y hy) _

theorem run_unary (idx : Fin (L+1)→Option (Fin (W+1))) (S : Finset ℕ)
    (bound : ∀ i∈S, i≤L+1) (j : ℕ) :
    run (backwards (table idx)) (unary S) (List.replicate j false) =
      unary (strip S j) := by
  induction j generalizing S with
  | zero =>
    change unary S=unary (strip S 0)
    congr 1
    ext x
    simp [mem_strip_iff]
  | succ j ih =>
    rw [List.replicate_succ]
    change run (backwards (table idx)) (predBit idx false (unary S)) _=_
    rw [pred_unary idx S bound]
    simp only [Bool.false_eq_true,if_false]
    have sub : ∀ i∈strip S 1, i≤L+1 := by
      intro i hi
      have H := bound _ ((mem_strip_iff _ _ _).mp hi)
      omega
    rw [ih _ sub,strip_add,Nat.add_comm]

theorem every_tail (T : Finset (Fin (L+1))) (card : T.card=W+1) (S : Finset ℕ)
    (placed : ∃ j, SharedSelectorSupports.placed (plusOne (support T)) S j) :
    Reach (selectorIndex T card) (unary S) := by
  let idx := selectorIndex T card
  obtain ⟨U,hU,j,e⟩ := (exact_reachable (plusOne (support T)) S).mpr placed
  have no0 : 0∉U := fun h => zero_not_plusOne _ (hU h)
  have Ueq : plusOne (strip U 1)=U := by
    ext x
    cases x with
    | zero => simp [zero_not_plusOne,no0]
    | succ k => rw [mem_plusOne,mem_strip_iff]
  have sub : strip U 1⊆support T := fun x hx =>
    (mem_plusOne _ _).mp (hU ((mem_strip_iff _ _ _).mp hx))
  obtain ⟨M,m⟩ := SharedReverseSimulation.select_surj T card (strip U 1) sub
  obtain ⟨u,hu⟩ := every_query idx M
  refine ⟨(u++[true])++List.replicate j false,?_⟩
  rw [run_append,run_append,hu]
  change run (backwards (table idx)) (predBit idx true (query M)) _=_
  simp only [pred_query,if_true]
  rw [m,Ueq,run_unary idx U (fun x hx => support_bound T x (hU hx)),e]


inductive Mode (T : Finset (Fin (L+1))) : Pool L W → Prop
  | start (i : Fin 3) : Mode T {boot i}
  | stop (i : Fin 4) : Mode T {.guard i.castSucc}
  | dead : Mode T ∅
  | data (M : Mask W) : Mode T (GuardedReversePhases.data M)
  | half0 (M : Mask W) : Mode T (halfData (shift M false))
  | half1 (M : Mask W) : Mode T (halfOne M)
  | query (M : Mask W) : Mode T (GuardedReversePhases.query M)
  | unary (S : Finset ℕ) (j : ℕ) (h : SharedSelectorSupports.placed (plusOne (support T)) S j) :
      Mode T (GuardedReversePhases.unary S)

theorem mode_step (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (P : Pool L W) (p : Mode T P) (b : Bool) : Mode T (predBit (selectorIndex T card) b P) := by
  cases p with
  | start i =>
    rw [pred_boot]
    cases b
    · exact Mode.dead
    · simp only [if_true]
      split
      · exact Mode.start _
      · exact Mode.data _
  | stop i =>
    rw [pred_final_guard]
    cases b
    · exact Mode.dead
    · simp only [if_true]
      split
      next h =>
        exact Mode.stop ⟨i.val-1,by omega⟩
      · exact Mode.dead
  | dead => exact Mode.dead
  | data M =>
    rw [pred_data]
    cases b
    · exact Mode.half0 _
    · exact Mode.half1 _
  | half0 M =>
    rw [pred_half]
    cases b
    · exact Mode.data _
    · exact Mode.dead
  | half1 M =>
    rw [pred_halfOne]
    cases b
    · exact Mode.data _
    · exact Mode.query _
  | query M =>
    rw [pred_query]
    cases b
    · exact Mode.query _
    · simp only [if_true]
      refine Mode.unary _ 0 ?_
      intro x hx
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      rw [Nat.add_zero, mem_plusOne]
      exact SharedReverseSimulation.select_subset T card M ha
  | unary S j h =>
    have bound : ∀ i∈S, i≤L+1 := fun i hi => by
      have H := support_bound T _ (h i hi)
      omega
    rw [pred_unary _ _ bound]
    cases b
    · simp only [Bool.false_eq_true,if_false]
      refine Mode.unary _ (j+1) ?_
      intro i hi
      simpa [Nat.add_assoc,Nat.add_comm 1 j] using h (i+1) ((mem_strip_iff _ _ _).mp hi)
    · simp only [if_true]
      split
      · exact Mode.stop 3
      · exact Mode.dead

theorem mode_run (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (u : List Bool) (P : Pool L W) (h : Mode T P) :
    Mode T (run (backwards (table (selectorIndex T card))) P u) := by
  induction u generalizing P with
  | nil => exact h
  | cons b u ih => exact ih _ (mode_step T card P h b)

theorem every_stop (T : Finset (Fin (L+1))) (card : T.card=W+1) (last : Fin.last L∈T)
    (i : Fin 4) : Reach (selectorIndex T card) {.guard i.castSucc} := by
  let idx := selectorIndex T card
  have l : (L+1)∈plusOne (support T) :=
    Finset.mem_image.mpr ⟨L,Finset.mem_image.mpr ⟨Fin.last L,last,rfl⟩,rfl⟩
  have h0 : SharedSelectorSupports.placed (plusOne (support T)) {0} (L+1) := by
    intro z h
    obtain rfl := Finset.mem_singleton.mp h
    simpa using l
  have H := every_tail T card {0} ⟨L+1,h0⟩
  have orig := Reach.extend idx _ H true
  have g3 : Reach idx ({.guard (3 : Fin 4).castSucc} : Pool L W) := by
    have bnd : ∀ i∈({0} : Finset ℕ), i≤L+1 := by simp
    rw [pred_unary idx {0} bnd] at orig
    simpa using orig
  have g2 := Reach.extend idx _ g3 true
  rw [pred_final_guard] at g2
  have g2' : Reach idx ({.guard (2 : Fin 4).castSucc} : Pool L W) := by simpa using g2
  have g1 := Reach.extend idx _ g2' true
  rw [pred_final_guard] at g1
  have g1' : Reach idx ({.guard (1 : Fin 4).castSucc} : Pool L W) := by simpa using g1
  have g0 := Reach.extend idx _ g1' true
  rw [pred_final_guard] at g0
  fin_cases i
  · simpa using g0
  · exact g1'
  · exact g2'
  · exact g3

theorem exact_phases (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) (P : Pool L W) :
    Reach (selectorIndex T card) P ↔ Mode T P := by
  let idx := selectorIndex T card
  constructor
  · rintro ⟨u,rfl⟩
    exact mode_run T card u {boot 0} (Mode.start 0)
  · intro h
    cases h with
    | start i => exact ⟨_,boot_run idx i⟩
    | stop i => exact every_stop T card last i
    | dead =>
      refine ⟨[false],?_⟩
      change predBit idx false {boot 0}=_
      simp [pred_boot]
    | data M => exact every_data idx M
    | half0 M => exact every_half idx M false
    | half1 M => exact every_half idx M true
    | query M => exact every_query idx M
    | unary S j h => exact every_tail T card S ⟨j,h⟩

end GuardedReversePhases
#print axioms GuardedReversePhases.exact_phases
