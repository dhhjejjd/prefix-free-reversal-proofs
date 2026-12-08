import ReversalFormal.GuardedReversePhases
import Mathlib.Data.Set.Card.Arithmetic

namespace GuardedReverseCount
open scoped BigOperators Function
open PairCodeMachine GuardedSelectorMachine GuardedReversePhases
open SharedReverseSimulation (backwards backwards_language backwards_injective Mask blank support)
open SharedReverseQuotients (reached residuals_reached)
open SharedForwardMinimal (selectorIndex selectorIndex_hit)
open SharedRollingMask
open PairCodeResiduals (residuals)
open BifixPaddingResiduals (quo)

variable {L W : ℕ}

def good (T : Finset (Fin (L+1))) : Set (Finset ℕ) :=
  {S | S≠∅ ∧ ∃ j, SharedSelectorSupports.placed (plusOne (support T)) S j}

theorem good_bound {T : Finset (Fin (L+1))} {S : Finset ℕ} (h : S∈good T) :
    ∀ i∈S, i≤L+1 := by
  obtain ⟨_,j,hj⟩ := h
  intro i hi
  have E := support_bound T _ (hj i hi)
  omega

theorem inj_data : Function.Injective (data (L:=L) (W:=W)) := by
  intro M N e
  funext i
  have E := Set.ext_iff.mp e (.read i)
  change M i=true ↔ N i=true at E
  simpa using E

theorem inj_half : Function.Injective (halfData (L:=L) (W:=W)) := by
  intro M N e
  funext i
  have E := Set.ext_iff.mp e (.half i)
  change M i=true ↔ N i=true at E
  simpa using E

theorem inj_halfOne : Function.Injective (halfOne (L:=L) (W:=W)) := by
  intro M N e
  funext i
  have E := Set.ext_iff.mp e (.mid i)
  change (False ∨ M i=true) ↔ (False ∨ N i=true) at E
  simpa using E

theorem inj_query : Function.Injective (query (L:=L) (W:=W)) := by
  intro M N e
  funext i
  have E := Set.ext_iff.mp e (.addr i)
  change M i=true ↔ N i=true at E
  simpa using E

theorem inj_unary (S U : Finset ℕ) (bS : ∀ i∈S, i≤L+1) (bU : ∀ i∈U, i≤L+1)
    (e : unary (L:=L) (W:=W) S=unary U) : S=U := by
  ext i
  cases i with
  | zero => simpa [unary] using Set.ext_iff.mp e (.guard 4)
  | succ k =>
    by_cases h : k≤L
    · exact Set.ext_iff.mp e (.sel ⟨k,Nat.lt_succ_of_le h⟩)
    · have nS : k+1∉S := fun ez => h (by have := bS _ ez; omega)
      have nU : k+1∉U := fun ez => h (by have := bU _ ez; omega)
      simp [nS,nU]

@[simp] theorem query_blank : query (L:=L) (blank W)=∅ := by ext q; cases q <;> simp [query,blank]
@[simp] theorem unary_empty : unary (L:=L) (W:=W) ∅=∅ := by ext q; cases q <;> simp [unary]

def b0 : Set (Pool L W) := Set.range (fun i : Fin 3 => {boot i})
def b1 : Set (Pool L W) := Set.range (fun i : Fin 4 => {.guard i.castSucc})
def b2 : Set (Pool L W) := Set.range data
def b3 : Set (Pool L W) := halfData '' {M : Mask W | M 0=false}
def b4 : Set (Pool L W) := Set.range halfOne
def b5 : Set (Pool L W) := query '' {blank W}ᶜ
def b6 (T : Finset (Fin (L+1))) : Set (Pool L W) := unary '' good T
def b7 : Set (Pool L W) := {∅}

noncomputable def classify (P : Pool L W) : Fin 8 := by
  classical
  exact if (∃ i : Fin 3, boot i∈P) then 0
    else if (∃ i : Fin 4, State.guard i.castSucc∈P) then 1
    else if .tail∈P then 2
    else if .tailHalf∈P then (if State.half 0∈P then 4 else 3)
    else if (∃ i, State.addr i∈P) then 5
    else if (.guard 4∈P ∨ ∃ i, State.sel i∈P) then 6 else 7

def families (T : Finset (Fin (L+1))) : Fin 8→Set (Pool L W) :=
  ![b0,b1,b2,b3,b4,b5,b6 T,b7]

private theorem boot_not_guard (i : Fin 3) (j : Fin 5) :
    (boot i : State L W) ≠ State.guard j := by fin_cases i <;> simp [boot]

private theorem boot_not_tail (i : Fin 3) :
    (boot i : State L W) ≠ State.tail := by fin_cases i <;> simp [boot]

private theorem boot_not_read (i : Fin 3) (j : Fin (W+1)) :
    (boot i : State L W) ≠ State.read j := by fin_cases i <;> simp [boot]

theorem classify_family (T : Finset (Fin (L+1))) (i : Fin 8) (P : Pool L W)
    (h : P∈families T i) : classify P=i := by
  classical
  fin_cases i
  · obtain ⟨j,rfl⟩ := (show P∈b0 from h)
    simp [classify,show ∃ i : Fin 3, (boot i : State L W)∈({boot j}:Pool L W) from ⟨j,rfl⟩]
  · obtain ⟨j,rfl⟩ := (show P∈b1 from h)
    have a : ¬∃ i : Fin 3, (boot i : State L W)∈({State.guard j.castSucc}:Pool L W) := by
      rintro ⟨i,e⟩
      exact boot_not_guard i j.castSucc e
    have b : ∃ i : Fin 4, (State.guard i.castSucc : State L W)∈{State.guard j.castSucc} := ⟨j,Set.mem_singleton _⟩
    simp only [classify,if_neg a,if_pos b]; rfl
  · obtain ⟨M,rfl⟩ := (show P∈b2 from h)
    have a : ¬∃ i : Fin 3, (boot i : State L W)∈data M := by
      rintro ⟨i,e⟩
      fin_cases i <;> simp [data,boot] at e
    simp only [classify,if_neg a]
    simp [data]
  · obtain ⟨M,b,rfl⟩ := (show P∈b3 from h)
    have a : ¬∃ i : Fin 3, (boot i : State L W)∈halfData M := by
      rintro ⟨i,e⟩
      fin_cases i <;> simp [halfData,boot] at e
    have bb : (State.half 0 : State L W)∉halfData M := by
      change M 0≠true
      simp [show M 0=false from b]
    simp only [classify,if_neg a,if_neg bb]
    simp [halfData]
  · obtain ⟨M,rfl⟩ := (show P∈b4 from h)
    have a : ¬∃ i : Fin 3, (boot i : State L W)∈halfOne M := by
      rintro ⟨i,e⟩
      fin_cases i <;> simp [halfOne,halfData,boot] at e
    simp only [classify,if_neg a]
    simp [halfOne,halfData,shift]
  · obtain ⟨M,ne,rfl⟩ := (show P∈b5 from h)
    have a : ¬∃ i : Fin 3, (boot i : State L W)∈query M := by
      rintro ⟨i,e⟩
      fin_cases i <;> simp [query,boot] at e
    have b : ∃ i, (State.addr i : State L W)∈query M := by
      by_contra! e
      apply ne
      funext i
      have E := e i
      change M i≠true at E
      exact Bool.eq_false_iff.mpr E
    simp only [classify,if_neg a,if_pos b]
    simp [query]
  · obtain ⟨S,hg,rfl⟩ := (show P∈b6 T from h)
    have a : ¬∃ i : Fin 3, (boot i : State L W)∈unary S := by
      rintro ⟨i,e⟩
      fin_cases i <;> simp [unary,boot] at e
    have b : ¬∃ i : Fin 4, (State.guard i.castSucc : State L W)∈unary S := by
      rintro ⟨i,e⟩
      change i.val=4 ∧ 0∈S at e
      have := i.isLt
      omega
    have c : (State.guard 4 : State L W)∈unary S ∨ ∃ i, (State.sel i : State L W)∈unary S := by
      obtain ⟨z,hz⟩ := Finset.nonempty_iff_ne_empty.mpr hg.1
      cases z with
      | zero => exact Or.inl ⟨rfl,hz⟩
      | succ z => exact Or.inr ⟨⟨z,by have := good_bound hg _ hz; omega⟩,hz⟩
    simp only [classify,if_neg a,if_neg b,if_pos c]
    simp [unary]
  · obtain rfl : P=∅ := h
    simp [classify]

theorem parties (T : Finset (Fin (L+1))) :
    ({P : Pool L W | Mode T P}) = ⋃ i, families T i := by
  ext P
  simp only [Set.mem_setOf_eq,Set.mem_iUnion]
  constructor
  · intro h
    cases h with
    | start i => exact ⟨0,⟨i,rfl⟩⟩
    | stop i => exact ⟨1,⟨i,rfl⟩⟩
    | dead => exact ⟨7,rfl⟩
    | data M => exact ⟨2,⟨M,rfl⟩⟩
    | half0 M => exact ⟨3,⟨shift M false,by simp [shift],rfl⟩⟩
    | half1 M => exact ⟨4,⟨M,rfl⟩⟩
    | query M =>
      by_cases e : M=blank W
      · rw [e,query_blank]
        exact ⟨7,rfl⟩
      · exact ⟨5,⟨M,e,rfl⟩⟩
    | unary S j h =>
      by_cases e : S=∅
      · rw [e,unary_empty]
        exact ⟨7,rfl⟩
      · exact ⟨6,⟨S,⟨e,j,h⟩,rfl⟩⟩
  · rintro ⟨i,h⟩
    fin_cases i
    · obtain ⟨j,rfl⟩ := (show P∈b0 from h)
      exact Mode.start j
    · obtain ⟨j,rfl⟩ := (show P∈b1 from h)
      exact Mode.stop j
    · obtain ⟨M,rfl⟩ := (show P∈b2 from h)
      exact Mode.data M
    · obtain ⟨M,e,rfl⟩ := (show P∈b3 from h)
      obtain ⟨N,rfl⟩ := (Set.ext_iff.mp (shift_image W false) M).mpr e
      exact Mode.half0 N
    · obtain ⟨M,rfl⟩ := (show P∈b4 from h)
      exact Mode.half1 M
    · obtain ⟨M,_,rfl⟩ := (show P∈b5 from h)
      exact Mode.query M
    · obtain ⟨S,⟨_,j,hplace⟩,rfl⟩ := (show P∈b6 T from h)
      exact Mode.unary S j hplace
    · obtain rfl : P=∅ := h
      exact Mode.dead

theorem mode_ncard (T : Finset (Fin (L+1))) :
    ({P : Pool L W | Mode T P}).ncard = 7*2^W+(good T).ncard+7 := by
  classical
  have dis : Pairwise (Disjoint on families (W:=W) T) := by
    intro i j ne
    exact Set.disjoint_left.mpr (fun x hi hj => ne ((classify_family T i x hi).symm.trans (classify_family T j x hj)))
  have s0 : (b0 : Set (Pool L W)).ncard=3 := by
    rw [b0,Set.ncard_range_of_injective]
    · simp
    · intro i j e
      have h : (boot i : State L W)=boot j := Set.singleton_injective e
      fin_cases i <;> fin_cases j <;> simp [boot] at h ⊢
  have s1 : (b1 : Set (Pool L W)).ncard=4 := by
    rw [b1,Set.ncard_range_of_injective]
    · simp
    · intro i j e
      have h : (State.guard i.castSucc : State L W)=.guard j.castSucc := Set.singleton_injective e
      simpa using h
  have s2 : (b2 : Set (Pool L W)).ncard=2^(W+1) := by
    rw [b2,Set.ncard_range_of_injective inj_data]
    simp [Nat.card_eq_fintype_card]
  have s3 : (b3 : Set (Pool L W)).ncard=2^W := by
    rw [b3,Set.ncard_image_of_injective _ inj_half,← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
    exact first_slice_count W false
  have s4 : (b4 : Set (Pool L W)).ncard=2^(W+1) := by
    rw [b4,Set.ncard_range_of_injective inj_halfOne]
    simp [Nat.card_eq_fintype_card]
  have s5 : (b5 : Set (Pool L W)).ncard+1=2^(W+1) := by
    rw [b5,Set.ncard_image_of_injective _ inj_query]
    simpa [Nat.add_comm,Nat.card_eq_fintype_card] using
      (Set.ncard_add_ncard_compl ({blank W} : Set (Mask W)))
  have s6 : (b6 (W:=W) T).ncard=(good T).ncard := by
    rw [b6,Set.ncard_image_of_injOn]
    intro S hS U hU eq
    exact inj_unary S U (good_bound hS) (good_bound hU) eq
  rw [parties,Set.ncard_iUnion_of_finite (fun _ => Set.toFinite _) dis,finsum_eq_sum_of_fintype]
  simp [families,Fin.sum_univ_succ,b7,s0,s1,s2,s3,s4,s6]
  rw [pow_succ] at s5 ⊢
  omega

/-- The exact reversal count is certified from reachability and
distinguishability of subsets under the actual guarded binary table. -/
theorem guard_reverse_exact (T : Finset (Fin (L+1))) (card : T.card=W+1) (last : Fin.last L∈T) :
    (residuals (List.reverse '' lang (table (selectorIndex T card)))).ncard =
      7*2^W+(good T).ncard+7 := by
  rw [←backwards_language]
  let M := backwards (table (selectorIndex T card))
  have eq : residuals (lang M) = rightLang M '' {P | Mode T P} := by
    ext R
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,(exact_phases T card last _).mp ⟨u,rfl⟩,(quo_lang M u).symm⟩
    · rintro ⟨P,hP,rfl⟩
      obtain ⟨u,hu⟩ := (exact_phases T card last P).mpr hP
      exact ⟨u,(quo_lang M u).trans (congrArg (rightLang M) hu)⟩
  have acc := GuardedSelectorMachine.accessible (selectorIndex T card) (selectorIndex_hit T card)
  change (residuals (lang M)).ncard=_
  rw [eq,Set.ncard_image_of_injective _ (backwards_injective _ acc),mode_ncard]

end GuardedReverseCount
#print axioms GuardedReverseCount.guard_reverse_exact
