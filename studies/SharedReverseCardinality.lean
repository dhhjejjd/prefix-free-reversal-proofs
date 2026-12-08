import ReversalFormal.SharedReverseQuotients

namespace SharedReverseCardinality
open PairCodeMachine PairCodeResiduals BifixPaddingResiduals
open SharedForwardSignatures SharedForwardMinimal SharedReverseSimulation SharedReverseQuotients
open SharedRollingMask SharedUnaryTail

variable {L W : ℕ}
abbrev Pool (L W : ℕ) := Set (State L W)
abbrev Sig (L W : ℕ) := Pool L W × Pool L W

theorem data_inj : Function.Injective (data (L:=L) (W:=W)) := by
  intro M N h
  funext i
  have e := Set.ext_iff.mp h (.read i)
  change (M i=true ↔ N i=true) at e
  simpa using e

theorem query_inj : Function.Injective (query (L:=L) (W:=W)) := by
  intro M N h
  funext i
  have e := Set.ext_iff.mp h (.addr i)
  change (M i=true ↔ N i=true) at e
  simpa using e

@[simp] theorem query_blank : query (L:=L) (blank W) = ∅ := by
  ext q
  cases q <;> simp [query,blank]

@[simp] theorem unary_empty : unary (L:=L) (W:=W) ∅ = ∅ := by
  ext q
  cases q <;> simp [unary]

theorem unary_eq {S U : Finset ℕ} (hS : ∀ x∈S, x≤L) (hU : ∀ x∈U, x≤L)
    (eq : unary (L:=L) (W:=W) S = unary U) : S=U := by
  ext x
  by_cases e : x≤L
  · exact Set.ext_iff.mp eq (.selector ⟨x,Nat.lt_succ_of_le e⟩)
  · exact iff_of_false (fun h => e (hS x h)) (fun h => e (hU x h))

theorem placed_bound (T : Finset (Fin (L+1))) {S : Finset ℕ} (h : tailPlacement T S) :
    ∀ x∈S, x≤L := by
  obtain ⟨j,hj⟩ := h
  intro x hx
  have := support_bound T _ (hj _ hx)
  omega

def good (T : Finset (Fin (L+1))) : Set (Finset ℕ) :=
  {S | tailPlacement T S ∧ S≠∅}

theorem good_finite (T : Finset (Fin (L+1))) : (good T).Finite := by
  apply ((Finset.range (L+1)).powerset.finite_toSet).subset
  intro S h
  exact Finset.mem_powerset.mpr (fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (placed_bound T h.1 x hx)))

noncomputable def kind (P : Pool L W) : ℕ := by
  classical
  exact if .tail∈P then 1 else if .final∈P then 2 else if .start∈P then 3
    else if (∃ i, State.addr i∈P) then 4 else if (∃ i, State.selector i∈P) then 5 else 0

@[simp] theorem kind_empty : kind (∅ : Pool L W) = 0 := by simp [kind]
@[simp] theorem kind_final : kind ({.final} : Pool L W) = 2 := by simp [kind]
@[simp] theorem kind_start : kind ({.start} : Pool L W) = 3 := by simp [kind]
@[simp] theorem kind_data (M : Mask W) : kind (data (L:=L) M) = 1 := by simp [kind,data]

theorem kind_query {M : Mask W} (h : M≠blank W) : kind (query (L:=L) M) = 4 := by
  have e : ∃ i, M i=true := by
    by_contra! n
    exact h (funext (fun i => Bool.eq_false_iff.mpr (n i)))
  simp [kind,query,e]

theorem kind_unary {S : Finset ℕ} (hS : ∀ x∈S, x≤L) (hn : S≠∅) :
    kind (unary (L:=L) (W:=W) S) = 5 := by
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  have e : ∃ j : Fin (L+1), j.val∈S := ⟨⟨i,Nat.lt_succ_of_le (hS i hi)⟩,hi⟩
  simp [kind,unary,e]

private theorem disjoint_kind {s t : Set (Pool L W)} {i j : ℕ}
    (hs : ∀ x∈s, kind x=i) (ht : ∀ x∈t, kind x=j) (ne : i≠j) :
    Disjoint s t := Set.disjoint_left.mpr fun x hx hy => ne ((hs x hx).symm.trans (ht x hy))

def B0 : Set (Pool L W) := {∅}
def B1 : Set (Pool L W) := Set.range data
def B2 : Set (Pool L W) := {{.final}}
def B3 : Set (Pool L W) := {{.start}}
def B4 : Set (Pool L W) := query '' ({blank W}ᶜ : Set (Mask W))
def B5 (T : Finset (Fin (L+1))) : Set (Pool L W) := unary '' good T

theorem phases_set (T : Finset (Fin (L+1))) :
    ({P : Pool L W | phase T P}) = ((((B0 ∪ B1) ∪ B2) ∪ B3) ∪ B4) ∪ B5 T := by
  ext P
  change phase T P ↔ _
  simp only [Set.mem_union,B0,B1,B2,B3,B4,B5,Set.mem_singleton_iff,
    Set.mem_range,Set.mem_image,Set.mem_compl_iff]
  constructor
  · rintro (rfl|rfl|rfl|⟨M,rfl⟩|⟨M,rfl⟩|⟨S,j,h,rfl⟩)
    · tauto
    · tauto
    · tauto
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨_,rfl⟩))))
    · by_cases e : M=blank W
      · subst M
        rw [query_blank]
        tauto
      · exact Or.inl (Or.inr ⟨_,e,rfl⟩)
    · by_cases e : S=∅
      · subst S
        rw [unary_empty]
        tauto
      · exact Or.inr ⟨_,⟨⟨j,h⟩,e⟩,rfl⟩
  · rintro (((((rfl|⟨M,rfl⟩)|rfl)|rfl)|⟨M,_,rfl⟩)|⟨S,⟨⟨j,h⟩,_⟩,rfl⟩)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M,rfl⟩)))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M,rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨S,j,h,rfl⟩))))

theorem count_boundary (T : Finset (Fin (L+1))) :
    ({P : Pool L W | phase T P}).ncard = 2^(W+2) + (good T).ncard + 2 := by
  classical
  have k0 : ∀ x∈(B0 : Set (Pool L W)), kind x=0 := by simp [B0]
  have k1 : ∀ x∈(B1 : Set (Pool L W)), kind x=1 := by rintro _ ⟨M,rfl⟩; simp
  have k2 : ∀ x∈(B2 : Set (Pool L W)), kind x=2 := by simp [B2]
  have k3 : ∀ x∈(B3 : Set (Pool L W)), kind x=3 := by simp [B3]
  have k4 : ∀ x∈(B4 : Set (Pool L W)), kind x=4 := by rintro _ ⟨M,h,rfl⟩; exact kind_query h
  have k5 : ∀ x∈(B5 (W:=W) T), kind x=5 := by
    rintro _ ⟨S,h,rfl⟩
    exact kind_unary (placed_bound T h.1) h.2
  have c4 : ((B4 : Set (Pool L W))).ncard + 1=2^(W+1) := by
    rw [B4,Set.ncard_image_of_injective _ query_inj]
    simpa [Nat.add_comm,Nat.card_eq_fintype_card] using
      (Set.ncard_add_ncard_compl ({blank W} : Set (Mask W)))
  have c1 : ((B1 : Set (Pool L W))).ncard=2^(W+1) := by
    rw [B1,←Set.image_univ,Set.ncard_image_of_injective _ data_inj]
    simp [Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fun]
  have c5 : (B5 (W:=W) T).ncard = (good T).ncard := by
    rw [B5,Set.ncard_image_of_injOn]
    intro S hS U hU E
    exact unary_eq (placed_bound T hS.1) (placed_bound T hU.1) E
  rw [phases_set,
    Set.ncard_union_eq (s:=(((B0 ∪ B1) ∪ B2) ∪ B3) ∪ B4) (t:=B5 T)
      (by simp only [Set.disjoint_union_left]; exact ⟨⟨⟨⟨disjoint_kind k0 k5 (by decide),disjoint_kind k1 k5 (by decide)⟩,
        disjoint_kind k2 k5 (by decide)⟩,disjoint_kind k3 k5 (by decide)⟩,disjoint_kind k4 k5 (by decide)⟩),
    Set.ncard_union_eq (s:=((B0 ∪ B1) ∪ B2) ∪ B3) (t:=B4)
      (by simp only [Set.disjoint_union_left]; exact ⟨⟨⟨disjoint_kind k0 k4 (by decide),
        disjoint_kind k1 k4 (by decide)⟩,disjoint_kind k2 k4 (by decide)⟩,disjoint_kind k3 k4 (by decide)⟩),
    Set.ncard_union_eq (s:=(B0 ∪ B1) ∪ B2) (t:=B3)
      (by simp only [Set.disjoint_union_left]; exact ⟨⟨disjoint_kind k0 k3 (by decide),
        disjoint_kind k1 k3 (by decide)⟩,disjoint_kind k2 k3 (by decide)⟩),
    Set.ncard_union_eq (s:=B0 ∪ B1) (t:=B2)
      (by simp only [Set.disjoint_union_left]; exact ⟨disjoint_kind k0 k2 (by decide),disjoint_kind k1 k2 (by decide)⟩),
    Set.ncard_union_eq (disjoint_kind k0 k1 (by decide)), c1, c5]
  simp [B0,B2,B3]
  rw [show W+2=(W+1)+1 by omega,pow_succ]
  omega


theorem select_inj (T : Finset (Fin (L+1))) (card : T.card=W+1) :
    Function.Injective (select (selectorIndex T card)) := by
  let idx := selectorIndex T card
  intro M N e
  funext j
  obtain ⟨i,hi⟩ := selectorIndex_hit T card j
  have test (P : Mask W) : i.val ∈ select idx P ↔ P j = true := by
    rw [mem_select]
    constructor
    · rintro ⟨a,he,h⟩
      have eq : a=i := Fin.ext he
      subst a
      simpa [idx,hi] using h
    · intro h
      exact ⟨i,rfl,by simpa [idx,hi] using h⟩
  have k : i.val∈select idx M ↔ i.val∈select idx N := by
    change i.val∈select (selectorIndex T card) M ↔ i.val∈select (selectorIndex T card) N
    rw [e]
  simpa using (test M).symm.trans (k.trans (test N))

theorem select_blank (idx : Fin (L+1) → Option (Fin (W+1))) :
    select idx (blank W)=∅ := by
  ext x
  rw [mem_select]
  simp only [Finset.notMem_empty,iff_false,not_exists]
  rintro i ⟨_,h⟩
  cases e : idx i <;> simp [blank,e] at h

theorem advance_blank : advance (blank W)=blank W := by
  funext i
  by_cases h : i.val<W <;> simp [advance,blank,h]

theorem tail_pair_live {S : Finset ℕ} (bound : ∀ x∈S, x≤L) (hn : S≠∅) :
    ((unary (strip S 1),finish S) : Sig L W) ≠ (∅,∅) := by
  intro e
  have e1 := congrArg Prod.fst e
  change unary (L:=L) (W:=W) (strip S 1)=∅ at e1
  rw [← unary_empty (L:=L) (W:=W)] at e1
  have strip0 := unary_eq (strip_bound bound) (by simp) e1
  have e2 := congrArg Prod.snd e
  change finish S=(∅ : Pool L W) at e2
  have h0 : 0∉S := by
    intro h
    simp [finish,h] at e2
  apply hn
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  cases i with
  | zero => exact h0 hi
  | succ i =>
    have hx : i∈strip S 1 := (mem_strip_iff _ _ _).mpr hi
    simpa [strip0] using hx

noncomputable def sigKind (p : Sig L W) : ℕ := by
  classical
  exact if kind p.2=1 then 0 else if kind p.1=1 then
    (if State.read 0∈p.1 then 2 else 1)
    else if kind p.2=5 then 3 else 4

def C0 : Set (Sig L W) := {(∅,data (blank W))}
def C1 : Set (Sig L W) :=
  (fun M : Mask W => (data M,∅)) '' {M | M 0=false}
def C2 : Set (Sig L W) :=
  Set.range (fun M : Mask W => (data (shift M true),query M))
def C3 (T : Finset (Fin (L+1))) (card : T.card=W+1) : Set (Sig L W) :=
  (fun M => (query (advance M),unary (select (selectorIndex T card) M))) '' {blank W}ᶜ
def C4 (T : Finset (Fin (L+1))) : Set (Sig L W) :=
  (fun S => (unary (strip S 1),finish S)) '' good T

private theorem live0 : ((∅,data (blank W)) : Sig L W) ≠ (∅,∅) := by
  intro e
  have h := congrArg (kind ∘ Prod.snd) e
  simpa using h

private theorem data_live (M : Mask W) (p : Pool L W) : (data (L:=L) M,p) ≠ (∅,∅) := by
  intro e
  have h := congrArg (kind ∘ Prod.fst) e
  simpa using h

private theorem kind_query_ne_one (M : Mask W) : kind (query (L:=L) M) ≠ 1 := by
  by_cases e : M=blank W
  · simp [e]
  · simp [kind_query e]

private theorem kind_finish_ne (S : Finset ℕ) :
    kind (finish (L:=L) (W:=W) S) ≠ 1 ∧ kind (finish (L:=L) (W:=W) S) ≠ 5 := by
  by_cases e : 0∈S <;> simp [finish,e]

private theorem kind_unary_ne_one (S : Finset ℕ) (b : ∀ x∈S, x≤L) :
    kind (unary (L:=L) (W:=W) S) ≠ 1 := by
  by_cases e : S=∅
  · simp [e]
  · simp [kind_unary b e]

private theorem C3_selected (T : Finset (Fin (L+1))) (card : T.card=W+1) (M : Mask W)
    (h : M≠blank W) : select (selectorIndex T card) M≠∅ := by
  intro e
  apply h (select_inj T card (e.trans (select_blank _).symm))

theorem live_sig_set (T : Finset (Fin (L+1))) (card : T.card=W+1) :
    ({p : Sig L W | sigPhase T card p} \ {(∅,∅)}) =
      (((C0 ∪ C1) ∪ C2) ∪ C3 T card) ∪ C4 T := by
  ext p
  simp only [Set.mem_sdiff,Set.mem_setOf_eq,Set.mem_singleton_iff,Set.mem_union,
    C0,C1,C2,C3,C4,Set.mem_image,Set.mem_range,Set.mem_compl_iff]
  constructor
  · rintro ⟨(rfl|rfl|⟨M,rfl⟩|⟨M,rfl⟩|⟨M,rfl⟩|⟨S,h,rfl⟩),live⟩
    · exact (live rfl).elim
    · tauto
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_,by simp [shift],rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨_,rfl⟩))
    · by_cases e : M=blank W
      · subst M
        simp [select_blank,advance_blank] at live
      · exact Or.inl (Or.inr ⟨_,e,rfl⟩)
    · by_cases e : S=∅
      · subst S
        have h : strip ∅ 1=∅ := by ext x; simp [mem_strip_iff]
        simp [finish,h] at live
      · exact Or.inr ⟨S,⟨h,e⟩,rfl⟩
  · rintro ((((rfl|⟨M,b,rfl⟩)|⟨M,rfl⟩)|⟨M,e,rfl⟩)|⟨S,⟨h,hs⟩,rfl⟩)
    · exact ⟨Or.inr (Or.inl rfl),live0⟩
    · obtain ⟨N,hN⟩ := (Set.ext_iff.mp (shift_image W false) M).mpr b
      change shift N false=M at hN
      exact ⟨Or.inr (Or.inr (Or.inl ⟨N,by rw [hN]⟩)),data_live M ∅⟩
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨M,rfl⟩))),data_live _ _⟩
    · refine ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨M,rfl⟩)))),?_⟩
      intro eq
      have H := congrArg (kind ∘ Prod.snd) eq
      have b := fun x hx => support_bound T x (select_subset T card M hx)
      simpa [kind_unary b (C3_selected T card M e)] using H
    · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨S,h,rfl⟩)))),
        tail_pair_live (placed_bound T h) hs⟩

theorem count_sig (T : Finset (Fin (L+1))) (card : T.card=W+1) :
    ({p : Sig L W | sigPhase T card p} \ {(∅,∅)}).ncard = 5*2^W+(good T).ncard := by
  classical
  have k0 : ∀ x∈(C0 : Set (Sig L W)), sigKind x=0 := by simp [C0,sigKind]
  have k1 : ∀ x∈(C1 : Set (Sig L W)), sigKind x=1 := by
    rintro _ ⟨M,hM,rfl⟩
    change M 0=false at hM
    have H : State.read 0∉data (L:=L) M := by simp [data,hM]
    simp [sigKind,H]
  have k2 : ∀ x∈(C2 : Set (Sig L W)), sigKind x=2 := by
    rintro _ ⟨M,rfl⟩
    have H : State.read 0∈data (L:=L) (shift M true) := by simp [data,shift]
    simp only [sigKind,kind_query_ne_one,if_false,kind_data,if_true,H]
  have k3 : ∀ x∈C3 T card, sigKind x=3 := by
    rintro _ ⟨M,h,rfl⟩
    have b := fun x hx => support_bound T x (select_subset T card M hx)
    have K : kind (unary (W:=W) (select (selectorIndex T card) M))=5 := kind_unary b (C3_selected T card M h)
    simp [sigKind,K,kind_query_ne_one]
  have k4 : ∀ x∈C4 (W:=W) T, sigKind x=4 := by
    rintro _ ⟨S,h,rfl⟩
    have K := kind_unary_ne_one (W:=W) (strip S 1) (strip_bound (placed_bound T h.1))
    have F := kind_finish_ne (L:=L) (W:=W) S
    simp [sigKind,K,F.1,F.2]
  have disj {s t : Set (Sig L W)} {i j : ℕ}
      (hs : ∀ x∈s, sigKind x=i) (ht : ∀ x∈t, sigKind x=j) (ne : i≠j) :
      Disjoint s t := Set.disjoint_left.mpr fun x hx hy => ne ((hs x hx).symm.trans (ht x hy))
  have c1 : (C1 : Set (Sig L W)).ncard=2^W := by
    rw [C1,Set.ncard_image_of_injective]
    · rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
      exact first_slice_count W false
    · intro M N eq
      exact data_inj (congrArg Prod.fst eq)
  have c2 : (C2 : Set (Sig L W)).ncard=2^(W+1) := by
    rw [C2,←Set.image_univ,Set.ncard_image_of_injective]
    · simp [Nat.card_eq_fintype_card]
    · intro M N eq
      exact query_inj (congrArg Prod.snd eq)
  have c3 : (C3 T card).ncard+1=2^(W+1) := by
    rw [C3,Set.ncard_image_of_injective]
    · simpa [Nat.add_comm,Nat.card_eq_fintype_card] using
        (Set.ncard_add_ncard_compl ({blank W} : Set (Mask W)))
    · intro M N eq
      have b (P : Mask W) : ∀ x∈select (selectorIndex T card) P, x≤L :=
        fun x hx => support_bound T x (select_subset T card P hx)
      exact select_inj T card (unary_eq (b M) (b N) (congrArg Prod.snd eq))
  have c4 : (C4 (W:=W) T).ncard = (good T).ncard := by
    rw [C4,Set.ncard_image_of_injOn]
    intro S hS U hU eq
    apply unary_signature_inj
    apply Prod.ext
    · have e := congrArg Prod.fst eq
      exact unary_eq (strip_bound (placed_bound T hS.1)) (strip_bound (placed_bound T hU.1)) e
    · have e := congrArg Prod.snd eq
      change finish (L:=L) (W:=W) S=finish U at e
      have test (V : Finset ℕ) : (State.start : State L W)∈finish V ↔ 0∈V := by
        by_cases h : 0∈V <;> simp [finish,h]
      apply propext
      change 0∈S ↔ 0∈U
      rw [← test S, ← test U,e]

  rw [live_sig_set,
    Set.ncard_union_eq (s:=((C0 ∪ C1) ∪ C2) ∪ C3 T card) (t:=C4 T)
      (by simp only [Set.disjoint_union_left]; exact ⟨⟨⟨disj k0 k4 (by decide),
        disj k1 k4 (by decide)⟩,disj k2 k4 (by decide)⟩,disj k3 k4 (by decide)⟩),
    Set.ncard_union_eq (s:=(C0 ∪ C1) ∪ C2) (t:=C3 T card)
      (by simp only [Set.disjoint_union_left]; exact ⟨⟨disj k0 k3 (by decide),
        disj k1 k3 (by decide)⟩,disj k2 k3 (by decide)⟩),
    Set.ncard_union_eq (s:=C0 ∪ C1) (t:=C2)
      (by simp only [Set.disjoint_union_left]; exact ⟨disj k0 k2 (by decide),disj k1 k2 (by decide)⟩),
    Set.ncard_union_eq (disj k0 k1 (by decide)), c1,c2,c4]
  simp [C0]
  rw [pow_succ] at c3 ⊢
  omega

/-- End-to-end reversal count for the shared-selector family, stated on
the language recognized by the actual two-bit transition table. -/
theorem exact_shared_reverse_count (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) :
    let B := compiled (table (selectorIndex T card))
    (residuals (List.reverse '' lang B)).ncard = 9*2^W+2*(good T).ncard+2 := by
  dsimp only
  rw [exact_binary_signatures T card last,count_boundary,count_sig]
  rw [show W+2=(W+1)+1 by omega,pow_succ,pow_succ]
  omega

end SharedReverseCardinality
#print axioms SharedReverseCardinality.count_boundary
#print axioms SharedReverseCardinality.exact_shared_reverse_count
