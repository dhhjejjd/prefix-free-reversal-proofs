import ReversalFormal.ShortCodeMachine

namespace ShortForwardCount
open PairCodeMachine ShortCodeMachine ShortCodeResiduals
open PairCodeResiduals (residuals)
open SharedForwardSignatures
open SharedForwardMinimal (selectorIndex selectorIndex_hit original_minimal)
open SharedReverseQuotients (reached)

variable {L W : ℕ}
abbrev St (L W : ℕ) := State L W

def nextAddress (i : Fin (W+1)) : State L W :=
  if hi : i.val<W then .addr (Fin.succ ⟨i.val,hi⟩) else .dead

inductive Kind (W : ℕ)
  | oneStart
  | oneSelector : Fin (W+1) → Kind W
  | oneAddr : Fin (W+1) → Kind W
  | oneRead : Fin W → Kind W
  | oneTail
  | twoStart
  | twoAddr : Fin (W+1) → Kind W
  | twoRead : Fin W → Kind W
  | twoTail
  | threeStart
  | threeLast
  | threeFinal
  deriving DecidableEq

def decode : Kind W → Triple (State L W)
  | .oneStart => (.dead,.dead,.selector 0)
  | .oneSelector i => (.addr i,.dead,.dead)
  | .oneAddr i => (.dead,nextAddress i,.read i)
  | .oneRead i => (.dead,.read i.castSucc,.dead)
  | .oneTail => (.dead,.tail,.final)
  | .twoStart => (.dead,.selector 0,.dead)
  | .twoAddr i => (nextAddress i,.read i,.dead)
  | .twoRead i => (.read i.castSucc,.dead,.dead)
  | .twoTail => (.tail,.final,.dead)
  | .threeStart => (.selector 0,.dead,.dead)
  | .threeLast => (.read (Fin.last W),.dead,.dead)
  | .threeFinal => (.final,.dead,.dead)

theorem decode_inj : Function.Injective (decode (L:=L) (W:=W)) := by
  intro x y h
  cases x <;> cases y <;> simp [decode,Fin.castSucc_ne_last] at h ⊢
  all_goals try simp_all [nextAddress]
  · rcases h with ⟨l,e⟩
    have ee := congrArg Fin.val e
    simp at ee
    omega
  · rcases h with ⟨l,e⟩
    have ee := congrArg Fin.val e
    simp at ee
    omega
  · exact Fin.castSucc_ne_last _ h.symm

theorem decode_live (x : Kind W) : decode (L:=L) x≠(.dead,.dead,.dead) := by
  cases x <;> simp [decode]

theorem forward_sig_cases (idx : Fin (L+1)→Option (Fin (W+1))) (q : State L W) (t : Trie) :
    sig (table idx) .dead q t = (.dead,.dead,.dead) ∨
    ∃ x, decode x=sig (table idx) .dead q t := by
  cases q with
  | start =>
    cases t
    · exact Or.inr ⟨.oneStart,rfl⟩
    · exact Or.inr ⟨.twoStart,rfl⟩
    · exact Or.inr ⟨.threeStart,rfl⟩
  | selector i =>
    cases t with
    | one =>
      cases e : idx i with
      | none => exact Or.inl (by simp [sig,table,A,D,H,e])
      | some j => exact Or.inr ⟨.oneSelector j, by simp [sig,table,A,D,H,e,decode]⟩
    | two => exact Or.inl rfl
    | three => exact Or.inl rfl
  | addr i =>
    cases t
    · exact Or.inr ⟨.oneAddr i,rfl⟩
    · exact Or.inr ⟨.twoAddr i,rfl⟩
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · exact Or.inr ⟨.threeLast,rfl⟩
      · exact Or.inr ⟨.twoRead j,rfl⟩
  | read i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · cases t <;> exact Or.inl rfl
    · cases t
      · exact Or.inr ⟨.oneRead j,rfl⟩
      · exact Or.inr ⟨.twoRead j,rfl⟩
      · exact Or.inl rfl
  | tail =>
    cases t
    · exact Or.inr ⟨.oneTail,rfl⟩
    · exact Or.inr ⟨.twoTail,rfl⟩
    · exact Or.inr ⟨.threeFinal,rfl⟩
  | final => cases t <;> exact Or.inl rfl
  | dead => cases t <;> exact Or.inl rfl

theorem decode_seen (idx : Fin (L+1)→Option (Fin (W+1)))
    (hit : ∀ j, ∃ i, idx i=some j) (x : Kind W) :
    ∃ q : State L W, ∃ t : Trie, decode x=sig (table idx) .dead q t := by
  cases x with
  | oneStart => exact ⟨.start,.one,rfl⟩
  | oneSelector j =>
    obtain ⟨i,h⟩ := hit j
    exact ⟨.selector i,.one,by simp [decode,sig,table,D,A,H,h]⟩
  | oneAddr i => exact ⟨.addr i,.one,rfl⟩
  | oneRead i => exact ⟨.read i.succ,.one,rfl⟩
  | oneTail => exact ⟨.tail,.one,rfl⟩
  | twoStart => exact ⟨.start,.two,rfl⟩
  | twoAddr i => exact ⟨.addr i,.two,rfl⟩
  | twoRead i => exact ⟨.read i.succ,.two,rfl⟩
  | twoTail => exact ⟨.tail,.two,rfl⟩
  | threeStart => exact ⟨.start,.three,rfl⟩
  | threeLast => exact ⟨.addr (Fin.last W),.three,rfl⟩
  | threeFinal => exact ⟨.tail,.three,rfl⟩

theorem signature_set (idx : Fin (L+1)→Option (Fin (W+1)))
    (hit : ∀ j, ∃ i, idx i=some j) :
    trieSigs (table idx) .dead \ {(.dead,.dead,.dead)} = Set.range (decode (L:=L) (W:=W)) := by
  ext s
  constructor
  · rintro ⟨⟨q,_,t,rfl⟩,live⟩
    rcases forward_sig_cases idx q t with e|x
    · exact (live e).elim
    · exact x
  · rintro ⟨x,rfl⟩
    obtain ⟨q,t,h⟩ := decode_seen idx hit x
    exact ⟨⟨q,accessible idx hit q,t,h⟩,decode_live x⟩

def kindEquiv : Kind W ≃
    Fin (W+1) ⊕ Fin (W+1) ⊕ Fin W ⊕ Fin (W+1) ⊕ Fin W ⊕ Fin 7 where
  toFun x := match x with
    | .oneSelector i => .inl i
    | .oneAddr i => .inr (.inl i)
    | .oneRead i => .inr (.inr (.inl i))
    | .twoAddr i => .inr (.inr (.inr (.inl i)))
    | .twoRead i => .inr (.inr (.inr (.inr (.inl i))))
    | .oneStart => .inr (.inr (.inr (.inr (.inr 0))))
    | .oneTail => .inr (.inr (.inr (.inr (.inr 1))))
    | .twoStart => .inr (.inr (.inr (.inr (.inr 2))))
    | .twoTail => .inr (.inr (.inr (.inr (.inr 3))))
    | .threeStart => .inr (.inr (.inr (.inr (.inr 4))))
    | .threeLast => .inr (.inr (.inr (.inr (.inr 5))))
    | .threeFinal => .inr (.inr (.inr (.inr (.inr 6))))
  invFun
    | .inl i => .oneSelector i
    | .inr (.inl i) => .oneAddr i
    | .inr (.inr (.inl i)) => .oneRead i
    | .inr (.inr (.inr (.inl i))) => .twoAddr i
    | .inr (.inr (.inr (.inr (.inl i)))) => .twoRead i
    | .inr (.inr (.inr (.inr (.inr i)))) =>
        ![Kind.oneStart,Kind.oneTail,Kind.twoStart,Kind.twoTail,Kind.threeStart,Kind.threeLast,Kind.threeFinal] i
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with i | (i | (i | (i | (i | i)))) <;> try rfl
    fin_cases i <;> rfl

theorem short_forward_exact (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) :
    (residuals (codeLang (lang (table (selectorIndex T card))))).ncard = L+7*(W+1)+10 := by
  let idx := selectorIndex T card
  have hit := selectorIndex_hit T card
  have acc := accessible idx hit
  have ml := original_minimal idx ((T.orderIsoOfFin card).symm ⟨Fin.last L,last⟩)
    (by simp [idx,selectorIndex,last])
  change (residuals (codeLang (lang (table idx)))).ncard=_
  rw [ShortCodeMachine.count (table idx) .dead (acc .dead) (dead_right idx) ml,
    signature_set idx hit,Set.ncard_range_of_injective decode_inj,
    show reached (table idx)=Set.univ from Set.range_eq_univ.mpr acc,
    Set.ncard_univ,Nat.card_eq_fintype_card,state_count,Nat.card_congr kindEquiv,Nat.card_eq_fintype_card]
  simp
  omega


theorem short_forward_minimum (T : Finset (Fin (L+1))) (card : T.card=W+1)
    (last : Fin.last L∈T) :
    let K := codeLang (lang (table (selectorIndex T card)))
    SharedSpectrumEndToEnd.isMinimum K (L+7*(W+1)+10) ∧
      PairCodeLanguageClass.prefixFree K ∧ BifixPaddingResiduals.suffixFree K := by
  refine ⟨SharedSpectrumEndToEnd.residual_count_is_minimum _ _
    (short_forward_exact T card last) (by omega),?_,?_⟩
  · exact code_pref _ (SharedForwardMinimal.forward_prefix_free _)
  · exact code_suf _ (SharedForwardMinimal.forward_suffix_free _)

end ShortForwardCount
#print axioms ShortForwardCount.short_forward_minimum
