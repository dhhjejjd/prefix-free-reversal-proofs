import ReversalFormal.PureReturnStructure

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions

section Fibers
variable {m : Nat} [NeZero m] (H : AddSubgroup (ZMod m))

theorem fullFiber_valid (s t : ZMod m) (hS : qMap H s=0)
    (hT : qMap H t≠0) (c : ZMod m ⧸ H) :
    CircularValid s t (fullFiber H c) := by
  intro z hz
  have e := (mem_fullFiber H c z).1 hz
  have hp : qMap H (z+s)=c := by rw [map_add,e,hS,add_zero]
  have hn : qMap H (z+t)≠c := by
    rw [map_add,e]
    intro h
    exact hT (add_left_cancel (h.trans (add_zero _).symm))
  rw [mem_fullFiber, mem_fullFiber]
  exact ⟨fun _ => hn,fun _ => hp⟩

theorem fullFiber_injective : Function.Injective (fullFiber H) := by
  intro x y eq
  have Hx : rep H x∈fullFiber H x := (mem_fullFiber H x _).2 (qRep H x)
  rw [eq] at Hx
  exact (qRep H x).symm.trans ((mem_fullFiber H y _).1 Hx)

theorem fullPlus_card (t x : ZMod m) (hT : qMap H t≠0) :
    (fullPlus H t x).card = Nat.card H+1 := by
  classical
  have no : x∉fullFiber H (qMap H (x+t)) := by
    rw [mem_fullFiber,map_add]
    intro e
    exact hT (add_left_cancel (e.symm.trans (add_zero _).symm))
  rw [fullPlus,Finset.card_insert_of_notMem no,fullFiber_card]

/-- Count the full fibers as well as all the full-plus-one sets
and the empty set. Distinct sizes separate the families. -/
theorem pure_coset_with_fibers (s t : ZMod m) (hs : s≠0) (hS : qMap H s=0)
    (hT : qMap H t≠0) (hTT : qMap H t+qMap H t≠0) :
    1+(m+H.index) ≤ Nat.card (CircularCuts s t) := by
  classical
  let Q := ZMod m ⧸ H
  letI : Fintype Q := Fintype.ofFinite _
  letI : Fintype (CircularCuts s t) := by unfold CircularCuts; infer_instance
  let f : Unit ⊕ (ZMod m ⊕ Q) → CircularCuts s t :=
    fun z => match z with
      | .inl _ => ⟨∅,valid_empty s t⟩
      | .inr (.inl x) => ⟨fullPlus H t x,fullPlus_valid H s t hs hS hT hTT x⟩
      | .inr (.inr c) => ⟨fullFiber H c,fullFiber_valid H s t hS hT c⟩
  have fp (c : Q) : fullFiber H c≠∅ := by
    intro e
    have x : rep H c∈fullFiber H c := (mem_fullFiber H c _).2 (qRep H c)
    rw [e] at x
    simp at x
  have pp (x : ZMod m) : fullPlus H t x≠∅ := by
    intro e
    have h : x∈fullPlus H t x := (mem_fullPlus H t x _).2 (Or.inl rfl)
    rw [e] at h
    simp at h
  have neq (x : ZMod m) (c : Q) : fullPlus H t x≠fullFiber H c := by
    intro e
    have he := congrArg Finset.card e
    rw [fullPlus_card H t x hT,fullFiber_card] at he
    omega
  have hi : Function.Injective f := by
    rintro (u|x|c) (v|y|d) E
    · cases u; cases v; rfl
    · exact (pp y (congrArg (fun z : CircularCuts s t => z.val) E).symm).elim
    · exact (fp d (congrArg (fun z : CircularCuts s t => z.val) E).symm).elim
    · exact (pp x (congrArg (fun z : CircularCuts s t => z.val) E)).elim
    · exact congrArg (fun z => Sum.inr (Sum.inl z))
        (fullPlus_injective H s t hs hS hT (congrArg (fun z : CircularCuts s t => z.val) E))
    · exact (neq x d (congrArg (fun z : CircularCuts s t => z.val) E)).elim
    · exact (fp c (congrArg (fun z : CircularCuts s t => z.val) E)).elim
    · exact (neq y c (congrArg (fun z : CircularCuts s t => z.val) E).symm).elim
    · exact congrArg (fun z => Sum.inr (Sum.inr z))
        (fullFiber_injective H (congrArg (fun z : CircularCuts s t => z.val) E))
  have n := Nat.card_le_card_of_injective f hi
  rw [Nat.card_sum,Nat.card_sum,Nat.card_eq_fintype_card (α:=ZMod m),ZMod.card] at n
  have eq : Nat.card Q=H.index := rfl
  rw [eq] at n
  simpa using n

theorem pure_many_fibers_sharp (s t : ZMod m) (hs : s≠0) (hne : s≠t) (n : Nat)
    (h : Shortest (stepPair s t) (grouped n 0))
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤)
    (hg : 11≤(AddSubgroup.zmultiples s).index) :
    m+12 ≤ Nat.card (CircularCuts s t) := by
  let H := AddSubgroup.zmultiples s
  have hS : qMap H s=0 := (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples s)
  have hT : qMap H t≠0 := fun e =>
    pure_other_not_in_span s t hne n h ((QuotientAddGroup.eq_zero_iff _).1 e)
  have hG := quotient_generator s t gen
  have hTT : qMap H t+qMap H t≠0 := by
    intro e
    have d : addOrderOf (qMap H t) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by simpa [two_nsmul] using e)
    have E : addOrderOf (qMap H t) = H.index :=
      addOrderOf_eq_card_of_zmultiples_eq_top hG
    rw [E] at d
    have B := Nat.le_of_dvd (by decide : 0<2) d
    change 11≤H.index at hg
    omega
  have R := pure_coset_with_fibers H s t hs hS hT hTT
  have e : m+12 ≤ 1+(m+(AddSubgroup.zmultiples s).index) := by omega
  exact e.trans R

end Fibers
end ReversalFormal.ShortestCircular
