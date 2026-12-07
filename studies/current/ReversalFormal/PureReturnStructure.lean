import ReversalFormal.PureCosetFamily

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions

theorem fullFiber_card {m : Nat} [NeZero m] (H : AddSubgroup (ZMod m))
    (c : ZMod m ⧸ H) : (fullFiber H c).card = Nat.card H := by
  classical
  let e : ↥(fullFiber H c) ≃ H :=
    { toFun := fun z => offset H z.val
      invFun := fun z => ⟨rep H c+z.val,(mem_fullFiber H c _).2 (qEmbed H c z)⟩
      left_inv := by
        intro z
        apply Subtype.ext
        change rep H c + (offset H z.val).val = z.val
        have h := (mem_fullFiber H c _).1 z.prop
        exact (congrArg (fun q => rep H q+(offset H z.val).val) h.symm).trans (rep_offset H z.val)
      right_inv := offset_embed H c }
  rw [←Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]

theorem pure_length_order {m : Nat} [NeZero m] (s t : ZMod m) (n : Nat)
    (h : Shortest (stepPair s t) (grouped n 0)) : n=addOrderOf s := by
  have ret := h.returns
  rw [grouped_weight,zero_nsmul,add_zero] at ret
  have dn := addOrderOf_dvd_of_nsmul_eq_zero ret
  have hn : 0<n := by
    have p := List.length_pos_iff.2 h.positive
    simpa using p
  have np : 0<addOrderOf s := (addOrderOf_pos_iff.2 (isOfFinAddOrder_of_finite s))
  have r : weight (stepPair s t) (grouped (addOrderOf s) 0)=0 := by
    rw [grouped_weight,zero_nsmul,add_zero]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.1 dvd_rfl
  have H := h.minimal _ (List.ne_nil_of_length_pos (by simpa using np)) r
  simp only [grouped_len,Nat.add_zero] at H
  exact H.antisymm (Nat.le_of_dvd hn dn)

theorem pure_visited_is_subgroup {m : Nat} [NeZero m] (s t : ZMod m) (n : Nat)
    (h : Shortest (stepPair s t) (grouped n 0)) :
    visited (stepPair s t) (grouped n 0) = fullFiber (AddSubgroup.zmultiples s) 0 := by
  classical
  let H := AddSubgroup.zmultiples s
  let S := visited (stepPair s t) (grouped n 0)
  have hs : S⊆fullFiber H 0 := by
    intro z hz
    obtain ⟨i,rfl⟩ := (mem_visited _ _ _).1 hz
    have e : pos (stepPair s t) (grouped n 0) i.val = (min i.val n) • s := by
      simp [pos,weight,grouped,List.take_replicate,List.map_replicate,stepPair]
    rw [mem_fullFiber,e]
    exact (QuotientAddGroup.eq_zero_iff _).2 (H.nsmul_mem (AddSubgroup.mem_zmultiples s) _)
  have he : S=fullFiber H 0 := by
    apply Finset.eq_of_subset_of_card_le hs
    rw [fullFiber_card,visited_card _ _ h,grouped_len,Nat.add_zero,Nat.card_zmultiples]
    exact (pure_length_order s t n h).ge
  exact he

theorem pure_other_not_in_span {m : Nat} [NeZero m] (s t : ZMod m) (hne : s≠t) (n : Nat)
    (h : Shortest (stepPair s t) (grouped n 0)) :
    t∉AddSubgroup.zmultiples s := by
  classical
  let S := visited (stepPair s t) (grouped n 0)
  have he : S = fullFiber (AddSubgroup.zmultiples s) 0 := pure_visited_is_subgroup s t n h
  have h0 : (0 : ZMod m)∈S := by rw [he,mem_fullFiber,map_zero]
  have sM : s∈S := by
    rw [he,mem_fullFiber]
    exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples s)
  intro T
  have tM : t∈S := by
    rw [he,mem_fullFiber]
    exact (QuotientAddGroup.eq_zero_iff _).2 T
  have valid := visited_valid s t hne _ h
  exact ((valid 0 h0).1 (by rwa [zero_add])) (by rwa [zero_add])

theorem quotient_generator {m : Nat} [NeZero m] (s t : ZMod m)
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤) :
    AddSubgroup.zmultiples (qMap (AddSubgroup.zmultiples s) t)=⊤ := by
  let H := AddSubgroup.zmultiples s
  have cover : AddSubgroup.closure ({s,t} : Set (ZMod m)) ≤
      (AddSubgroup.zmultiples (qMap H t)).comap (qMap H) := by
    apply (AddSubgroup.closure_le _).2
    rw [Set.insert_subset_iff,Set.singleton_subset_iff]
    refine ⟨?_,AddSubgroup.mem_zmultiples _⟩
    change qMap H s ∈ AddSubgroup.zmultiples (qMap H t)
    rw [show qMap H s=0 from (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples s)]
    exact (AddSubgroup.zmultiples _).zero_mem
  rw [gen] at cover
  apply top_unique
  intro z _
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H z
  exact cover (AddSubgroup.mem_top x)

theorem pure_quotient_large_weak {m : Nat} [NeZero m] (s t : ZMod m)
    (hs : s≠0) (hne : s≠t) (n : Nat) (h : Shortest (stepPair s t) (grouped n 0))
    (gen : AddSubgroup.closure ({s,t} : Set (ZMod m))=⊤)
    (hg : 3≤(AddSubgroup.zmultiples s).index) :
    m+1 ≤ Nat.card (CircularCuts s t) := by
  let H := AddSubgroup.zmultiples s
  have hS : qMap H s=0 := (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.mem_zmultiples s)
  have hT : qMap H t≠0 := fun e =>
    pure_other_not_in_span s t hne n h ((QuotientAddGroup.eq_zero_iff _).1 e)
  have hG := quotient_generator s t gen
  have hTT : qMap H t+qMap H t≠0 := by
    intro e
    have d : addOrderOf (qMap H t) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by simpa [two_nsmul] using e)
    have E : addOrderOf (qMap H t) = H.index := by
      exact addOrderOf_eq_card_of_zmultiples_eq_top hG
    rw [E] at d
    have B := Nat.le_of_dvd (by decide : 0<2) d
    change 3≤H.index at hg
    omega
  exact pure_coset_weak H s t hs hS hT hTT

end ReversalFormal.ShortestCircular
