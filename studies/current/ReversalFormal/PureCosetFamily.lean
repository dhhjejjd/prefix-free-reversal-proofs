import ReversalFormal.SubgroupCuts

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions

section Pure
variable {m : Nat} [NeZero m] (H : AddSubgroup (ZMod m))

noncomputable def fullFiber (q : ZMod m ⧸ H) : Finset (ZMod m) := by
  classical exact Finset.univ.filter (fun x => qMap H x = q)

@[simp] theorem mem_fullFiber (q : ZMod m ⧸ H) (x : ZMod m) :
    x∈fullFiber H q ↔ qMap H x=q := by
  classical simp only [fullFiber,Finset.mem_filter,Finset.mem_univ,true_and]

noncomputable def fullPlus (t x : ZMod m) : Finset (ZMod m) := by
  classical exact insert x (fullFiber H (qMap H (x+t)))

@[simp] theorem mem_fullPlus (t x y : ZMod m) :
    y∈fullPlus H t x ↔ y=x ∨ qMap H y=qMap H (x+t) := by
  classical simp [fullPlus]

/-- Take a full fiber and a single point in its preceding fiber. -/
theorem fullPlus_valid (s t : ZMod m) (hs : s≠0) (hS : qMap H s=0)
    (hT : qMap H t≠0) (hTT : qMap H t+qMap H t≠0) (x : ZMod m) :
    CircularValid s t (fullPlus H t x) := by
  intro z hz
  rcases (mem_fullPlus H t x z).1 hz with ez|hz
  · subst z
    have t_mem := (mem_fullPlus H t x (x+t)).2 (Or.inr rfl)
    have s_nmem : x+s ∉ fullPlus H t x := by
      intro h
      rcases (mem_fullPlus H t x (x+s)).1 h with e|e
      · exact hs (add_left_cancel (e.trans (add_zero x).symm))
      · rw [map_add,map_add,hS,add_zero] at e
        exact hT (add_left_cancel (e.symm.trans (add_zero _).symm))
    exact ⟨fun h => (s_nmem h).elim,fun h => (h t_mem).elim⟩
  · have s_mem := (mem_fullPlus H t x (z+s)).2 (Or.inr (by rw [map_add,hS,add_zero,hz]))
    have t_nmem : z+t ∉ fullPlus H t x := by
      intro h
      rcases (mem_fullPlus H t x (z+t)).1 h with e|e
      · have q := congrArg (qMap H) e
        rw [map_add,hz,map_add,add_assoc] at q
        exact hTT (add_left_cancel (q.trans (add_zero _).symm))
      · rw [map_add,hz] at e
        exact hT (add_left_cancel (e.trans (add_zero _).symm))
    exact ⟨fun _ => t_nmem,fun _ => s_mem⟩

theorem fullPlus_injective (s t : ZMod m) (hs : s≠0) (hS : qMap H s=0)
    (hT : qMap H t≠0) : Function.Injective (fullPlus H t) := by
  intro x y e
  have same : qMap H (x+t)=qMap H (y+t) := by
    by_contra h
    have p : x+t ∈ fullPlus H t y := by
      rw [←e]
      exact (mem_fullPlus H t x _).2 (Or.inr rfl)
    have q : x+t+s ∈ fullPlus H t y := by
      rw [←e]
      exact (mem_fullPlus H t x _).2 (Or.inr (by rw [map_add,hS,add_zero]))
    have p0 := ((mem_fullPlus H t y _).1 p).resolve_right h
    have q0 := ((mem_fullPlus H t y _).1 q).resolve_right (by rwa [map_add,hS,add_zero])
    exact hs (add_left_cancel (q0.trans (p0.symm.trans (add_zero _).symm)))
  have hx : x ∈ fullPlus H t y := by
    rw [←e]
    exact (mem_fullPlus H t x _).2 (Or.inl rfl)
  apply ((mem_fullPlus H t y x).1 hx).resolve_right
  rw [←same,map_add]
  intro k
  exact hT (add_left_cancel (k.symm.trans (add_zero _).symm))

theorem pure_coset_weak (s t : ZMod m) (hs : s≠0) (hS : qMap H s=0)
    (hT : qMap H t≠0) (hTT : qMap H t+qMap H t≠0) :
    m+1 ≤ Nat.card (CircularCuts s t) := by
  classical
  letI : Fintype (CircularCuts s t) := by unfold CircularCuts; infer_instance
  let f : Unit ⊕ ZMod m → CircularCuts s t := fun u => match u with
    | .inl _ => ⟨∅,valid_empty s t⟩
    | .inr x => ⟨fullPlus H t x,fullPlus_valid H s t hs hS hT hTT x⟩
  have inj : Function.Injective f := by
    rintro (x|x) (y|y) e
    · cases x; cases y; rfl
    · have ex : ∅=fullPlus H t y := congrArg Subtype.val e
      have q : y∈fullPlus H t y := (mem_fullPlus H t y y).2 (Or.inl rfl)
      rw [←ex] at q
      simp at q
    · have ex : fullPlus H t x=∅ := congrArg Subtype.val e
      have q : x∈fullPlus H t x := (mem_fullPlus H t x x).2 (Or.inl rfl)
      rw [ex] at q
      simp at q
    · exact congrArg Sum.inr
        (fullPlus_injective H s t hs hS hT (congrArg (fun z : CircularCuts s t => z.val) e))
  have cc := Nat.card_le_card_of_injective f inj
  rw [Nat.card_sum,Nat.card_eq_fintype_card (α:=ZMod m),ZMod.card] at cc
  simpa [Nat.add_comm] using cc

end Pure
end ReversalFormal.ShortestCircular
