import ReversalFormal.SubgroupCuts

namespace ReversalFormal.ShortestCircular
open ReversalFormal.ExitObstructions ReversalFormal.TopBand

private theorem proper_valid {m : Nat} [NeZero m] (s t : ZMod m) (hne : s≠t) :
    ∃ H : Finset (ZMod m), CircularValid s t H ∧ 0<H.card ∧ H.card<m := by
  classical
  obtain ⟨w,hw⟩ := shortest_zmod_exists (Nat.pos_of_ne_zero (NeZero.ne m)) (stepPair s t)
  let H := visited (stepPair s t) w
  have valid : CircularValid s t H := visited_valid s t hne w hw
  have hp : H.Nonempty := visited_nonempty _ _ hw
  have hProper : H≠Finset.univ := by
    intro eq
    have bad := valid (0 : ZMod m) (by simp [eq])
    simp [eq] at bad
  have e := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hProper)
  rw [Finset.card_univ,ZMod.card] at e
  exact ⟨H,valid,Finset.card_pos.2 hp,e⟩

theorem at_least_three {m : Nat} [NeZero m] (s t : ZMod m) (hne : s≠t) :
    3 ≤ Nat.card (CircularCuts s t) := by
  obtain ⟨H,h,p,f⟩ := proper_valid s t hne
  obtain ⟨i,j,hi,hj,hp,he,hf⟩ := translation_repeated_weight H p f
  have L := count_from_translation_orbit s t H h (Finset.card_pos.1 p)
  omega

theorem at_least_six_five (s t : ZMod 5) (hne : s≠t) :
    6 ≤ Nat.card (CircularCuts s t) := by
  obtain ⟨H,h,p,f⟩ := proper_valid s t hne
  obtain ⟨i,j,hi,hj,hp,he,hf⟩ := translation_repeated_weight H p f
  have d : translationCount H ∣ 5 := ⟨i,he.trans (Nat.mul_comm _ _)⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).1 d with e|e
  · omega
  have L := count_from_translation_orbit s t H h (Finset.card_pos.1 p)
  omega

/-- Explicit small-subgroup witnesses. Only these sets, not all masks,
are inspected in the finite verification for order six. -/
def sixMenu : Finset (Finset (ZMod 6)) :=
  {∅,{0,2,4},{1,3,5},{0,3},{0,1,3,4},{0,1,2},{1,4},{2,5},
    {0,2,3,5},{1,2,4,5}}

def sixSelect (s t : ZMod 6) : Finset (Finset (ZMod 6)) :=
  @Finset.filter _ (CircularValid s t) (valid_decision s t) sixMenu

private theorem sixMenu_verified : ∀ s t : Fin 6, s.val≠0 → t.val≠0 → s≠t →
    4 ≤ (sixSelect s.val t.val).card := by decide

theorem at_least_four_six (s t : ZMod 6) (hs : s≠0) (ht : t≠0) (hne : s≠t) :
    4 ≤ Nat.card (CircularCuts s t) := by
  classical
  let U := sixSelect s t
  letI (X : Finset (ZMod 6)) : Decidable (CircularValid s t X) := valid_decision s t X
  letI : Fintype (CircularCuts s t) := by unfold CircularCuts; infer_instance
  have b : 4≤U.card := by
    let a : Fin 6 := ⟨s.val,ZMod.val_lt s⟩
    let b : Fin 6 := ⟨t.val,ZMod.val_lt t⟩
    have va : a.val≠0 := fun e => hs ((ZMod.val_eq_zero _).1 e)
    have vb : b.val≠0 := fun e => ht ((ZMod.val_eq_zero _).1 e)
    have ab : a≠b := fun e => hne (ZMod.val_injective 6 (congrArg Fin.val e))
    simpa [a,b,U,ZMod.natCast_zmod_val] using sixMenu_verified a b va vb ab
  let f (z : ↥U) : CircularCuts s t := ⟨z.val,(Finset.mem_filter.1 z.prop).2⟩
  have fi : Function.Injective f := fun x y e =>
    Subtype.ext (congrArg (fun z : CircularCuts s t => z.val) e)
  have C := Nat.card_le_card_of_injective f fi
  rw [Nat.card_eq_fintype_card (α:=↥U),Fintype.card_coe] at C
  omega

end ReversalFormal.ShortestCircular
