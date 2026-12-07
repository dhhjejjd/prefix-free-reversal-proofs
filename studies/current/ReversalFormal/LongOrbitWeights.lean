import ReversalFormal.ShortOrbitProduct

namespace ReversalFormal.ExitObstructions
open scoped Pointwise
open ReversalFormal.TopBand
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)

noncomputable def longOccupied (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (PairOrbits.Points p h)) : Finset (ZMod (cyclePeriod p h)) :=
  occupied (X ∘ (PairOrbits.pointCoordinates p h).symm)

theorem longOccupied_injective (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D) :
    Function.Injective (longOccupied D F p h) := by
  intro X Y E
  let c := PairOrbits.pointCoordinates p h
  funext z
  have H := Finset.ext_iff.1 E (c z)
  simp only [longOccupied,mem_occupied,Function.comp_apply,c.symm_apply_apply] at H
  change X (c.symm (c z))=true ↔ Y (c.symm (c z))=true at H
  rw [c.symm_apply_apply] at H
  cases a : X z <;> cases b : Y z <;> simp_all

theorem longOccupied_shift (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) (j : ℕ) :
    longOccupied D F p h (fun z => X ((p^j) z.val)) =
      (-(j : ZMod (cyclePeriod p h))) +ᵥ longOccupied D F p h (fun z => X z.val) := by
  classical
  let c := PairOrbits.pointCoordinates p h
  ext v
  let z := v+(j : ZMod (cyclePeriod p h))
  have J : -(j : ZMod (cyclePeriod p h))+z=v := by
    change -(j : ZMod (cyclePeriod p h))+(v+(j : ZMod (cyclePeriod p h)))=v
    rw [add_comm v,neg_add_cancel_left]
  have shift := PairOrbits.point_integer_shift p h v (j : ℤ)
  rw [Int.cast_natCast,zpow_natCast] at shift
  change (c.symm z).val=(p^j) (c.symm v).val at shift
  rw [←J,Finset.add_mem_vadd_finset_iff]
  simp only [longOccupied,mem_occupied,Function.comp_apply]
  rw [J,←shift]

theorem long_shift_count_exact (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) :
    Nat.card (longShiftMasks D F p h X)=
      translationCount (longOccupied D F p h (fun z => X z.val)) := by
  classical
  let l := cyclePeriod p h
  letI : NeZero l := ⟨(cycle_period_pos p h).ne'⟩
  let A := longShiftMasks D F p h X
  let Y := longOccupied D F p h (fun z => X z.val)
  let B := AddAction.orbit (ZMod l) Y
  let f (u : A) : B := ⟨longOccupied D F p h u.val,by
    obtain ⟨n,J⟩ := u.prop
    change (fun z : PairOrbits.Points p h => X ((p^n) z.val))=u.val at J
    rw [←J,longOccupied_shift]
    exact AddAction.mem_orbit_iff.2 ⟨_,rfl⟩⟩
  have fi : Function.Injective f := fun a b E =>
    Subtype.ext (longOccupied_injective D F p h (congrArg Subtype.val E))
  have fs : Function.Surjective f := by
    intro b
    obtain ⟨a,ha⟩ := AddAction.mem_orbit_iff.1 b.prop
    let n := (-a).val
    have N : (n : ZMod l)=-a := ZMod.natCast_zmod_val _
    refine ⟨⟨fun z => X ((p^n) z.val),⟨n,rfl⟩⟩,Subtype.ext ?_⟩
    change longOccupied D F p h (fun z => X ((p^n) z.val))=_
    rw [longOccupied_shift]
    change (-(n : ZMod l)) +ᵥ Y=b.val
    rw [N,neg_neg]
    exact ha
  exact Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)

theorem long_shift_repeated_weight (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D))
    (hpos : 0<(longOccupied D F p h (fun z => X z.val)).card)
    (hfull : (longOccupied D F p h (fun z => X z.val)).card<cyclePeriod p h) :
    RepeatedWeight (cyclePeriod p h) (longOccupied D F p h (fun z => X z.val)).card
      (Nat.card (longShiftMasks D F p h X)) := by
  letI : NeZero (cyclePeriod p h) := ⟨(cycle_period_pos p h).ne'⟩
  rw [long_shift_count_exact]
  exact translation_repeated_weight _ hpos hfull

end ReversalFormal.ExitObstructions
