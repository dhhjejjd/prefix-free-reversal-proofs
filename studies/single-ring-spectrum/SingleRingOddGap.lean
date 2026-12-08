import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace SingleRingOddGap

variable {V : Type*} [DecidableEq V]

/-- Counting the forbidden subcube is independent of the ambient graph. -/
theorem card_supersets (C P : Finset V) (hPC : P ⊆ C) :
    (C.powerset.filter (P ⊆ ·)).card = 2 ^ (C.card - P.card) := by
  have heq : C.powerset.filter (P ⊆ ·) = (C \ P).powerset.image (· ∪ P) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · intro h
      refine ⟨X \ P, ?_, Finset.sdiff_union_of_subset h.2⟩
      exact fun y hy =>
        Finset.mem_sdiff.mpr ⟨h.1 (Finset.mem_sdiff.mp hy).1, (Finset.mem_sdiff.mp hy).2⟩
    · rintro ⟨Y, hY, rfl⟩
      exact ⟨Finset.union_subset (hY.trans Finset.sdiff_subset) hPC, Finset.subset_union_right⟩
  have hinj : Set.InjOn (· ∪ P) ↑((C \ P).powerset) := by
    intro a ha b hb hab
    have hda := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp ha)
      disjoint_sdiff_self_left
    have hdb := Finset.disjoint_of_subset_left (Finset.mem_powerset.mp hb)
      disjoint_sdiff_self_left
    simpa only [Finset.union_sdiff_cancel_right hda, Finset.union_sdiff_cancel_right hdb] using
      congrArg (fun t => t \ P) hab
  rw [heq, Finset.card_image_of_injOn hinj, Finset.card_powerset, Finset.card_sdiff_of_subset hPC]

/-- One forbidden pair removes exactly a quarter of the ambient subcube. -/
theorem forbidden_pair_bound (C P : Finset V) (F : Finset (Finset V))
    (hPC : P ⊆ C) (hP : P.card = 2)
    (hF : ∀ X ∈ F, X ⊆ C ∧ ¬ P ⊆ X) :
    F.card ≤ 3 * 2 ^ (C.card - 2) := by
  let H := C.powerset.filter (P ⊆ ·)
  have hH : H.card = 2 ^ (C.card - 2) := by
    simpa [H, hP] using card_supersets C P hPC
  have hd : Disjoint F H := by
    refine Finset.disjoint_left.mpr ?_
    intro X hXF hXH
    exact (hF X hXF).2 (Finset.mem_filter.mp hXH).2
  have hs : F ∪ H ⊆ C.powerset := by
    intro X h
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.mem_powerset.mpr (hF X h1).1
    · exact (Finset.mem_filter.mp h2).1
  have hle := Finset.card_le_card hs
  rw [Finset.card_union_of_disjoint hd, hH, Finset.card_powerset] at hle
  have hb := Finset.card_le_card hPC
  have he : C.card = C.card - 2 + 2 := by omega
  calc
    F.card ≤ 2 ^ C.card - 2 ^ (C.card - 2) := by omega
    _ = 3 * 2 ^ (C.card - 2) := by
      conv_lhs => lhs; rw [he, pow_add]
      omega

/-- In a finite odd orbit, disjoint selected and successor sets charge at
least one unoccupied position beyond the two copies of the selection. -/
theorem odd_orbit_charge (C : Finset V) (p : V ≃ V) (S : Finset V)
    (hC : C ⊆ S) (hn : C.map p.toEmbedding ⊆ S)
    (hdis : Disjoint C (C.map p.toEmbedding)) (ho : S.card % 2 = 1) :
    2 * C.card + 1 ≤ S.card := by
  have hs := Finset.card_le_card (Finset.union_subset hC hn)
  rw [Finset.card_union_of_disjoint hdis, Finset.card_map] at hs
  omega

#print axioms card_supersets
#print axioms forbidden_pair_bound
#print axioms odd_orbit_charge
end SingleRingOddGap
