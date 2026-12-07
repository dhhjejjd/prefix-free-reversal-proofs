import ReversalFormal.TopBandEleven
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Pointwise.Stabilizer
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.ZMod.Basic

namespace ReversalFormal.TopBand
open scoped Pointwise

private theorem subgroup_cosets_disjoint {G : Type*} [AddCommGroup G] [DecidableEq G]
    (H : AddSubgroup G) (U : Finset G) (hu : ∀ x, x ∈ U ↔ x ∈ H)
    (B : Finset G) :
    ((fun b => U.image fun a => a+b) '' (B : Set G)).PairwiseDisjoint id := by
  intro X hx Y hy hne
  rcases hx with ⟨x,_,rfl⟩
  rcases hy with ⟨y,_,rfl⟩
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,ha,ea⟩ := Finset.mem_image.mp hz
  obtain ⟨b,hb,eb⟩ := Finset.mem_image.mp hz'
  have e : a+x=b+y := ea.trans eb.symm
  have incl (v w c d : G) (hc : c ∈ H) (hd : d ∈ H) (ee : c+v=d+w) :
      (U.image fun i => i+v) ⊆ (U.image fun i => i+w) := by
    intro u hu'
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hu'
    have sh : (d-c)+w=v := by
      apply add_left_cancel (a := c)
      rw [←add_assoc,add_comm c (d-c),sub_add_cancel,←ee]
    refine Finset.mem_image.mpr ⟨j+(d-c), (hu _).2
      (H.add_mem ((hu _).1 hj) (H.sub_mem hd hc)), ?_⟩
    rw [add_assoc,sh]
  exact hne (Finset.Subset.antisymm (incl x y a b ((hu _).1 ha) ((hu _).1 hb) e)
    (incl y x b a ((hu _).1 hb) ((hu _).1 ha) e.symm))

/-- The cardinal of the translation stabilizer divides the actual number
of marked sites (not a separately stipulated weight). -/
theorem stabilizer_dvd_weight {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (B : Finset G) :
    Nat.card (AddAction.stabilizer G B) ∣ B.card := by
  classical
  let H := AddAction.stabilizer G B
  let U := Finset.univ.filter (fun a : G => a ∈ H)
  have hu (x : G) : x ∈ U ↔ x ∈ H := by simp [U]
  have hcard : Nat.card H = U.card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype U hu
  have he : U+B=B := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp hx
      exact ((AddAction.mem_stabilizer_finset.mp ((hu a).1 ha)) b).2 hb
    · intro hx
      exact Finset.mem_add.mpr ⟨0,(hu 0).2 H.zero_mem,x,hx,zero_add x⟩
  change Nat.card H ∣ B.card
  rw [hcard,←he]
  exact Finset.card_dvd_card_add_left (subgroup_cosets_disjoint H U hu B)

noncomputable def translationCount {l : Nat} (B : Finset (ZMod l)) : Nat := by
  classical
  exact Nat.card (AddAction.orbit (ZMod l) B)

/-- Direct interface from actual cyclic masks to the arithmetic proof.
Both the orbit size and the weight are measured from the same mask. -/
theorem translation_repeated_weight {l : Nat} [NeZero l]
    (B : Finset (ZMod l)) (hp : 0 < B.card) (hf : B.card < l) :
    RepeatedWeight l B.card (translationCount B) := by
  classical
  let H := AddAction.stabilizer (ZMod l) B
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype (AddAction.orbit (ZMod l) B) := Fintype.ofFinite _
  have heq := AddAction.card_orbit_mul_card_stabilizer_eq_card_addGroup B (G:=ZMod l)
  have he : translationCount B * Nat.card H = l := by
    simpa [translationCount,Nat.card_eq_fintype_card,ZMod.card,H] using heq
  obtain ⟨a,ha⟩ := stabilizer_dvd_weight B
  change B.card = Nat.card H * a at ha
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hh : 0 < Nat.card H := by
    by_contra! hn
    rw [show Nat.card H=0 by omega,Nat.mul_zero] at he
    omega
  have ha' : 0 < a := by
    by_contra! hz
    rw [show a=0 by omega,Nat.mul_zero] at ha
    omega
  have ha'' : a < translationCount B := by
    have v : Nat.card H * a < Nat.card H * translationCount B := by
      rw [←ha,Nat.mul_comm (Nat.card H) (translationCount B),he]
      exact hf
    exact Nat.lt_of_mul_lt_mul_left v
  exact ⟨Nat.card H,a,hh,ha',ha'',(he.symm.trans (Nat.mul_comm _ _)),ha⟩

theorem two_translation_orbits_at_least_seven {l : Nat} [NeZero l]
    (A B : Finset (ZMod l)) (hl : 13 ≤ l) (h3 : ¬ 3 ∣ l)
    (hA : 0 < A.card ∧ A.card < l) (hB : 0 < B.card ∧ B.card < l)
    (hne : A.card ≠ B.card) (hnear : A.card ≤ B.card+2 ∧ B.card ≤ A.card+2) :
    7 ≤ translationCount A + translationCount B :=
  close_weights_orbit_budget l A.card B.card _ _ hl h3 hne hnear
    (translation_repeated_weight A hA.1 hA.2)
    (translation_repeated_weight B hB.1 hB.2)


theorem translated_weight {l : Nat} {A X : Finset (ZMod l)}
    (hx : X ∈ AddAction.orbit (ZMod l) A) : X.card = A.card := by
  obtain ⟨g,rfl⟩ := AddAction.mem_orbit_iff.mp hx
  exact Finset.card_vadd_finset g A

/-- Embed two disjoint actual translation orbits in any excluded mask
set containing them. Distinct mask weights certify disjointness. -/
theorem two_orbit_count_le {l : Nat} [NeZero l] (A B : Finset (ZMod l))
    (M : Finset (ZMod l) → Prop) (hne : A.card ≠ B.card)
    (hA : ∀ X ∈ AddAction.orbit (ZMod l) A, M X)
    (hB : ∀ X ∈ AddAction.orbit (ZMod l) B, M X) :
    translationCount A + translationCount B ≤ Nat.card {X // M X} := by
  classical
  let φ : AddAction.orbit (ZMod l) A ⊕ AddAction.orbit (ZMod l) B → {X // M X} :=
    fun z => match z with
      | .inl X => ⟨X.val,hA _ X.prop⟩
      | .inr X => ⟨X.val,hB _ X.prop⟩
  have hinj : Function.Injective φ := by
    rintro (x|x) (y|y) e
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun u : {X // M X} => u.val) e))
    · have he : x.val = y.val := congrArg Subtype.val e
      exact (hne ((translated_weight x.prop).symm.trans
        ((congrArg Finset.card he).trans (translated_weight y.prop)))).elim
    · have he : x.val = y.val := congrArg Subtype.val e
      exact (hne ((translated_weight y.prop).symm.trans
        ((congrArg Finset.card he.symm).trans (translated_weight x.prop)))).elim
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun u : {X // M X} => u.val) e))
  have bound := Nat.card_le_card_of_injective φ hinj
  rw [Nat.card_sum] at bound
  exact bound

theorem seven_excluded_masks {l : Nat} [NeZero l] (A B : Finset (ZMod l))
    (M : Finset (ZMod l) → Prop) (hl : 13 ≤ l) (h3 : ¬ 3 ∣ l)
    (hA : 0 < A.card ∧ A.card < l) (hB : 0 < B.card ∧ B.card < l)
    (hne : A.card ≠ B.card) (hnear : A.card ≤ B.card+2 ∧ B.card ≤ A.card+2)
    (hAM : ∀ X ∈ AddAction.orbit (ZMod l) A, M X)
    (hBM : ∀ X ∈ AddAction.orbit (ZMod l) B, M X) :
    7 ≤ Nat.card {X // M X} :=
  (two_translation_orbits_at_least_seven A B hl h3 hA hB hne hnear).trans
    (two_orbit_count_le A B M hne hAM hBM)

end ReversalFormal.TopBand
