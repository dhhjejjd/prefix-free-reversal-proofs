import ReversalFormal.CoreRotation

namespace ReversalFormal
namespace PairOrbits
variable {A : Type u} (p : Equiv.Perm A)

def Points (x : A) : Set A := Set.range (fun n : ℤ => (p^n) x)

def Pairs [DecidableEq A] (x y : A) : Set (Finset A) :=
  Set.range (fun n : ℤ => ({(p^n) x,(p^n) y} : Finset A))

theorem points_disjoint (x y : A) (hne : y ∉ Points p x) :
    Disjoint (Points p x) (Points p y) := by
  refine Set.disjoint_left.2 ?_
  rintro z ⟨i,rfl⟩ ⟨j,hj⟩
  have e := congrArg (fun t => (p^(-j)) t) hj.symm
  change (p^(-j)*p^i) x = (p^(-j)*p^j) y at e
  rw [←zpow_add,←zpow_add,neg_add_cancel,zpow_zero] at e
  exact hne ⟨-j+i,e⟩

theorem pair_same_cycle [Fintype A] [DecidableEq A] (x y : A) (h : y ∈ Points p x) :
    Nat.card (Pairs p x y) ≤ Nat.card A := by
  classical
  obtain ⟨j,rfl⟩ := h
  have P (Z : Pairs p x ((p^j) x)) :
      ∃ z : A, ({z,(p^j) z} : Finset A) = Z.val := by
    obtain ⟨i,hi⟩ := Z.prop
    refine ⟨(p^i) x,?_⟩
    rw [←hi,Equiv.Perm.zpow_apply_comm]
  let f (Z : Pairs p x ((p^j) x)) := Classical.choose (P Z)
  have hf : Function.Injective f := by
    intro Z W e
    have hz := Classical.choose_spec (P Z)
    have hw := Classical.choose_spec (P W)
    change ({f Z,(p^j) (f Z)} : Finset A) = Z.val at hz
    change ({f W,(p^j) (f W)} : Finset A) = W.val at hw
    rw [e] at hz
    exact Subtype.ext (hz.symm.trans hw)
  exact Nat.card_le_card_of_injective f hf

theorem pair_card_prod [Fintype A] [DecidableEq A] (x y : A) :
    Nat.card (Pairs p x y) ≤ Nat.card (Points p x) * Nat.card (Points p y) := by
  classical
  letI : Fintype (Points p x) := Fintype.ofFinite _
  letI : Fintype (Points p y) := Fintype.ofFinite _
  let f (Z : Pairs p x y) : Points p x × Points p y :=
    let k := Classical.choose Z.prop
    ⟨⟨(p^k) x,⟨k,rfl⟩⟩,⟨(p^k) y,⟨k,rfl⟩⟩⟩
  have spec (Z : Pairs p x y) : ({(f Z).1.val,(f Z).2.val} : Finset A) = Z.val :=
    Classical.choose_spec Z.prop
  have hf : Function.Injective f := by
    intro Z W e
    have hz := spec Z
    rw [e] at hz
    exact Subtype.ext (hz.symm.trans (spec W))
  simpa only [Nat.card_prod] using Nat.card_le_card_of_injective f hf

theorem disjoint_cycles_card [Fintype A] (x y : A) (h : y ∉ Points p x) :
    Nat.card (Points p x) + Nat.card (Points p y) ≤ Nat.card A := by
  classical
  let f : Points p x ⊕ Points p y → A :=
    fun s => match s with | .inl z => z.val | .inr z => z.val
  have hd := points_disjoint p x y h
  have hf : Function.Injective f := by
    rintro (z|z) (w|w) e
    · exact congrArg Sum.inl (Subtype.ext e)
    · have ew : z.val=w.val := e
      exact ((Set.disjoint_left.1 hd) z.prop (ew.symm ▸ w.prop)).elim
    · have ew : z.val=w.val := e
      exact ((Set.disjoint_left.1 hd) w.prop (ew ▸ z.prop)).elim
    · exact congrArg Sum.inr (Subtype.ext e)
  simpa only [Nat.card_sum] using Nat.card_le_card_of_injective f hf


theorem points_shift_iff (h z : A) (j : ℤ) :
    (p^j) z ∈ Points p h ↔ z ∈ Points p h := by
  constructor
  · rintro ⟨n,hn⟩
    have e := congrArg (fun t => (p^(-j)) t) hn
    change (p^(-j)*p^n) h = (p^(-j)*p^j) z at e
    rw [←zpow_add,←zpow_add,neg_add_cancel,zpow_zero] at e
    exact ⟨-j+n,e⟩
  · rintro ⟨n,rfl⟩
    refine ⟨j+n,?_⟩
    change (p^(j+n)) h = (p^j) ((p^n) h)
    rw [zpow_add]
    rfl

theorem pair_same_cycle_sharp [Fintype A] [DecidableEq A] (x y : A) (h : y ∈ Points p x) :
    Nat.card (Pairs p x y) ≤ Nat.card (Points p x) := by
  classical
  letI : Fintype (Points p x) := Fintype.ofFinite _
  obtain ⟨j,rfl⟩ := h
  have P (Z : Pairs p x ((p^j) x)) :
      ∃ z : Points p x, ({z.val,(p^j) z.val} : Finset A) = Z.val := by
    obtain ⟨i,hi⟩ := Z.prop
    refine ⟨⟨(p^i) x,⟨i,rfl⟩⟩,?_⟩
    rw [←hi,Equiv.Perm.zpow_apply_comm]
  let f (Z : Pairs p x ((p^j) x)) := Classical.choose (P Z)
  have hf : Function.Injective f := by
    intro Z W e
    have hz := Classical.choose_spec (P Z)
    have hw := Classical.choose_spec (P W)
    change ({(f Z).val,(p^j) (f Z).val} : Finset A) = Z.val at hz
    change ({(f W).val,(p^j) (f W).val} : Finset A) = W.val at hw
    rw [e] at hz
    exact Subtype.ext (hz.symm.trans hw)
  exact Nat.card_le_card_of_injective f hf

end PairOrbits
end ReversalFormal
