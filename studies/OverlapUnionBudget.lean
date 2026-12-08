import ReversalFormal.SelectorCollisionCounting
import Mathlib.Data.Set.Card.Arithmetic

namespace OverlapUnionBudget
open SharedReverseSimulation SharedReverseCardinality SharedSelectorSupports
open SharedUnaryTail SelectorCollisionRepair SelectorCollisionCounting
open scoped BigOperators

def bad {L : ℕ} (T : Finset (Position L)) (d : Fin L) : Set (Placement L) :=
  {p | support p.1 ⊆ overlap (support T) (d.val+1)}

def discarded {L : ℕ} (T : Finset (Position L)) : Set (Placement L) := ⋃ d, bad T d

theorem smaller_discarded {L : ℕ} {T : Finset (Position L)} (p q : Placement L)
    (hp : p∈validPairs T) (hq : q∈validPairs T) (eq : drop p=drop q)
    (lt : p.2.val < q.2.val) : p∈discarded T := by
  let d := q.2.val-p.2.val
  have dp : 0<d := by dsimp [d]; omega
  have dl : d≤L := by have := q.2.isLt; dsimp [d]; omega
  refine Set.mem_iUnion.mpr ⟨⟨d-1,by omega⟩,?_⟩
  change support p.1⊆overlap (support T) (d-1+1)
  rw [Nat.sub_add_cancel (by omega : 1≤d)]
  intro z hz
  have hZ := hz
  rw [← recover p hp] at hz
  obtain ⟨u,hu,e⟩ := Finset.mem_map.mp hz
  have H : u+q.2.val∈support q.1 := (mem_drop q u).mp (eq ▸ hu)
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hZ
  obtain ⟨j,hj,hj'⟩ := Finset.mem_image.mp H
  have E : u+q.2.val=z+d := by change u+p.2.val=z at e; dsimp [d]; omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i,hp.1 hi,he⟩,
    Finset.mem_image.mpr ⟨j,hq.1 hj,hj'.trans E⟩⟩

theorem kept_inj {L : ℕ} (T : Finset (Position L)) :
    Set.InjOn drop (validPairs T \ discarded T) := by
  intro p hp q hq eq
  rcases lt_trichotomy p.2.val q.2.val with lt|e|lt
  · exact (hp.2 (smaller_discarded p q hp.1 hq.1 eq lt)).elim
  · have E := recover p hp.1
    rw [eq,e,recover q hq.1] at E
    exact Prod.ext (support_inj E.symm) (Fin.ext e)
  · exact (hq.2 (smaller_discarded q p hq.1 hp.1 eq.symm lt)).elim

theorem bad_card {L K : ℕ} (T : Finset (Position L))
    (small : ∀ d>0,(overlap (support T) d).card≤K) (d : Fin L) :
    (bad T d).ncard≤2^K*(L+1) := by
  let U := overlap (support T) (d.val+1)
  let f : Placement L → Finset ℕ × Position L := fun p => (support p.1,p.2)
  have finj : Function.Injective f := by
    intro p q e
    exact Prod.ext (support_inj (congrArg Prod.fst e)) (congrArg (fun u : Finset ℕ × Position L => u.2) e)
  have sub : f '' bad T d ⊆ (↑U.powerset : Set (Finset ℕ)) ×ˢ Set.univ := by
    rintro _ ⟨p,h,rfl⟩
    exact ⟨Finset.mem_powerset.mpr h,Set.mem_univ _⟩
  rw [← Set.ncard_image_of_injective _ finj]
  have bound := Set.ncard_le_ncard sub ((Finset.finite_toSet _).prod (Set.toFinite _))
  rw [Set.ncard_prod,Set.ncard_coe_finset,Finset.card_powerset,Set.ncard_univ,
    Nat.card_eq_fintype_card,Fintype.card_fin] at bound
  exact bound.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (small _ (by omega))))

theorem discarded_card {L K : ℕ} (T : Finset (Position L))
    (small : ∀ d>0,(overlap (support T) d).card≤K) :
    (discarded T).ncard≤L*((L+1)*2^K) := by
  apply (Set.ncard_iUnion_le_of_fintype (bad T)).trans
  have h := Finset.sum_le_sum (fun d (_ : d∈(Finset.univ : Finset (Fin L))) => bad_card T small d)
  have H : ∑ _ : Fin L, 2^K*(L+1) = L*((L+1)*2^K) := by simp [Nat.mul_comm]
  rwa [H] at h

/-- Charge a lost placement to a positive shift whose actual overlap
contains the entire original support. The exponent is K, not the
entropy bound obtained by counting all subsets of size at most K. -/
theorem sharp_collision_budget {L K : ℕ} (T : Finset (Position L))
    (small : ∀ d>0,(overlap (support T) d).card≤K) :
    (good T).ncard≤(validPairs T).ncard ∧
      (validPairs T).ncard≤(good T).ncard+L*((L+1)*2^K) := by
  let A := validPairs T
  let C := discarded T
  have bound : (A\C).ncard≤(good T).ncard := by
    rw [← Set.InjOn.ncard_image (kept_inj T),←image_exact T]
    exact Set.ncard_le_ncard (Set.image_mono Set.sdiff_subset) (Set.toFinite _)
  have bc : (A∩C).ncard≤C.ncard := Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
  have de : A\C ∪ A∩C = A := by
    ext p
    constructor
    · rintro (a|a) <;> exact a.1
    · intro h
      by_cases z : p∈C
      · exact Or.inr ⟨h,z⟩
      · exact Or.inl ⟨h,z⟩
  have disj : Disjoint (A\C) (A∩C) := Set.disjoint_left.mpr (fun _ a b => a.2 b.2)
  constructor
  · rw [←image_exact T]
    exact Set.ncard_image_le (Set.toFinite _)
  · change A.ncard≤_
    rw [←de,Set.ncard_union_eq disj]
    exact Nat.add_le_add bound (bc.trans (discarded_card T small))

end OverlapUnionBudget
#print axioms OverlapUnionBudget.sharp_collision_budget
