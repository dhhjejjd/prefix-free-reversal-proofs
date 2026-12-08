import ReversalFormal.SelectorIdealArithmetic
import ReversalFormal.SelectorCollisionCounting

namespace SelectorWeightedPlacements
open SelectorIdealArithmetic SelectorCollisionCounting
open scoped BigOperators
variable {L W : ℕ}

def lower (i : Fin (W+1)) : Fin i.val ↪ Fin (W+1) :=
  ⟨fun j => ⟨j.val,j.isLt.trans i.isLt⟩,fun _ _ e => Fin.ext (congrArg (fun z : Fin (W+1) => z.val) e)⟩

def block (i : Fin (W+1)) (S : Finset (Fin i.val)) : Finset (Fin (W+1)) :=
  insert i (S.map (lower i))

theorem block_mem {i : Fin (W+1)} (S : Finset (Fin i.val)) (j : Fin (W+1))
    (h : j∈block i S) : j ≤ i := by
  rcases Finset.mem_insert.mp h with rfl|h
  · exact le_rfl
  · obtain ⟨t,_,rfl⟩ := Finset.mem_map.mp h
    exact Nat.le_of_lt t.isLt

theorem block_tag (i : Fin (W+1)) (S : Finset (Fin i.val)) : i∈block i S :=
  Finset.mem_insert_self _ _

theorem block_inj (i : Fin (W+1)) : Function.Injective (block i) := by
  intro S U e
  ext j
  have H (X : Finset (Fin i.val)) : lower i j∈block i X ↔ j∈X := by
    have ne : lower i j≠i := fun E => Nat.ne_of_lt j.isLt (congrArg Fin.val E)
    simp [block,ne]
  rw [← H S,← H U,e]

theorem block_surj (S : Finset (Fin (W+1))) (h : S.Nonempty) :
    ∃ (i : Fin (W+1)) (U : Finset (Fin i.val)), block i U=S := by
  let i := S.max' h
  let U := Finset.univ.filter (fun j : Fin i.val => lower i j∈S)
  refine ⟨i,U,?_⟩
  have im := S.max'_mem h
  ext j
  constructor
  · intro m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact im
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_map.mp m
      exact (Finset.mem_filter.mp hk).2
  · intro m
    have hm : j ≤ i := S.le_max' _ m
    by_cases eq : j=i
    · exact eq ▸ block_tag i U
    · have lt : j.val < i.val := lt_of_le_of_ne hm (fun e => eq (Fin.ext e))
      let k : Fin i.val := ⟨j.val,lt⟩
      exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,m⟩,Fin.ext rfl⟩)

def selectorSet (e : Fin (W+1) ↪ Position L) : Finset (Position L) :=
  Finset.univ.map e

def components (e : Fin (W+1) ↪ Position L) :=
  Σ i : Fin (W+1), Finset (Fin i.val) × Fin ((e i).val+1)

def placeOf (e : Fin (W+1) ↪ Position L) (x : components e) : Placement L :=
  ((block x.1 x.2.1).map e, ⟨x.2.2.val,x.2.2.isLt.trans_le (e x.1).isLt⟩)

theorem placeOf_valid (e : Fin (W+1) ↪ Position L) (order : StrictAnti e) (x : components e) :
    placeOf e x∈validPairs (selectorSet e) := by
  refine ⟨Finset.map_subset_map.mpr (Finset.subset_univ _),?_ ,?_⟩
  · exact Finset.nonempty_iff_ne_empty.mp
      ⟨e x.1,Finset.mem_map.mpr ⟨x.1,block_tag _ _,rfl⟩⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    have a := order.antitone (block_mem _ _ hj)
    exact (Nat.le_of_lt_succ x.2.2.isLt).trans a

theorem placeOf_inj (e : Fin (W+1) ↪ Position L) : Function.Injective (placeOf e) := by
  rintro ⟨i,S,j⟩ ⟨i',S',j'⟩ eq
  have eq1 : block i S = block i' S' := Finset.map_injective e (congrArg Prod.fst eq)
  have u : i∈block i' S' := eq1 ▸ block_tag i S
  have v : i'∈block i S := eq1.symm ▸ block_tag i' S'
  have ei : i=i' := le_antisymm (block_mem _ _ u) (block_mem _ _ v)
  subst i'
  have E := block_inj i eq1
  subst S'
  have H : j.val=j'.val := congrArg (Fin.val ∘ Prod.snd) eq
  rw [show j=j' from Fin.ext H]

theorem placeOf_surj (e : Fin (W+1) ↪ Position L) (p : Placement L)
    (hp : p∈validPairs (selectorSet e)) : ∃ x, placeOf e x=p := by
  let I := Finset.univ.filter (fun i => e i∈p.1)
  have E : I.map e=p.1 := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (hp.1 hi)
      exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  have ne : I.Nonempty := by
    by_contra! N
    rw [N,Finset.map_empty] at E
    exact hp.2.1 E.symm
  obtain ⟨i,S,es⟩ := block_surj I ne
  have Hi : e i∈p.1 := by
    rw [← E,← es]
    exact Finset.mem_map.mpr ⟨i,block_tag _ _,rfl⟩
  refine ⟨⟨i,S,⟨p.2.val,Nat.lt_succ_of_le (hp.2.2 _ Hi)⟩⟩,?_⟩
  exact Prod.ext (by change (block i S).map e=p.1; rw [es,E]) (Fin.ext rfl)

theorem weight_is_placements (e : Fin (W+1) ↪ Position L) (order : StrictAnti e) :
    (validPairs (selectorSet e)).ncard = weight (fun i => (e i).val) := by
  classical
  have eq : validPairs (selectorSet e) = Set.range (placeOf e) := by
    ext p
    constructor
    · exact placeOf_surj e p
    · rintro ⟨x,rfl⟩
      exact placeOf_valid e order x
  rw [eq,Set.ncard_range_of_injective (placeOf_inj e)]
  letI : Fintype (components e) := inferInstanceAs (Fintype (Σ i : Fin (W+1), Finset (Fin i.val) × Fin ((e i).val+1)))
  rw [Nat.card_eq_fintype_card]
  change Fintype.card (Σ i : Fin (W+1), Finset (Fin i.val) × Fin ((e i).val+1)) = _
  rw [Fintype.card_sigma]
  simp [weight,Nat.mul_comm]

end SelectorWeightedPlacements
#print axioms SelectorWeightedPlacements.weight_is_placements
