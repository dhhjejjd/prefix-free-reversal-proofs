import ReversalFormal.SharedReverseCardinality
import ReversalFormal.SelectorCollisionRepair

namespace SelectorCollisionCounting
open SharedReverseSimulation SharedReverseQuotients SharedReverseCardinality
open SharedUnaryTail SharedSelectorSupports SelectorCollisionRepair

abbrev Position (L : ℕ) := Fin (L+1)
abbrev Placement (L : ℕ) := Finset (Position L) × Position L

def validPairs {L : ℕ} (T : Finset (Position L)) : Set (Placement L) :=
  {p | p.1⊆T ∧ p.1≠∅ ∧ ∀ i∈p.1, p.2.val ≤ i.val}

def drop {L : ℕ} (p : Placement L) : Finset ℕ := strip (support p.1) p.2.val

theorem mem_drop {L : ℕ} (p : Placement L) (x : ℕ) :
    x∈drop p ↔ x+p.2.val∈support p.1 := mem_strip_iff _ _ _

theorem alternate_drop {L : ℕ} (p : Placement L) (hp : ∀ i∈p.1, p.2.val ≤ i.val) :
    drop p = p.1.image (fun x => x.val-p.2.val) := by
  ext x
  rw [mem_drop]
  constructor
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨i,hi,by change i.val=x+p.2.val at he; omega⟩
  · intro h
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨i,hi,by have := hp i hi; omega⟩

theorem card_drop {L : ℕ} (T : Finset (Position L)) (p : Placement L) (hp : p∈validPairs T) :
    (drop p).card=p.1.card := by
  rw [alternate_drop p hp.2.2]
  apply Finset.card_image_of_injOn
  intro x hx y hy eq
  have := hp.2.2 x hx
  have := hp.2.2 y hy
  change x.val-p.2.val=y.val-p.2.val at eq
  exact Fin.ext (by omega)

theorem drop_pos {L : ℕ} {T : Finset (Position L)} (p : Placement L) (hp : p∈validPairs T) :
    drop p≠∅ := by
  intro h
  have c := card_drop T p hp
  rw [h,Finset.card_empty] at c
  exact hp.2.1 (Finset.card_eq_zero.mp c.symm)

theorem image_exact {L : ℕ} (T : Finset (Position L)) :
    drop '' validPairs T = good T := by
  ext S
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨⟨p.2.val,?_⟩,drop_pos p hp⟩
    intro i hi
    obtain ⟨x,hx,e⟩ := Finset.mem_image.mp ((mem_drop p i).mp hi)
    exact Finset.mem_image.mpr ⟨x,hp.1 hx,e⟩
  · rintro ⟨⟨j,hj⟩,non⟩
    have jl : j≤L := by
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr non
      have b := support_bound T _ (hj i hi)
      omega
    let U := T.filter (fun i => ∃ x∈S, x+j=i.val)
    let p : Placement L := (U,⟨j,Nat.lt_succ_of_le jl⟩)
    have eq : drop p=S := by
      ext x
      rw [mem_drop]
      constructor
      · intro h
        obtain ⟨i,hi,e⟩ := Finset.mem_image.mp h
        change i.val=x+j at e
        obtain ⟨y,hy,he⟩ := (Finset.mem_filter.mp hi).2
        have : y=x := by omega
        simpa [this] using hy
      · intro h
        obtain ⟨i,hi,e⟩ := Finset.mem_image.mp (hj x h)
        exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,x,h,e.symm⟩,e⟩
    refine ⟨p,⟨Finset.filter_subset _ _,?_,?_⟩,eq⟩
    · intro h
      have bad : drop p=∅ := by
        unfold drop
        rw [h]
        simp [support,strip]
      exact non (eq.symm.trans bad)
    · intro i hi
      obtain ⟨_,_,e⟩ := (Finset.mem_filter.mp hi).2
      change j ≤ i.val
      omega

theorem recover {L : ℕ} {T : Finset (Position L)} (p : Placement L) (hp : p∈validPairs T) :
    shiftSupport (drop p) p.2.val = support p.1 := by
  ext i
  constructor
  · intro hi
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hi
    exact (mem_drop p u).mp hu
  · intro hi
    obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hi
    have h := hp.2.2 u hu
    refine Finset.mem_map.mpr ⟨i-p.2.val,(mem_drop p _).mpr ?_,?_⟩
    · rw [Nat.sub_add_cancel (by omega)]
      exact hi
    · exact Nat.sub_add_cancel (by omega)

theorem support_inj {L : ℕ} : Function.Injective (support (L:=L)) := by
  intro U V eq
  ext i
  have k (X : Finset (Position L)) : i.val ∈ support X ↔ i∈X := by
    simp [support,Fin.val_inj]
  rw [← k U,← k V,eq]

theorem large_inj {L K : ℕ} (T : Finset (Position L))
    (small : ∀ d>0,(overlap (support T) d).card≤K) :
    Set.InjOn drop (validPairs T ∩ {p | K<p.1.card}) := by
  intro p hp q hq e
  have placed' (u : Placement L) (hu : u∈validPairs T) :
      placed (support T) (drop u) u.2.val := by
    intro i hi
    obtain ⟨x,hx,E⟩ := Finset.mem_image.mp ((mem_drop u i).mp hi)
    exact Finset.mem_image.mpr ⟨x,hu.1 hx,E⟩
  have big : K<(drop p).card := by rw [card_drop T p hp.1]; exact hp.2
  have eq := large_shape_has_unique_placement (support T) (drop p) K p.2.val q.2.val
    small big (placed' p hp.1) (e.symm ▸ placed' q hq.1)
  have rr := recover p hp.1
  rw [e,eq,recover q hq.1] at rr
  exact Prod.ext (support_inj rr.symm) (Fin.ext eq)

def short (T : Finset (Position L)) (K : ℕ) : Set (Finset (Position L)) :=
  {S | S⊆T ∧ S.card≤K}

theorem collision_budget {L K : ℕ} (T : Finset (Position L))
    (small : ∀ d>0,(overlap (support T) d).card≤K) :
    (good T).ncard≤(validPairs T).ncard ∧
      (validPairs T).ncard≤(good T).ncard+(L+1)*(short T K).ncard := by
  let large := validPairs T ∩ {p : Placement L | K<p.1.card}
  let smallP := validPairs T ∩ {p : Placement L | p.1.card≤K}
  have disj : Disjoint large smallP := by
    apply Set.disjoint_left.mpr
    intro x a b
    have la : K<x.1.card := a.2
    have sb : x.1.card≤K := b.2
    omega
  have union : large ∪ smallP=validPairs T := by
    ext p
    constructor
    · rintro (a|a) <;> exact a.1
    · intro h
      by_cases e : K<p.1.card
      · exact Or.inl ⟨h,e⟩
      · exact Or.inr ⟨h,by exact Nat.le_of_not_gt e⟩
  have a : large.ncard≤(good T).ncard := by
    rw [← Set.InjOn.ncard_image (large_inj T small),← image_exact T]
    exact Set.ncard_le_ncard (Set.image_mono Set.inter_subset_left) (Set.toFinite _)
  have b : smallP.ncard≤(short T K).ncard*(L+1) := by
    have incl : smallP ⊆ (short T K) ×ˢ (Set.univ : Set (Position L)) :=
      fun _ p => ⟨⟨p.1.1,p.2⟩,Set.mem_univ _⟩
    have b := Set.ncard_le_ncard incl (Set.toFinite _)
    simpa [Set.ncard_prod, Nat.card_eq_fintype_card] using b
  constructor
  · rw [← image_exact T]
    exact Set.ncard_image_le (Set.toFinite (validPairs T))
  · rw [← union,Set.ncard_union_eq disj,Nat.mul_comm (L+1)]
    omega

end SelectorCollisionCounting
#print axioms SelectorCollisionCounting.collision_budget
