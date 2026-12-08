import ReversalFormal.SelectorWeightedPlacements

namespace SelectorPerturbation
open SelectorIdealArithmetic SelectorWeightedPlacements SelectorCollisionCounting
open SharedReverseSimulation SharedReverseCardinality SelectorCollisionRepair
open scoped BigOperators

variable {W : ℕ}

def coords (x : Fin (W+1)→ℕ) : Finset ℕ := Finset.univ.image x

theorem coords_mem (x : Fin (W+1)→ℕ) (i : ℕ) :
    i∈coords x ↔ ∃ j, x j=i := by simp [coords]

def digit {W : ℕ} (b : Fin W→Bool) : Fin (W+1)→ℕ :=
  Fin.cases 0 (fun j => if b j then 1 else 0)

theorem same_bucket (x : Fin (W+1)→ℕ) (m : ℕ) (b : Fin W→Bool) (d : ℕ)
    (i j i' j' : Fin (W+1)) (h : StrictAnti x) (hd : 0<d)
    (e : perturbed x m b i+d=perturbed x m b j)
    (e' : perturbed x m b i'+d=perturbed x m b j') :
    x j - x i = x j' - x i' ∧ 0 < x j - x i := by
  have anti := ordered_perturbation x m b h
  have lt : j < i := by
    by_contra! H
    have K := anti.antitone H
    omega
  have lt' : j' < i' := by
    by_contra! H
    have K := anti.antitone H
    omega
  have a := h lt
  have a' := h lt'
  have h1 := bits_bound b i
  have h2 := bits_bound b j
  have h3 := bits_bound b i'
  have h4 := bits_bound b j'
  unfold perturbed at e e'
  omega

theorem overlap_survives (x : Fin (W+1)→ℕ) (m : ℕ) (b : Fin W→Bool)
    (h : StrictAnti x) (K : ℕ)
    (bound : ∀ d>0,(overlap (coords x) d).card≤K) :
    ∀ d>0,(overlap (coords (perturbed x m b)) d).card≤K := by
  classical
  intro d hd
  let y := perturbed x m b
  let U := overlap (coords y) d
  have Y := (ordered_perturbation x m b h).injective
  by_cases empty : U=∅
  · change U.card≤K
    simp [empty]
  obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨ha₁,ha₂⟩ := Finset.mem_filter.mp ha
  obtain ⟨i,hi⟩ := (coords_mem y a).mp ha₁
  obtain ⟨j,hj⟩ := (coords_mem y (a+d)).mp ha₂
  have e : y i+d=y j := by omega
  let t := x j-x i
  have tp : 0<t := (same_bucket x m b d i j i j h hd e e).2
  let get (z : ℕ) : Fin (W+1) :=
    if hz : ∃ i, y i=z then Classical.choose hz else 0
  have get_eq {z : ℕ} (hz : z∈coords y) : y (get z)=z := by
    have E := (coords_mem y z).mp hz
    simpa [get,E] using Classical.choose_spec E
  have le : U.card≤(overlap (coords x) t).card := by
    apply Finset.card_le_card_of_injOn (fun a => x (get a))
    · intro z hz
      have E := Finset.mem_filter.mp hz
      have P := get_eq E.1
      obtain ⟨k,ek⟩ := (coords_mem y (z+d)).mp E.2
      have ee : y (get z)+d=y k := by omega
      have Td := (same_bucket x m b d (get z) k i j h hd ee e)
      have xx : x (get z)+t=x k := by dsimp [t]; omega
      exact Finset.mem_filter.mpr ⟨(coords_mem x _).mpr ⟨_,rfl⟩,xx ▸ (coords_mem x _).mpr ⟨_,rfl⟩⟩
    · intro z hz z' hz' eq
      have P := get_eq (Finset.mem_filter.mp hz).1
      have P' := get_eq (Finset.mem_filter.mp hz').1
      have Z := h.injective eq
      rw [Z] at P
      exact P.symm.trans P'
  exact le.trans (bound t tp)

def positionEmbedding (x : Fin (W+1)→ℕ) (h : StrictAnti x) :
    Fin (W+1) ↪ Position (x 0) :=
  ⟨fun i => ⟨x i,Nat.lt_succ_of_le (h.antitone (Fin.zero_le i))⟩,
    fun _ _ e => h.injective (congrArg (fun t : Position (x 0) => t.val) e)⟩

theorem actual_support (x : Fin (W+1)→ℕ) (h : StrictAnti x) :
    support (selectorSet (positionEmbedding x h))=coords x := by
  ext i
  rw [coords_mem]
  constructor
  · intro hi
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hv
    exact ⟨j,e⟩
  · rintro ⟨j,rfl⟩
    exact Finset.mem_image.mpr ⟨positionEmbedding x h j,Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩,rfl⟩

theorem selectors_from_arithmetic (x : Fin (W+1)→ℕ) (h : StrictAnti x) :
    let T := selectorSet (positionEmbedding x h)
    T.card=W+1 ∧ Fin.last (x 0)∈T ∧ (validPairs T).ncard=weight x := by
  refine ⟨by simp [selectorSet],?_,?_⟩
  · exact Finset.mem_map.mpr ⟨0,Finset.mem_univ _,Fin.ext rfl⟩
  · exact weight_is_placements _ (fun _ _ l => h l)

end SelectorPerturbation
#print axioms SelectorPerturbation.overlap_survives
#print axioms SelectorPerturbation.selectors_from_arithmetic
