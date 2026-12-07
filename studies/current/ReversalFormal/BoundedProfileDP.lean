import ReversalFormal.WeightedProfileEdges
import Mathlib.Algebra.Order.Pi
import Mathlib.Algebra.BigOperators.Pi

namespace ReversalFormal.AlphabetReversal

section Dynamic
variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev Vector (J : Type*) := J → Nat

/-- True exactly when each coordinate lies within the given rectangular box. -/
def GridFits (cap v : Vector J) : Prop := ∀ i, v i ≤ cap i

instance (cap v : Vector J) : Decidable (GridFits cap v) :=
  Fintype.decidableForallFintype

/-- The chosen sublist is inductively represented, keeping multiplicities of
identical item vectors but not of the same occurrence. -/
inductive Selected : List (Vector J) → Vector J → Prop where
  | nil : Selected [] 0
  | skip (x) : Selected l v → Selected (x :: l) v
  | take (x) : Selected l v → Selected (x :: l) (v + x)

/-- Stores each reachable vector just once. The universe of occupied entries
has at most ∏ i, (cap i + 1) cells, regardless of the number of items. -/
def boundedGrid (cap : Vector J) : List (Vector J) → Finset (Vector J)
  | [] => {0}
  | x :: l =>
      let table := boundedGrid cap l
      table ∪ (table.image (fun v => v+x)).filter (GridFits cap)

theorem boundedGrid_exact (cap : Vector J) (l : List (Vector J)) (v : Vector J) :
    v ∈ boundedGrid cap l ↔ GridFits cap v ∧ Selected l v := by
  induction l generalizing v with
  | nil =>
    constructor
    · intro h
      have hv : v = 0 := Finset.mem_singleton.mp h
      subst v
      exact ⟨fun _ => Nat.zero_le _,Selected.nil⟩
    · rintro ⟨_,h⟩
      cases h
      exact Finset.mem_singleton_self 0
  | cons x l ih =>
    simp only [boundedGrid,Finset.mem_union,Finset.mem_filter,Finset.mem_image,ih]
    constructor
    · rintro (⟨B,H⟩ | ⟨⟨u,⟨B,H⟩,rfl⟩,G⟩)
      · exact ⟨B,Selected.skip x H⟩
      · exact ⟨G,Selected.take x H⟩
    · rintro ⟨G,H⟩
      cases H with
      | skip _ H => exact Or.inl ⟨G,H⟩
      | take _ H =>
        exact Or.inr ⟨⟨_,⟨fun i => (Nat.le_add_right _ _).trans (G i),H⟩,rfl⟩,G⟩

theorem boundedGrid_card (cap : Vector J) (l : List (Vector J)) :
    (boundedGrid cap l).card ≤ ∏ i, (cap i + 1) := by
  classical
  let f : ↥(boundedGrid cap l) → ∀ i, Fin (cap i + 1) := fun v i =>
    ⟨v.val i,Nat.lt_succ_of_le ((boundedGrid_exact cap l v.val).mp v.prop |>.1 i)⟩
  have A := Fintype.card_le_of_injective f (by
    intro u v e
    apply Subtype.ext
    exact funext (fun i => congrArg Fin.val (congrFun e i)))
  simpa only [Fintype.card_coe,Fintype.card_pi,Fintype.card_fin] using A

theorem selected_assignment {K : Type*} [DecidableEq K] (f : K → Vector J)
    (l : List K) (N : l.Nodup) (v : Vector J) :
    Selected (l.map f) v ↔ ∃ X : Mask K, (∑ k ∈ l.toFinset, if X k = true then f k else 0) = v := by
  induction l generalizing v with
  | nil =>
    simp only [List.map_nil,List.toFinset_nil,Finset.sum_empty]
    exact ⟨fun h => by cases h; exact ⟨fun _ => false,rfl⟩,
      fun ⟨_,h⟩ => h ▸ Selected.nil⟩
  | cons k l ih =>
    have absent : k ∉ l.toFinset := by simpa using (List.nodup_cons.mp N).1
    have tail := (List.nodup_cons.mp N).2
    have W (X : Mask K) (b : Bool) :
        (∑ j ∈ l.toFinset, if Function.update X k b j = true then f j else 0) =
          ∑ j ∈ l.toFinset, if X j = true then f j else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      have ne : j ≠ k := fun e => absent (e ▸ hj)
      rw [Function.update_of_ne ne]
    simp only [List.map_cons,List.toFinset_cons,Finset.sum_insert absent]
    constructor
    · intro H
      cases H with
      | skip _ H =>
        obtain ⟨X,E⟩ := (ih tail _).mp H
        refine ⟨Function.update X k false,?_⟩
        simp [W,E]
      | take _ H =>
        obtain ⟨X,E⟩ := (ih tail _).mp H
        refine ⟨Function.update X k true,?_⟩
        simp [W,E,add_comm]
    · rintro ⟨X,rfl⟩
      have H := (ih tail _).mpr ⟨X,rfl⟩
      by_cases b : X k = true
      · simpa [b,add_comm] using Selected.take (f k) H
      · simpa [b] using Selected.skip (f k) H

end Dynamic
section EdgeTable
variable {I A : Type*} {B : I → Type*} [Fintype I] [∀ i, Fintype (B i)]
variable [DecidableEq I] [∀ i, DecidableEq (B i)]

def edgeCap : Vector (I ⊕ I) :=
  Sum.elim (fun i => Fintype.card (B i)) (fun i => Fintype.card (B i))

def profilePair (p r : BlockShape B) : Vector (I ⊕ I) :=
  Sum.elim (fun i => (p i).val) (fun i => (r i).val)

def destinationVector (D : Machine (Σ i, B i) A) (a : A) (v : Σ i, B i) :
    Vector (I ⊕ I) :=
  Sum.elim (fun i => if v.1 = i then 1 else 0)
    (fun i => (Finset.univ.filter (fun x : B i => D.step ⟨i,x⟩ a = v)).card)

theorem destinationVector_fiber (D : Machine (Σ i, B i) A) (a : A)
    (v : Σ i, B i) (i : I) : destinationVector D a v (.inr i) = fiberWeight D a i v := by
  classical
  have E : ↥(Finset.univ.filter (fun x : B i => D.step ⟨i,x⟩ a = v)) ≃
      {x : B i // D.step ⟨i,x⟩ a = v} := Equiv.subtypeEquivRight (by simp)
  change (Finset.univ.filter _).card = _
  rw [fiberWeight,←Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem destination_total (D : Machine (Σ i, B i) A) (a : A)
    (X : Mask (Σ i, B i)) :
    (∑ v : Σ i, B i, if X v = true then destinationVector D a v else 0) =
      profilePair (blockProfile X) (blockProfile (pre D a X)) := by
  classical
  funext x
  rw [Finset.sum_apply]
  cases x with
  | inr i =>
    rw [show profilePair (blockProfile X) (blockProfile (pre D a X)) (.inr i) =
      (blockProfile (pre D a X) i).val from rfl,weightedPullback_spec,weightedPullback]
    apply Finset.sum_congr rfl
    intro v _
    by_cases E : X v = true <;> simp [E,destinationVector_fiber]
  | inl i =>
    change _ = (support (fun x : B i => X ⟨i,x⟩)).card
    rw [Fintype.sum_sigma]
    have E (j : I) :
        (∑ y : B j, (if X ⟨j,y⟩ = true then destinationVector D a ⟨j,y⟩ else 0) (.inl i)) =
          if j = i then (support (fun x : B i => X ⟨i,x⟩)).card else 0 := by
      simp only [ite_apply,destinationVector,Sum.elim_inl,Pi.zero_apply]
      by_cases K : j = i
      · subst j
        simp only [if_pos rfl]
        rw [←Finset.sum_filter]
        simp [support]
      · simp [K]
    simp_rw [E]
    simp

/-- Input list may be supplied in any order. All destinations must appear
once. This avoids a dependence on noncomputable enumeration in edgeTable. -/
def edgeTable (D : Machine (Σ i, B i) A) (a : A) (l : List (Σ i, B i)) :
    Finset (Vector (I ⊕ I)) :=
  boundedGrid (edgeCap (B:=B)) (l.map (destinationVector D a))

theorem edgeTable_exact (D : Machine (Σ i, B i) A) (a : A) (l : List (Σ i, B i))
    (N : l.Nodup) (F : l.toFinset = Finset.univ) (p r : BlockShape B) :
    profilePair p r ∈ edgeTable D a l ↔
      ∃ X, blockProfile X = p ∧ blockProfile (pre D a X) = r := by
  rw [edgeTable,boundedGrid_exact,selected_assignment _ _ N,F]
  have G : GridFits (edgeCap (B:=B)) (profilePair p r) := by
    rintro (i|i)
    · exact Nat.le_of_lt_succ (p i).isLt
    · exact Nat.le_of_lt_succ (r i).isLt
  simp only [G,true_and,destination_total]
  constructor
  · rintro ⟨X,E⟩
    refine ⟨X,funext (fun i => Fin.ext (congrFun E (.inl i))),?_⟩
    exact funext (fun i => Fin.ext (congrFun E (.inr i)))
  · rintro ⟨X,rfl,rfl⟩
    exact ⟨X,rfl⟩

def TableEdge (D : Machine (Σ i, B i) A) (l : List (Σ i, B i)) (p r : BlockShape B) : Prop :=
  ∃ a, profilePair p r ∈ edgeTable D a l

theorem tableEdge_rel (D : Machine (Σ i, B i) A) (l : List (Σ i, B i))
    (N : l.Nodup) (F : l.toFinset = Finset.univ) :
    TableEdge D l = ProfileEdge D blockProfile := by
  funext p r
  apply propext
  simp only [TableEdge,ProfileEdge,edgeTable_exact D _ l N F]

theorem block_table_count (D : Machine (Σ i, B i) A) (l : List (Σ i, B i))
    (N : l.Nodup) (F : l.toFinset = Finset.univ) (acc : Accessible D) (H : HasBlockSymmetry D) :
    letI : Fintype {p : BlockShape B // Relation.ReflTransGen (TableEdge D l) (blockProfile D.final) p} :=
      Fintype.ofFinite _
    Nat.card (Residual D) =
      ∑ p : {p : BlockShape B // Relation.ReflTransGen (TableEdge D l) (blockProfile D.final) p},
        ∏ i, (Fintype.card (B i)).choose (p.val i).val := by
  rw [tableEdge_rel D l N F]
  exact block_reversal_count D acc H

end EdgeTable

end ReversalFormal.AlphabetReversal
