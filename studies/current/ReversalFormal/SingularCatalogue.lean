import ReversalFormal.AlphabetReversal

namespace ReversalFormal.AlphabetReversal
open scoped BigOperators
variable {Q A : Type*}

def Pure (D : Machine Q A) (w : List A) : Prop :=
  ∀ a ∈ w, Function.Bijective (fun q => D.step q a)

def Singular (D : Machine Q A) (a : A) : Prop :=
  ¬Function.Bijective (fun q => D.step q a)

/-- The zero-step entry is the seed. Other entries are candidate outputs of
a single singular letter, without assuming their predecessors are reached. -/
def Catalogue (D : Machine Q A) (X : Mask Q) : Prop :=
  X=D.final ∨ ∃ a, Singular D a ∧ PullbackCompatible (fun q => D.step q a) X

def CatalogueEdge (D : Machine Q A) (X Y : Mask Q) : Prop :=
  ∃ w a, Pure D w ∧ Singular D a ∧ pre D a (applyWord D w X)=Y

def CatalogueHit (D : Machine Q A) (X : Mask Q) : Prop :=
  Relation.ReflTransGen (CatalogueEdge D) D.final X

theorem catalogue_edge_into (D : Machine Q A) (X Y : Mask Q)
    (E : CatalogueEdge D X Y) : Catalogue D Y := by
  obtain ⟨w,a,_,A,rfl⟩ := E
  exact Or.inr ⟨a,A,fun _ _ K => congrArg (applyWord D w X) K⟩

theorem catalogue_paths_stay (D : Machine Q A) (X : Mask Q)
    (H : CatalogueHit D X) : Catalogue D X := by
  cases H with
  | refl => exact Or.inl rfl
  | tail _ t => exact catalogue_edge_into D _ _ t

/-- A catalogue path selects only actually obtainable entry masks. From its
last entry, a final pure permutation segment may produce the observed mask. -/
theorem catalogue_hit_exact (D : Machine Q A) (Y : Mask Q) :
    Hit D Y ↔ ∃ X : Mask Q, CatalogueHit D X ∧ ∃ w, Pure D w ∧ applyWord D w X=Y := by
  constructor
  · rintro ⟨w,rfl⟩
    induction w with
    | nil => exact ⟨D.final,.refl,[],fun _ h => (List.not_mem_nil h).elim,rfl⟩
    | cons a w ih =>
      obtain ⟨X,E,v,V,W⟩ := ih
      by_cases S : Singular D a
      · have H : CatalogueEdge D X (pre D a (applyWord D w D.final)) :=
          ⟨v,a,V,S,congrArg (pre D a) W⟩
        exact ⟨_,E.tail H,[],fun _ h => (List.not_mem_nil h).elim,rfl⟩
      · have B : Function.Bijective (fun q => D.step q a) := by
          classical
          exact Classical.byContradiction S
        refine ⟨X,E,a::v,?_,?_⟩
        · intro b mem
          rcases List.mem_cons.mp mem with rfl|h
          · exact B
          · exact V b h
        · exact congrArg (pre D a) W
  · rintro ⟨X,E,v,_,rfl⟩
    have J : Hit D X := by
      induction E with
      | refl => exact ⟨[],rfl⟩
      | tail _ edge ih =>
        obtain ⟨w,a,_,_,rfl⟩ := edge
        exact (ih.word w).word [a]
    exact J.word v

/-- Direct product of image bits has exactly one mask for each compatible
output. Bit assignments that differ on an image point differ on its fiber. -/
noncomputable def kernelMaskEquiv (f : Q → Q) :
    Mask (Set.range f) ≃ {X : Mask Q // PullbackCompatible f X} := by
  classical
  let L (B : Mask (Set.range f)) : {X : Mask Q // PullbackCompatible f X} :=
    ⟨fun q => B ⟨f q,⟨q,rfl⟩⟩,fun _ _ E => congrArg B (Subtype.ext E)⟩
  refine Equiv.ofBijective L ⟨?_,?_⟩
  · intro X Y E
    funext r
    obtain ⟨r,⟨q,hq⟩⟩ := r
    subst r
    exact congrFun (congrArg Subtype.val E) q
  · intro X
    obtain ⟨Y,H⟩ := (pullback_exists_iff f X.val).mpr X.prop
    exact ⟨(fun r => Y r.val),Subtype.ext (funext H)⟩

theorem kernelMask_count [Finite Q] (f : Q → Q) :
    Nat.card {X : Mask Q // PullbackCompatible f X}=2^Nat.card (Set.range f) := by
  rw [←Nat.card_congr (kernelMaskEquiv f),Nat.card_fun]
  simp

abbrev CatalogueVertex (D : Machine Q A) := {X : Mask Q // Catalogue D X}

def toCatalogue (D : Machine Q A) (b : Unit ⊕
      (Σ a : {a : A // Singular D a}, {X : Mask Q // PullbackCompatible (fun q => D.step q a.val) X})) :
    CatalogueVertex D := match b with
  | .inl () => ⟨D.final,Or.inl rfl⟩
  | .inr ⟨a,X⟩ => ⟨X.val,Or.inr ⟨a.val,a.prop,X.prop⟩⟩

theorem toCatalogue_surj (D : Machine Q A) : Function.Surjective (toCatalogue D) := by
  rintro ⟨X,H⟩
  rcases H with rfl|⟨a,S,K⟩
  · exact ⟨.inl (),rfl⟩
  · exact ⟨.inr ⟨⟨a,S⟩,⟨X,K⟩⟩,rfl⟩

theorem catalogue_card_bound [Fintype Q] [Fintype A] (D : Machine Q A) :
    letI : Fintype {a : A // Singular D a} := Fintype.ofFinite _
    Nat.card (CatalogueVertex D) ≤
      1+∑ a : {a : A // Singular D a}, 2^Nat.card (Set.range (fun q => D.step q a.val)) := by
  classical
  letI : Fintype {a : A // Singular D a} := Fintype.ofFinite _
  have Z := Nat.card_le_card_of_surjective (toCatalogue D) (toCatalogue_surj D)
  have U : Nat.card Unit=1 := by simp
  rw [Nat.card_sum,Nat.card_sigma,U] at Z
  simp only [kernelMask_count] at Z
  exact Z

noncomputable def catalogueResidualEquiv (D : Machine Q A) :
    Residual D ≃ {Y : Mask (AccessiblePart D) //
      ∃ X, CatalogueHit (trim D) X ∧
        ∃ w, Pure (trim D) w ∧ applyWord (trim D) w X=Y} :=
  (arbitraryResidualEquiv D).trans (Equiv.subtypeEquivRight (catalogue_hit_exact (trim D)))

end ReversalFormal.AlphabetReversal
