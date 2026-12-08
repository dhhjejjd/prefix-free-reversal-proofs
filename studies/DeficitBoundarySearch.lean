import ReversalFormal.SuperpolyPhaseBudget

namespace ReversalFormal.DeficitBoundarySearch
open ReversalFormal ConcreteGateSaturation BinaryOptionalGate BinaryGateInduction
open LinearGateDrop LinearPhasePropagation BinaryGateResidualCount
set_option linter.unusedSectionVars false

section Abstract
variable {V : Type} [Fintype V] [DecidableEq V]

def walk (next : V → Bool → V) (x : V) (w : List Bool) : V :=
  w.foldl next x

def Flow (next : V → Bool → V) (x y : V) : Prop :=
  ∃ w, walk next x w=y

theorem flow_refl (next : V → Bool → V) (x : V) : Flow next x x :=
  ⟨[],rfl⟩

theorem flow_trans {next : V → Bool → V} {x y z : V}
    (A : Flow next x y) (B : Flow next y z) : Flow next x z := by
  obtain ⟨u,U⟩ := A
  obtain ⟨v,W⟩ := B
  refine ⟨u++v,?_⟩
  simp only [walk,List.foldl_append] at *
  rwa [U]

def FromSeed (next : V → Bool → V) (seeds : Finset V) (x : V) :=
  ∃ z∈seeds, Flow next z x

noncomputable def ancestors (next : V → Bool → V) (x : V) : Finset V := by
  classical exact Finset.univ.filter (fun y=>Flow next y x)

noncomputable def missing (next : V → Bool → V) (seeds : Finset V) : Finset V := by
  classical exact Finset.univ.filter (fun x=>¬FromSeed next seeds x)

theorem cutoff_exact (next : V → Bool → V) (seeds : Finset V) (B : ℕ)
    (promise : (missing next seeds).card≤B) (x : V) :
    FromSeed next seeds x ↔
      (∃ z∈seeds, z∈ancestors next x) ∨ B<(ancestors next x).card := by
  classical
  constructor
  · rintro ⟨z,Z,H⟩
    exact Or.inl ⟨z,Z,Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩⟩
  · rintro (⟨z,Z,H⟩|H)
    · exact ⟨z,Z,(Finset.mem_filter.mp H).2⟩
    · by_contra N
      have incl : ancestors next x ⊆ missing next seeds := by
        intro y W
        have A := (Finset.mem_filter.mp W).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun ⟨z,Z,T⟩=>N ⟨z,Z,flow_trans T A⟩⟩
      exact (not_le_of_gt H) ((Finset.card_le_card incl).trans promise)

/-- Forward scanning only missing successors recovers all of the missing
set, provided each missing vertex descends backwards to a known root. -/
theorem boundary_exact (next : V→Bool→V) (seeds H : Finset V) (root : V→Prop)
    (sound : ∀ x∈H, ¬ FromSeed next seeds x)
    (covered : ∀ x, ¬ FromSeed next seeds x → ∃ z, root z ∧ Flow next z x)
    (base : ∀ z, root z → z∈H)
    (closed : ∀ x∈H, ∀ a, ¬FromSeed next seeds (next x a) → next x a∈H) :
    H=missing next seeds := by
  classical
  ext x
  simp only [missing,Finset.mem_filter,Finset.mem_univ,true_and]
  refine ⟨sound x,fun N=>?_⟩
  obtain ⟨z,Z,w,W⟩ := covered x N
  have aux (v : V) (u : List Bool) :
      v∈H → ¬FromSeed next seeds (walk next v u) → walk next v u∈H := by
    induction u generalizing v with
    | nil => intro VH _; exact VH
    | cons a u ih =>
      intro VH M
      change ¬FromSeed next seeds (walk next (next v a) u) at M
      change walk next (next v a) u∈H
      apply ih
      · apply closed v VH a
        exact fun ⟨z,Z,T⟩=>M ⟨z,Z,flow_trans T ⟨u,rfl⟩⟩
      · exact M
  rw [←W] at N ⊢
  exact aux z w (base z Z) N

end Abstract

section Actual
variable {K : Type} [Fintype K] [DecidableEq K]

noncomputable def nextBoard (p : Equiv.Perm K) (G : Gate K) (X : Finset K) (a : Bool) : Finset K :=
  if a then shift p.symm X else imageHoles G X

def seedsBoard (G : Gate K) : Finset (Finset K) := {firstBoard G false,firstBoard G true}

theorem walk_word (start : K) (p : Equiv.Perm K) (G : Gate K) (X : Finset K) (w : Word) :
    play (machine start p G) (board X) w=board (walk (nextBoard p G) X w) := by
  induction w generalizing X with
  | nil => rfl
  | cons a w ih =>
    have A : pre (machine start p G) a (board X)=board (nextBoard p G X a) := by
      cases a
      · exact gate_word_step start p G X
      · simpa [nextBoard] using rotation_word start p G X 1
    rw [play_cons,A,ih]
    rfl

theorem word_reach_iff (start : K) (p : Equiv.Perm K) (G : Gate K) (X : Finset K) :
    Reach start p G X ↔ FromSeed (nextBoard p G) (seedsBoard G) X := by
  constructor
  · rintro ⟨w,W⟩
    cases w with
    | nil =>
      have E := congrFun W (.inr true)
      contradiction
    | cons a w =>
      refine ⟨firstBoard G a,by cases a <;> simp [seedsBoard],w,?_⟩
      have E : [a]++w=a::w := rfl
      rw [←E,play_append,first_board,walk_word] at W
      exact board_inj W
  · rintro ⟨z,Z,w,W⟩
    obtain E|E : z=firstBoard G false ∨ z=firstBoard G true := by
      simpa [seedsBoard] using Z
    · refine ⟨[false]++w,?_⟩
      rw [play_append,first_board,walk_word,←E,W]
    · refine ⟨[true]++w,?_⟩
      rw [play_append,first_board,walk_word,←E,W]

/-- Every missing board can be reached from a board with no long holes,
although of course it cannot be reached from an accepting-state seed. -/
theorem missing_grounded (start : K) (p : Equiv.Perm K) (G : Gate K) (P : Finset K)
    (align : ∀ X, LongHole (·∈P) X → ∃ k : ℕ,
      (conj (p^k) G).exit∈X ∧ Compatible (conj (p^k) G) X)
    (X : Finset K) (N : ¬ Reach start p G X) :
    ∃ Y, ¬ LongHole (·∈P) Y ∧ Flow (nextBoard p G) Y X := by
  suffices ∀ n (T : Finset K), T.card=n → ¬Reach start p G T →
      ∃ Y, ¬ LongHole (·∈P) Y ∧ Flow (nextBoard p G) Y T from this _ X rfl N
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T eq N
    by_cases B : LongHole (·∈P) T
    · obtain ⟨k,E,C⟩ := align T B
      let Q := conj (p^k) G
      let Z := preHoles Q T
      have exactZ : imageHoles Q Z=T := exact_pre Q T C E
      have strict : Z.card<n := by
        have A := pre_size Q T E
        have P := Finset.card_pos.mpr ⟨_,E⟩
        change Z.card≤T.card-1 at A
        omega
      obtain ⟨w,_,W⟩ := any_conjugate_word start p G Z k
      have step : Flow (nextBoard p G) Z T := by
        refine ⟨w,?_⟩
        rw [walk_word,exactZ] at W
        exact board_inj W
      have neg : ¬ Reach start p G Z := by
        intro Y
        obtain ⟨V,VH,F⟩ := (word_reach_iff start p G Z).mp Y
        exact N ((word_reach_iff start p G T).mpr ⟨V,VH,flow_trans F step⟩)
      obtain ⟨Y,YH,YZ⟩ := ih Z.card strict Z rfl neg
      exact ⟨Y,YH,flow_trans YZ step⟩
    · exact ⟨T,B,flow_refl _ _⟩

/-- Stop value is the true hole set for a forward scan using the
backwards cutoff test, when the phase and deficit promises hold. -/
theorem concrete_boundary_exact (start : K) (p : Equiv.Perm K) (G : Gate K) (P : Finset K)
    (align : ∀ X, LongHole (·∈P) X → ∃ k : ℕ,
      (conj (p^k) G).exit∈X ∧ Compatible (conj (p^k) G) X)
    (B : ℕ) (promise : (missing (nextBoard p G) (seedsBoard G)).card≤B)
    (H : Finset (Finset K))
    (sound : ∀ x∈H, ¬Reach start p G x)
    (base : ∀ x, ¬LongHole (·∈P) x → x∈H)
    (closed : ∀ x∈H, ∀ a,
      ¬((∃ z∈seedsBoard G, z∈ancestors (nextBoard p G) (nextBoard p G x a)) ∨
         B<(ancestors (nextBoard p G) (nextBoard p G x a)).card) → nextBoard p G x a∈H) :
    H=missing (nextBoard p G) (seedsBoard G) := by
  apply boundary_exact (root:=fun x=>¬LongHole (·∈P) x)
  · intro x X R
    exact sound x X ((word_reach_iff start p G x).mpr R)
  · intro x X
    exact missing_grounded start p G P align x
      (fun R=>X ((word_reach_iff start p G x).mp R))
  · exact base
  · intro x X a N
    exact closed x X a (fun U=>N ((cutoff_exact _ _ B promise _).mpr U))

theorem concrete_boundary_count (start : K) (p : Equiv.Perm K) (G : Gate K) (P : Finset K)
    (access : accessible (machine start p G))
    (align : ∀ X, LongHole (·∈P) X → ∃ k : ℕ,
      (conj (p^k) G).exit∈X ∧ Compatible (conj (p^k) G) X)
    (B : ℕ) (promise : (missing (nextBoard p G) (seedsBoard G)).card≤B)
    (H : Finset (Finset K))
    (sound : ∀ x∈H, ¬Reach start p G x)
    (base : ∀ x, ¬LongHole (·∈P) x → x∈H)
    (closed : ∀ x∈H, ∀ a,
      ¬((∃ z∈seedsBoard G, z∈ancestors (nextBoard p G) (nextBoard p G x a)) ∨
         B<(ancestors (nextBoard p G) (nextBoard p G x a)).card) → nextBoard p G x a∈H) :
    Nat.card (Residuals (reverseLang (accepts (machine start p G)))) =
      1+2^Fintype.card K-H.card := by
  classical
  have E := concrete_boundary_exact start p G P align B promise H sound base closed
  apply exact_deficit start p G access H
  intro x
  rw [E,word_reach_iff]
  simp [missing]

end Actual
#print axioms cutoff_exact
#print axioms missing_grounded
#print axioms concrete_boundary_exact
#print axioms concrete_boundary_count
end ReversalFormal.DeficitBoundarySearch
