import ReversalFormal.SaturatedAlphabetTradeoff
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max

namespace ReversalFormal.AlphabetReversal

abbrev CompressionCore (k : Nat) := Fin (k+2)
abbrev CompressionAlphabet (k : Nat) := {S : Finset (CompressionCore k) // S.Nonempty}

def readDestination (S : Finset (CompressionCore k)) : CompressionCore k :=
  if h : (S.erase 0).Nonempty then
    if 0∈S ∧ S.card=2 then (S.erase 0).min' h else 0
  else 0

theorem readDestination_singleton_zero (k : Nat) :
    readDestination ({0} : Finset (CompressionCore k))=0 := by
  simp [readDestination]

theorem readDestination_pair (j : CompressionCore k) (N : j≠0) :
    readDestination ({0,j} : Finset (CompressionCore k))=j := by
  have O : (0:CompressionCore k)≠j := Ne.symm N
  have E : ({0,j} : Finset (CompressionCore k)).erase 0={j} := by
    ext i
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have R : ({0,j} : Finset (CompressionCore k)).card=2 := by simp [O]
  simp [readDestination,E,R]

def compressionBase (k : Nat) : Machine (Option (CompressionCore k)) (CompressionAlphabet k) where
  start := none
  final q := q.isNone
  step q a := match q with
    | none => some (readDestination a.val)
    | some j => if j∈a.val then none else some (readDestination a.val)

def selectMask (S : Finset (CompressionCore k)) : Mask (Option (CompressionCore k))
  | none => false
  | some j => decide (j∈S)

theorem compression_nonempty_hit (k : Nat) (S : CompressionAlphabet k) :
    Hit (compressionBase k) (selectMask S.val) := by
  refine ⟨[S],funext (fun q => ?_)⟩
  cases q with
  | none => rfl
  | some j =>
    by_cases J : j∈S.val <;> simp [applyWord,run,compressionBase,selectMask,J]

theorem compression_complement_hit (k : Nat) (S : CompressionAlphabet k) :
    Hit (compressionBase k) (complementBits (selectMask S.val)) := by
  have Z := compression_nonempty_hit k ⟨{readDestination S.val},by simp⟩
  have E : pre (compressionBase k) S (selectMask {readDestination S.val}) =
      complementBits (selectMask S.val) := by
    funext q
    cases q with
    | none => simp [pre,applyWord,run,compressionBase,selectMask,complementBits]
    | some j =>
      by_cases J : j∈S.val <;> simp [pre,applyWord,run,compressionBase,selectMask,complementBits,J]
  exact E ▸ Z.word [S]

theorem compression_uniform_hit (k : Nat) (b : Bool) :
    Hit (compressionBase k) (fun _ => b) := by
  let S : CompressionAlphabet k := ⟨{0},by simp⟩
  let T : CompressionAlphabet k := ⟨{1},by simp⟩
  let F := if b then complementBits (selectMask T.val) else selectMask T.val
  have R : Hit (compressionBase k) F := by
    cases b
    · exact compression_nonempty_hit k T
    · exact compression_complement_hit k T
  have RD : readDestination S.val=0 := readDestination_singleton_zero k
  have N : (0:CompressionCore k)≠1 := by
    intro h
    have K := congrArg Fin.val h
    simp [Fin.val_one,Nat.mod_eq_of_lt (show 1<k+2 by omega)] at K
  have E : pre (compressionBase k) S F=fun _ => b := by
    funext q
    cases q with
    | none => cases b <;> simp [pre,applyWord,run,compressionBase,S,F,T,RD,selectMask,complementBits,N]
    | some i =>
      by_cases I : i=0 <;> cases b <;>
        simp [pre,applyWord,run,compressionBase,S,F,T,RD,selectMask,complementBits,N,I]
  exact E ▸ R.word [S]

theorem compression_base_reaches_all (k : Nat) (X : Mask (Option (CompressionCore k))) :
    Hit (compressionBase k) X := by
  classical
  let b := X none
  let S := Finset.univ.filter (fun j : CompressionCore k => X (some j)≠b)
  have V (j : CompressionCore k) : j∈S ↔ X (some j)≠b := by simp [S]
  by_cases H : S.Nonempty
  · cases E : b
    · have R : X=selectMask S := by
        funext q
        cases q with
        | none => exact E
        | some i => cases U : X (some i) <;> simp [selectMask,V,E,U]
      rw [R]
      exact compression_nonempty_hit k ⟨S,H⟩
    · have R : X=complementBits (selectMask S) := by
        funext q
        cases q with
        | none => exact E
        | some i => cases U : X (some i) <;> simp [selectMask,complementBits,V,E,U]
      rw [R]
      exact compression_complement_hit k ⟨S,H⟩
  · have R : X=(fun _ => b) := by
      funext q
      cases q with
      | none => rfl
      | some i =>
        by_contra N
        exact H ⟨i,(V i).mpr N⟩
    rw [R]
    exact compression_uniform_hit k b

theorem compression_base_accessible (k : Nat) : Accessible (compressionBase k) := by
  intro q
  cases q with
  | none => exact ⟨[],rfl⟩
  | some j =>
    by_cases J : j=0
    · subst j
      refine ⟨[⟨{0},by simp⟩],?_⟩
      change some (readDestination ({0} : Finset (CompressionCore k)))=some 0
      rw [readDestination_singleton_zero]
    · refine ⟨[⟨{0,j},by simp⟩],?_⟩
      change some (readDestination ({0,j} : Finset (CompressionCore k)))=some j
      rw [readDestination_pair j J]

theorem compression_base_separates (k : Nat) : Separates (compressionBase k) := by
  classical
  apply separated_by_hit
  intro q r F
  have K := F (singletonBits q) (compression_base_reaches_all k _)
  simpa [singletonBits,eq_comm] using K

theorem compression_base_rank (k : Nat) : AtMostTwoImages (compressionBase k) := by
  intro a
  refine ⟨none,some (readDestination a.val),fun x => ?_⟩
  cases x with
  | none => exact Or.inr rfl
  | some j =>
    change (if j∈a.val then none else some (readDestination a.val))=none ∨
      (if j∈a.val then none else some (readDestination a.val))=some (readDestination a.val)
    split <;> simp

theorem compression_alphabet_card (k : Nat) :
    Fintype.card (CompressionAlphabet k)=2^(k+2)-1 := by
  classical
  have e : CompressionAlphabet k ≃ {s : Finset (CompressionCore k) // ¬s=∅} :=
    Equiv.subtypeEquivRight (fun _ => Finset.nonempty_iff_ne_empty)
  have C := Fintype.card_subtype_compl (p:=fun s : Finset (CompressionCore k) => s=∅)
  have L : Fintype.card {s : Finset (CompressionCore k) // s=∅}=1 := by
    rw [←Nat.card_eq_fintype_card]; exact Nat.card_unique
  rw [Fintype.card_congr e,C,L,Fintype.card_finset,Fintype.card_fin]

/-- This direction is upper-saturated with every letter of rank two
and exactly one letter per complementary pair of nonuniform masks. -/
theorem compression_base_count (k : Nat) :
    Nat.card (Residual (compressionBase k))=2^(k+3) := by
  rw [←Nat.card_congr (residualEquiv _ (compression_base_accessible k)),
    Nat.card_congr (Equiv.subtypeUnivEquiv (compression_base_reaches_all k)),Nat.card_fun,
    show Nat.card Bool=2 by simp]
  rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]

theorem compression_alphabet_attains (k : Nat) :
    ∃ (Q A : Type) (_ : Fintype Q) (fA : Fintype A) (D : Machine Q A),
      Accessible D ∧ Separates D ∧ Nat.card Q=2^(k+3) ∧
        Nat.card (Residual D)=k+3 ∧ ImageRankBound D 4 ∧ @Fintype.card A fA=2^(k+2)-1 := by
  classical
  let D := compressionBase k
  letI : Fintype {X // Hit D X} := inferInstanceAs (Fintype {X : Mask (Option (CompressionCore k)) // Hit D X})
  refine ⟨_,CompressionAlphabet k,inferInstance,inferInstance,reversedMachine D,
    reversedMachine_accessible D,reversedMachine_separates D (compression_base_accessible k),
    (Nat.card_congr (residualEquiv D (compression_base_accessible k))).trans (compression_base_count k),
    ?_,reversed_rank_four D (compression_base_rank k),compression_alphabet_card k⟩
  rw [Nat.card_congr (doubleReverseResidual D),
    ←Nat.card_congr (sourceResidualEquiv D (compression_base_accessible k) (compression_base_separates k)),
    Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin]

def HasRankAlphabetBudget (n r rank letters : Nat) : Prop :=
  ∃ (Q A : Type) (_ : Fintype Q) (fA : Fintype A) (D : Machine Q A),
    Accessible D ∧ Separates D ∧ Nat.card Q=n ∧ Nat.card (Residual D)=r ∧
      ImageRankBound D rank ∧ @Fintype.card A fA≤letters

theorem optimal_rank_two_expansion_budget (n letters : Nat) (N : 3≤n) :
    HasRankAlphabetBudget n (2^n) 2 letters ↔ 2^(n-1)-1≤letters := by
  constructor
  · rintro ⟨Q,A,F,G,D,H,_,Qn,R,B,S⟩
    letI : Fintype Q := F
    letI : Fintype A := G
    have E : Nat.card (Residual D)=2^Nat.card Q := by rwa [Qn]
    have K := saturated_uniform_capacity D H E 2 B
    rw [Qn] at K
    change 2^n≤2+Fintype.card A*2 at K
    have W : 2^n=2^(n-1)*2 := by
      have H : n=(n-1)+1 := by omega
      conv_lhs => rw [H,pow_succ]
    rw [W] at K
    omega
  · intro H
    let k := n-3
    have N₁ : k+3=n := by unfold k; omega
    have N₂ : k+2=n-1 := by omega
    let D := compressionBase k
    have C : Nat.card (Option (CompressionCore k))=n := by
      rw [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_fin,N₁]
    have R := compression_base_count k
    rw [N₁] at R
    refine ⟨_,CompressionAlphabet k,inferInstance,inferInstance,D,compression_base_accessible k,
      compression_base_separates k,C,R,ImageRankBound.of_two D (compression_base_rank k),?_⟩
    rw [compression_alphabet_card k,N₂]
    exact H

theorem optimal_compression_budget (r letters : Nat) (R : 3≤r) :
    HasRankAlphabetBudget (2^r) r 4 letters ↔ 2^(r-1)-1≤letters := by
  constructor
  · rintro ⟨Q,A,F,G,D,H,J,N,M,B,S⟩
    letI : Fintype Q := F
    letI : Fintype A := G
    have E : Nat.card Q=2^Nat.card (Residual D) := by rwa [M]
    have L := saturated_compression_lower D H J E B
    rw [M] at L
    exact L.trans S
  · intro H
    let k := r-3
    have E : k+3=r := by unfold k; omega
    obtain ⟨Q,A,F,G,D,J,K,N,V,B,C⟩ := compression_alphabet_attains k
    rw [E] at N V
    have T : k+2=r-1 := by omega
    rw [T] at C
    exact ⟨Q,A,F,G,D,J,K,N,V,B,by rwa [C]⟩

theorem rank_four_budget_tradeoff (n r s : Nat) (H : HasRankAlphabetBudget n r 4 s) :
    n≤1+4*s ∧ r≤3+14*s := by
  obtain ⟨Q,A,F,G,D,H,_,N,R,B,S⟩ := H
  letI : Fintype Q := F
  letI : Fintype A := G
  have K := uniform_rank_capacity D H 4 B
  rw [N,R] at K
  constructor
  · have L := Nat.mul_le_mul_right 4 S
    omega
  · have L := Nat.mul_le_mul_right 14 S
    have V := K.2
    change r≤3+Fintype.card A*14 at V
    omega

end ReversalFormal.AlphabetReversal
