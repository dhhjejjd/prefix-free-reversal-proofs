import RankedWitness
namespace BinaryWitness
open CanonicalReversal ExactWitness RankedWitness InputMinimal
def size (m : Nat) (f : Bool) := m+6+f.toNat
def label : Pos m f → Nat
  | .long i => i.val
  | .short i => m+1+i.val
  | .final => m+4
  | .sink => m+5
  | .aux _ => m+6
theorem label_lt (q : Pos m f) : label q < size m f := by
  cases q with
  | long i => have := i.isLt; simp [label,size]; omega
  | short i => have := i.isLt; simp [label,size]; omega
  | aux h => subst f; simp [label,size]
  | final => simp [label,size]; omega
  | sink => simp [label,size]; omega
def pos (i : Fin (size m f)) : Pos m f :=
  if a : i.val < m+1 then .long ⟨i.val,a⟩
  else if b : i.val < m+4 then .short ⟨i.val-(m+1),by omega⟩
  else if i.val=m+4 then .final else if i.val=m+5 then .sink
  else if h : f=true then .aux h else .sink
theorem pos_label (q : Pos m f) : pos ⟨label q,label_lt q⟩=q := by
  cases q with
  | long i => simp [label,pos,i.isLt]
  | short i =>
    have h := i.isLt
    simp [pos,label,show ¬m+1+i.val<m+1 by omega,show m+1+i.val<m+4 by omega]
  | final => simp [pos,label]
  | sink => simp [pos,label]
  | aux h => subst f; simp [pos,label]
theorem label_pos (i : Fin (size m f)) : label (pos i)=i.val := by
  have h := i.isLt
  unfold pos
  split <;> try rfl
  split <;> try (simp [label]; omega)
  split <;> try (simp [label]; omega)
  split <;> try (simp [label]; omega)
  split <;> cases f <;> simp_all [label,size] <;> omega
noncomputable def input_count (big : 2≤m) (cop : (m+1)%3≠0) (f : Bool) :
    Bijection (State (language m f)) (Fin (size m f)) := by
  let B := input_states big cop f
  refine ⟨fun q => ⟨label (B.toFun q),label_lt _⟩,fun i => B.fromFun (pos i),?_,?_⟩
  · intro q; rw [pos_label,B.left_inv]
  · intro i; apply Fin.ext; simp [B.right_inv,label_pos]

def claimed (n : Nat) := if n%3=2 then 2^(n-2)-15 else 2^(n-2)-7
theorem attained (n : Nat) (hn : 9≤n) :
    ∃ L : Lang Bool, PrefixFree L ∧ Nonempty (Bijection (State L) (Fin n)) ∧
      Nonempty (Bijection (State (rev L)) (Fin (claimed n))) := by
  by_cases h : n%3=2
  · let m := n-7
    have big : 2≤m := by dsimp [m]; omega
    have cop : (m+1)%3≠0 := by dsimp [m]; omega
    have es : size m true=n := by simp [size,m]; omega
    have ex : n-2=m+1+4 := by dsimp [m]; omega
    have hp := Nat.two_pow_pos (m+1)
    have ec : count m true=claimed n := by
      simp only [count,width,if_true,claimed,if_pos h,ex,Nat.pow_add 2 (m+1) 4]
      omega
    exact ⟨language m true,prefix_free _ _,⟨es ▸ input_count big cop true⟩,⟨ec ▸ reversal_count big cop true⟩⟩
  · let m := n-6
    have big : 2≤m := by dsimp [m]; omega
    have cop : (m+1)%3≠0 := by dsimp [m]; omega
    have es : size m false=n := by simp [size,m]; omega
    have ex : n-2=m+1+3 := by dsimp [m]; omega
    have hp := Nat.two_pow_pos (m+1)
    have ec : count m false=claimed n := by
      simp only [count,width,Bool.false_eq_true,if_false,claimed,if_neg h,ex,Nat.pow_add 2 (m+1) 3]
      omega
    exact ⟨language m false,prefix_free _ _,⟨es ▸ input_count big cop false⟩,⟨ec ▸ reversal_count big cop false⟩⟩
theorem simultaneous (n : Nat) (hn : 9≤n) (res : n%3=1) :
    ∃ L K : Lang Bool, PrefixFree L ∧ PrefixFree K ∧
      Nonempty (Bijection (State L) (Fin n)) ∧ Nonempty (Bijection (State K) (Fin n)) ∧
      Nonempty (Bijection (State (rev L)) (Fin (2^(n-2)-7))) ∧
      Nonempty (Bijection (State (rev K)) (Fin (2^(n-2)-15))) := by
  obtain ⟨L,free,sz,resz⟩ := attained n hn
  have ne : n%3≠2 := by omega
  simp [claimed,ne] at resz
  let m := n-7
  have big : 2≤m := by dsimp [m]; omega
  have cop : (m+1)%3≠0 := by dsimp [m]; omega
  have es : size m true=n := by simp [size,m]; omega
  have ex : n-2=m+1+4 := by dsimp [m]; omega
  have hp := Nat.two_pow_pos (m+1)
  have ec : count m true=2^(n-2)-15 := by
    simp only [count,width,if_true,ex,Nat.pow_add 2 (m+1) 4]; omega
  exact ⟨L,language m true,free,prefix_free _ _,sz,⟨es ▸ input_count big cop true⟩,
    resz,⟨ec ▸ reversal_count big cop true⟩⟩
#print axioms simultaneous
#print axioms attained
end BinaryWitness
