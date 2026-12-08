import Mathlib.Data.List.Duplicate
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

namespace TaggedBinaryCharge

def value (xs : List ℕ) : ℕ := (xs.map (fun j => 2^j)).sum

private theorem gather_duplicate {a : ℕ} {xs : List ℕ} (h : xs.Duplicate a) :
    ∃ ys, xs.Perm (a::a::ys) := by
  induction h with
  | cons_mem h => exact ⟨_, (List.perm_cons_erase h).cons a⟩
  | @cons_duplicate b tl h ih =>
    obtain ⟨ys,p⟩ := ih
    exact ⟨b::ys, (p.cons b).trans
      ((List.Perm.swap a b (a::ys)).trans ((List.Perm.swap a b ys).cons a))⟩

theorem normalize_positive_bits (xs : List ℕ) (pos : ∀ i ∈ xs, 0 < i) :
    ∃ ys, ys.Nodup ∧ value ys = value xs ∧ ys.sum ≤ xs.sum ∧
      ∀ i ∈ ys, 0 < i := by
  generalize L : xs.length = k
  induction k using Nat.strong_induction_on generalizing xs with
  | h k ih =>
    by_cases hnd : xs.Nodup
    · exact ⟨xs,hnd,rfl,le_rfl,pos⟩
    · obtain ⟨i,dup⟩ := List.exists_duplicate_iff_not_nodup.mpr hnd
      obtain ⟨tail,p⟩ := gather_duplicate dup
      have hp := pos i dup.mem
      have pt : ∀ x ∈ tail, 0 < x := by
        intro x hx
        exact pos x (p.mem_iff.mpr (by simp [hx]))
      have ht : ((i+1)::tail).length < k := by
        have hlen := p.length_eq
        simp only [List.length_cons]
        simp only [List.length_cons] at hlen
        omega
      obtain ⟨ys,hn,hval,hcost,hpositive⟩ :=
        ih _ ht ((i+1)::tail) (fun x hx => by rcases List.mem_cons.mp hx with rfl|hx; exact Nat.zero_lt_succ _; exact pt x hx) rfl
      have h0 : value ((i+1)::tail) = value xs := by
        have vs := (p.map (fun j => (2:ℕ)^j)).sum_eq
        unfold value
        simp only [List.map_cons, List.sum_cons, pow_succ] at vs ⊢
        omega
      have h1 : ((i+1)::tail).sum ≤ xs.sum := by
        have ch := p.sum_eq
        simp only [List.sum_cons] at ch ⊢
        omega
      exact ⟨ys,hn,hval.trans h0,hcost.trans h1,hpositive⟩

end TaggedBinaryCharge
#print axioms TaggedBinaryCharge.normalize_positive_bits
