import ReversalFormal.SelectorCollisionCounting
import ReversalFormal.DenseSelectorNumbers
import Mathlib.Data.Nat.Choose.Sum

namespace SelectorBinomialBudget
open SelectorCollisionCounting
open scoped BigOperators

theorem exact_short_count {L : ℕ} (T : Finset (Position L)) (K : ℕ) :
    (short T K).ncard = ∑ i ∈ Finset.range (K+1), T.card.choose i := by
  let S := T.powerset.filter (fun U => U.card≤K)
  have e : short T K=(↑S : Set (Finset (Position L))) := by
    ext U
    simp [short,S]
  rw [e,Set.ncard_coe_finset]
  have hp : (S : Set (Finset (Position L))).MapsTo Finset.card (Finset.range (K+1)) := by
    intro U h
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2)
  rw [Finset.card_eq_sum_card_fiberwise hp]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.card_powersetCard i T]
  congr 1
  ext U
  simp only [S,Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
  have hik : i≤K := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  constructor
  · intro h
    exact ⟨h.1.1,h.2⟩
  · rintro ⟨h,rfl⟩
    exact ⟨⟨h,hik⟩,rfl⟩

theorem weighted_binomial (w K : ℕ) (h : K≤w) :
    (∑ i ∈ Finset.range (K+1), w.choose i)*6^(w-K) ≤ 7^w := by
  rw [Finset.sum_mul]
  have mono : ∑ i ∈ Finset.range (K+1), w.choose i*6^(w-K) ≤
      ∑ i ∈ Finset.range (K+1), w.choose i*6^(w-i) := by
    apply Finset.sum_le_sum
    intro i hi
    have le : i≤K := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
  have sub : Finset.range (K+1) ⊆ Finset.range (w+1) := Finset.range_mono (by omega)
  have A := Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => Nat.zero_le (w.choose i*6^(w-i)))
  have B : ∑ i ∈ Finset.range (w+1), w.choose i*6^(w-i)=7^w := by
    simpa only [one_pow,one_mul,Nat.cast_id,show 1+6=7 by decide,Nat.mul_comm]
      using (add_pow (1:ℕ) 6 w).symm
  exact mono.trans (A.trans_eq B)

theorem integer_entropy (w K c : ℕ) (fraction : 1000*K≤143*w)
    (weighted : c*6^(w-K)≤7^w) :
    c^1000 ≤ 2^(594*w) := by
  have hk : K≤w := by omega
  have Z := Nat.pow_le_pow_left weighted 1000
  rw [mul_pow,←pow_mul,←pow_mul] at Z
  have E := Nat.pow_le_pow_left (Nat.le_of_lt DenseSelectorNumbers.exact_entropy_comparison) w
  rw [←pow_mul,mul_pow,←pow_mul,←pow_mul] at E
  have Z' : c^1000*6^((w-K)*1000) ≤ 2^(594*w)*6^(857*w) := by
    have h : w*1000=1000*w := Nat.mul_comm _ _
    exact Z.trans (h ▸ E)
  have le : 857*w≤(w-K)*1000 := by omega
  have P := Nat.pow_le_pow_right (by decide : 0<6) le
  apply Nat.le_of_mul_le_mul_right (c:=6^(857*w))
  · exact (Nat.mul_le_mul_left _ P).trans Z'
  · positivity

theorem short_entropy {L : ℕ} (T : Finset (Position L)) (K : ℕ)
    (fraction : 1000*K≤143*T.card) :
    ((short T K).ncard)^1000 ≤ 2^(594*T.card) := by
  apply integer_entropy T.card K _ fraction
  rw [exact_short_count]
  exact weighted_binomial _ _ (by omega)

end SelectorBinomialBudget
#print axioms SelectorBinomialBudget.short_entropy
