import Mathlib.Tactic

namespace BifixGapArithmetic

def gain (t : ℕ) : ℕ := 2^t - t - 1

theorem upper_pow (t : ℕ) : t+1 ≤ 2^t := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ]
    omega

theorem gain_succ (t : ℕ) : gain (t+1) = 2*gain t + t := by
  have h := upper_pow t
  unfold gain
  rw [pow_succ]
  omega

theorem gain_gt (t : ℕ) (ht : 3≤t) : t < gain t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases h : 3 ≤ t
    · have H := ih h
      rw [gain_succ]
      omega
    · have H : t = 2 := by omega
      subst t
      decide

theorem gain_pos (t : ℕ) (ht : 2≤t) : 0 < gain t := by
  by_cases h : 3≤t
  · have H := gain_gt t h
    omega
  · have H : t=2 := by omega
    subst t
    decide

theorem gain_ge_half (t : ℕ) (ht : 3≤t) : 2^(t-1) ≤ gain t := by
  have hp (n : ℕ) (hn : 2≤n) : n+2 ≤ 2^n := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : 2≤n
      · have H := ih h
        rw [pow_succ]
        omega
      · have H : n=1 := by omega
        subst n
        decide
  cases t with
  | zero => omega
  | succ t =>
    have H := hp t (by omega)
    simp only [Nat.add_sub_cancel, gain, pow_succ]
    omega

/-- The plan records the actual digits and charges the forward width t+1.
The leading digit will be charged separately at its exact width t. -/
inductive Plan : ℕ → ℕ → ℕ → Type
  | two (k : ℕ) : Plan 2 k (3*k)
  | step {t v c : ℕ} (p : Plan t v c) (k : ℕ) :
      Plan (t+1) (v+k*gain (t+1)) (c+k*(t+2))

/-- Any remainder smaller than the next denomination can be written
using low digits. The forward cost has a uniform quadratic bound. -/
theorem bounded_remainder (t : ℕ) (ht : 2≤t)
    (r : ℕ) (hr : r < gain (t+1)) :
    ∃ c, Nonempty (Plan t r c) ∧ c+3 ≤ (t+1)*(t+2) := by
  induction t generalizing r with
  | zero => omega
  | succ t ih =>
    by_cases h : 2 ≤ t
    · let k := r / gain (t+1)
      let m := r % gain (t+1)
      have gpos := gain_pos (t+1) (by omega)
      have hm : m < gain (t+1) := Nat.mod_lt _ gpos
      obtain ⟨c, ⟨p⟩, hc⟩ := ih h m hm
      have hgt := gain_gt (t+1) (by omega)
      have hratio : gain (t+1+1) < 3*gain (t+1) := by
        rw [gain_succ]
        omega
      have hk : k < 3 :=
        (Nat.div_lt_iff_lt_mul gpos).mpr (hr.trans hratio)
      have hs : m+k*gain (t+1)=r := by
        simpa only [m,k,Nat.mul_comm] using Nat.mod_add_div r (gain (t+1))
      refine ⟨c+k*(t+2),⟨hs ▸ Plan.step p k⟩,?_⟩
      have hc' := Nat.mul_le_mul_right (t+2) (show k≤2 by omega)
      nlinarith
    · have hts : t=1 := by omega
      subst t
      change r < 4 at hr
      exact ⟨3*r, ⟨Plan.two r⟩, by omega⟩

/-- The leading greedy digit is bounded when the target is below 8·2^w. -/
theorem /- bounded leading digit -/ leading_digit (w r : ℕ)
    (hw : 3≤w) (hr : r < 8*2^w) :
    r / gain w ≤ 15 := by
  have hg := gain_ge_half w hw
  have hp := gain_pos w (by omega)
  have Q : 2^w = 2^(w-1)*2 := by
    conv_lhs => rw [show w=(w-1)+1 by omega, pow_succ]
  have hcap : 8*2^w ≤ 16*gain w := by
    rw [Q]
    omega
  have hh := (Nat.div_lt_iff_lt_mul hp).mpr (hr.trans_le hcap)
  omega

end BifixGapArithmetic
#print axioms BifixGapArithmetic.bounded_remainder
#print axioms BifixGapArithmetic.leading_digit
