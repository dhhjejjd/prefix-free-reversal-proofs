import Mathlib

namespace VariableLengthCharges

def Fits (m w : ℕ) (S : Finset ℕ) : Prop :=
  ∃ j : ℕ, ∀ x ∈ S, m ≤ x+j ∧ x+j < m+w

/-- The actual union over nonnegative shifts, not just the individual
support of one unary quotient. -/
theorem fits_iff (m w : ℕ) (S : Finset ℕ) (hs : S.Nonempty) :
    Fits m w S ↔
      S.max' hs < m+w ∧ S.max' hs < S.min' hs+w := by
  constructor
  · rintro ⟨j,hj⟩
    have h1 := (hj (S.max' hs) (S.max'_mem hs)).2
    have h2 := (hj (S.min' hs) (S.min'_mem hs)).1
    omega
  · rintro ⟨h1,h2⟩
    refine ⟨m-S.min' hs, fun x hx => ?_⟩
    have hlo := S.min'_le x hx
    have hhi := S.le_max' x hx
    omega

theorem one_shift_image (m w : ℕ) (S : Finset ℕ) (hm : 0 < m) :
    (∃ j : ℕ, 0 < j ∧ ∀ x ∈ S, m ≤ x + j ∧ x + j < m + w) ↔
      Fits (m-1) w S := by
  constructor
  · rintro ⟨j,hj,H⟩
    exact ⟨j-1,fun x hx => by obtain ⟨a,b⟩ := H x hx; omega⟩
  · rintro ⟨j,H⟩
    exact ⟨j+1,by omega, fun x hx => by obtain ⟨a,b⟩ := H x hx; omega⟩

/-- Leading radix bound and remainder shrink for the variable-length
construction; logarithmic size decrease is certified without assuming a
bound on the actual greedy digit. -/
theorem digit_cost (D L k w : ℕ) (hw : 3≤w) (hL : 6≤L)
    (E : L=w+k+3) (hD : D<2^(L+1)) (hk : 2^k≤L) :
    let g := 2^w-2
    let m := D/g
    5*w+6+2*m ≤ 70*L ∧ D%g < 2^w := by
  dsimp
  have pow4 : 4≤2^w := by
    exact Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (show 2≤w by omega)
  have gpos : 0 < 2^w-2 := by omega
  have base : 2^w ≤ 2*(2^w-2) := by omega
  have S : 2^(L+1)= 16*(2^k*2^w) := by
    rw [E]
    rw [show w+k+3+1=4+(k+w) by omega,pow_add,pow_add]
    rfl
  have M : 2^(L+1) ≤ (32*L)*(2^w-2) := by
    rw [S]
    have h1 := Nat.mul_le_mul_left (16*2^k) base
    have h2 := Nat.mul_le_mul_right (2^w-2) (Nat.mul_le_mul_left 32 hk)
    calc
      16*(2^k*2^w) = (16*2^k)*2^w := by ring
      _ ≤ (16*2^k)*(2*(2^w-2)) := h1
      _ = (32*2^k)*(2^w-2) := by ring
      _ ≤ _ := h2
  have d := (Nat.div_lt_iff_lt_mul gpos).2 (hD.trans_le M)
  have r := Nat.mod_lt D gpos
  omega

end VariableLengthCharges
#print axioms VariableLengthCharges.fits_iff
#print axioms VariableLengthCharges.one_shift_image
#print axioms VariableLengthCharges.digit_cost
