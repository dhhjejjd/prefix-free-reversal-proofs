import Std
namespace SpectrumSpacing
def OddPower (d : Nat) := ∃ p v : Nat, 3≤p ∧ p%2=1 ∧
  (∀ a : Nat, a ∣ p → a=1 ∨ a=p) ∧ 0<v ∧ d=p^v
noncomputable def modulus (n : Nat) : Nat := by
  classical
  exact match n with
  | 0 => 1
  | t+1 => if OddPower (t+1) then Nat.lcm (modulus t) (t+1) else modulus t

theorem positive (n) : 0<modulus n := by
  induction n with
  | zero => decide
  | succ n ih => rw [modulus]; split <;> simp_all
theorem successive (n) : modulus n ∣ modulus (n+1) := by
  simp only [modulus]; split
  · exact Nat.dvd_lcm_left _ _
  · exact Nat.dvd_refl _
theorem nested (h : r≤s) : modulus r ∣ modulus s := by
  induction h with
  | refl => exact Nat.dvd_refl _
  | step _ ih => exact Nat.dvd_trans ih (successive _)
theorem divisors (n x) : modulus n ∣ x ↔ ∀ d, 0<d → d≤n → OddPower d → d ∣ x := by
  induction n with
  | zero => simp [modulus]; omega
  | succ n ih =>
    simp only [modulus]
    split <;> rename_i test
    · rw [Nat.lcm_dvd_iff,ih]
      constructor
      · rintro ⟨old,last⟩ d hd hn _
        by_cases e : d=n+1
        · simpa [e] using last
        · exact old d hd (by omega) ‹OddPower d›
      · intro all
        exact ⟨fun d hd hn => all d hd (by omega),all _ (by omega) (by omega) test⟩
    · rw [ih]; constructor
      · intro old d hd hn op
        have : d≠n+1 := fun e => test (e ▸ op)
        exact old d hd (by omega) op
      · intro all d hd hn; exact all d hd (by omega)

def Blocked (k r : Nat) := modulus r ∣ k-r
theorem spacing (lt : r<s) (le : s≤k) (a : Blocked k r) (b : Blocked k s) :
    r+modulus r≤s := by
  have h := Nat.dvd_sub a (Nat.dvd_trans (nested (Nat.le_of_lt lt)) b)
  rw [show k-r-(k-s)=s-r by omega] at h
  have := Nat.le_of_dvd (by omega : 0<s-r) h
  omega

noncomputable def greedy : Nat → Nat
  | 0 => 3
  | i+1 => greedy i+modulus (greedy i)
theorem lower (a : Nat → Nat) (first : 3≤a 0) (j k : Nat)
    (inc : ∀ i,i<j → a i<a (i+1))
    (ok : ∀ i,i≤j → a i≤k ∧ Blocked k (a i)) : greedy j≤a j := by
  induction j with
  | zero => exact first
  | succ j ih =>
    have bound := ih (fun i h => inc i (by omega)) (fun i h => ok i (by omega))
    have adj := spacing (inc j (by omega)) (ok _ (Nat.le_refl _)).1
      (ok j (by omega)).2 (ok _ (Nat.le_refl _)).2
    have mon := Nat.le_of_dvd (positive _) (nested bound)
    change greedy j+modulus (greedy j)≤_
    omega

theorem greedy_mon (h : i≤j) : greedy i≤greedy j := by
  induction h with
  | refl => omega
  | step _ ih => simp only [greedy]; omega
theorem coherent (h : i≤j) : modulus (greedy i) ∣ greedy j-greedy i := by
  induction h with
  | refl => simp
  | @step j h ih =>
    have le := greedy_mon h
    have dv := Nat.dvd_add ih (nested le)
    simp only [greedy]
    rwa [show greedy j+modulus (greedy j)-greedy i=
      (greedy j-greedy i)+modulus (greedy j) by omega]
theorem sharp (j threshold : Nat) : ∃ k, threshold≤k ∧
    ∀ i,i≤j → greedy i≤k ∧ Blocked k (greedy i) := by
  let d := modulus (greedy j)
  let t := threshold*d
  have pos : 0<d := positive _
  have ht : threshold≤t := Nat.le_mul_of_pos_right threshold pos
  refine ⟨greedy j+t,by omega,?_⟩
  intro i h
  have le := greedy_mon h
  refine ⟨by omega,?_⟩
  unfold Blocked
  rw [show greedy j+t-greedy i=(greedy j-greedy i)+t by omega]
  exact Nat.dvd_add (coherent h) (Nat.dvd_trans (nested le) (Nat.dvd_mul_left d threshold))

#print axioms divisors
#print axioms lower
#print axioms sharp
end SpectrumSpacing
