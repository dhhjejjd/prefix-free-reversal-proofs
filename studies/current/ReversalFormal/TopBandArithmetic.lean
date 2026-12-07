import ReversalFormal.UniversalNormalForm

namespace ReversalFormal.TopBand

private theorem pow_ge_linear (r : Nat) (hr : 5 ≤ r) : 4*r+4 ≤ 2^r := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases h : 5 ≤ r
    · have p := ih h
      rw [pow_succ]
      omega
    · have e : r=4 := by omega
      subst r
      decide

theorem witness_budget (k r : Nat) (hk : 17 ≤ k) (hb : 2^r ≤ k+4) :
    4*r ≤ k := by
  by_cases h : 5 ≤ r
  · have p := pow_ge_linear r h
    omega
  · omega

theorem exit_at_least_thirteen (k r : Nat) (hk : 17 ≤ k) (hb : 2^r ≤ k+4) :
    13 ≤ k-r := by
  have p := witness_budget k r hk hb
  by_cases h : 5 ≤ r <;> omega

theorem extra_orbit_exceeds_budget (k r : Nat) (hk : 17 ≤ k) (hr : 3 ≤ r)
    (hb : 2^r ≤ k+4) : k+4 < 2^r + (k-r) := by
  have hpow : r+5 ≤ 2^r := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases h : 3 ≤ r
      · have e := ih h
        rw [pow_succ]
        omega
      · have e : r=2 := by omega
        subst r
        decide
  have p := witness_budget k r hk hb
  omega

/-- For the steps 1 and -a, every positive return has length at least a+1.
Only nonnegative return multiplicities are needed in the following argument. -/
def MinimalNegative (m a : Nat) : Prop :=
  ∀ u v j : Nat, 0 < u+v → a*v = m*j+u → a+1 ≤ u+v

theorem twice_negative_lt (m a : Nat) (ha : a+2 ≤ m)
    (hs : MinimalNegative m a) : 2*a < m := by
  by_contra! h
  have hh := hs (2*a-m) 2 1 (by omega) (by simp; omega)
  omega

theorem short_remainder (m a b c : Nat) (hc : 1 ≤ c ∧ c ≤ a)
    (he : m=b*a+c) (hs : MinimalNegative m a) : c ≤ b := by
  have h := hs (a-c) (b+1) 1 (by omega) (by
    rw [Nat.mul_add,Nat.mul_comm a b]
    simp
    omega)
  omega

theorem mixed_normal_form (m a : Nat) (hm : 17 ≤ m) (ha : a+2 ≤ m)
    (small : m < 4*a+2) (hs : MinimalNegative m a) :
    ∃ b c : Nat, m=b*a+c ∧
      ((b=2 ∧ (c=1 ∨ c=2)) ∨ (b=3 ∧ (c=1 ∨ c=2 ∨ c=3)) ∨ (b=4 ∧ c=1)) := by
  have ap : 0<a := by omega
  let b := (m-1)/a
  let c := (m-1)%a+1
  have eq : m=b*a+c := by
    have h := Nat.mod_add_div (m-1) a
    rw [Nat.mul_comm a ((m-1)/a)] at h
    dsimp [b,c]
    omega
  have hcc : 1 ≤ c ∧ c ≤ a := by
    have h := Nat.mod_lt (m-1) ap
    dsimp [c]
    omega
  have h2 : 2 ≤ b := (Nat.le_div_iff_mul_le ap).2 (by
    have h := twice_negative_lt m a ha hs
    omega)
  have h4 : b < 5 := (Nat.div_lt_iff_lt_mul ap).2 (by omega)
  have hcb := short_remainder m a b c hcc eq hs
  have h41 : b=4 → c=1 := by
    intro h
    rw [h] at eq
    omega
  refine ⟨b,c,eq,?_⟩
  omega


def NegativeValid (m a : Nat) (S : Nat → Prop) : Prop :=
  ∀ x < m, S x →
    ((S ((x+1)%m) ∧ ¬S ((x+m-a)%m)) ∨
     (¬S ((x+1)%m) ∧ S ((x+m-a)%m)))

/-- Two constructive induced cycles, separated in each direction by at
least a omitted sites. This supplies the large-m branch of the orbit count. -/
theorem two_interval_valid (m a : Nat) (ha : 0 < a) (hm : 4*a+2 ≤ m) :
    NegativeValid m a (fun x => x ≤ a ∨ (2*a+1 ≤ x ∧ x ≤ 3*a+1)) := by
  intro x hx H
  have pos : (x+1)%m=x+1 := Nat.mod_eq_of_lt (by omega)
  rcases H with hf|⟨hg,hg'⟩
  · by_cases e : x=a
    · have neg : (x+m-a)%m=0 := by
        rw [show x+m-a=m by omega,Nat.mod_self]
      rw [pos,neg]
      exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    · have neg : (x+m-a)%m=x+m-a := Nat.mod_eq_of_lt (by omega)
      rw [pos,neg]
      exact Or.inl ⟨Or.inl (by omega),by omega⟩
  · have neg : (x+m-a)%m=x-a := by
      rw [show x+m-a=x-a+m by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [pos,neg]
    by_cases e : x=3*a+1
    · exact Or.inr ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩
    · exact Or.inl ⟨Or.inr ⟨by omega,by omega⟩,by omega⟩

theorem one_interval_valid (m a : Nat) (ha : 0 < a) (hm : 2*a+1 ≤ m) :
    NegativeValid m a (fun x => x ≤ a) := by
  intro x hx H
  have pos : (x+1)%m = x+1 := Nat.mod_eq_of_lt (by omega)
  by_cases e : x=a
  · have neg : (x+m-a)%m=0 := by rw [show x+m-a=m by omega,Nat.mod_self]
    rw [pos,neg]
    exact Or.inr ⟨by omega,by omega⟩
  · have neg : (x+m-a)%m=x+m-a := Nat.mod_eq_of_lt (by omega)
    rw [pos,neg]
    exact Or.inl ⟨by omega,by omega⟩


theorem mixed_equal_remainder (m a b : Nat) (hm : 17 ≤ m)
    (hb : b = 2 ∨ b = 3) (h : m = b*a+b) :
    ∃ u v : Nat, 2 ≤ u ∧ 2 ≤ v ∧ u+v = a+1 ∧ a*v = m+u := by
  have ha : b+2 ≤ a := by
    rcases hb with e|e <;> subst b <;> omega
  refine ⟨a-b,b+1,by omega,by omega,by omega,?_⟩
  rw [Nat.mul_add,Nat.mul_comm a b]
  simp
  omega

theorem two_off_cycle_exceeds_budget (k : Nat) (hk : 17 ≤ k) :
    k+4 < 2*(k-2)+4 := by omega

end ReversalFormal.TopBand
