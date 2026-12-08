import ReversalFormal.SharedReverseCardinality

namespace SelectorIdealArithmetic
open scoped BigOperators

def digits {W : ℕ} (b : Fin W → Bool) : ℕ :=
  ∑ i, (if b i then 1 else 0)*2^i.val

theorem digits_cons {W : ℕ} (a : Bool) (b : Fin W → Bool) :
    digits (Fin.cons a b) = (if a then 1 else 0)+2*digits b := by
  unfold digits
  rw [Fin.sum_univ_succ,Finset.mul_sum]
  simp only [Fin.cons_zero,Fin.val_zero,pow_zero,mul_one,Fin.cons_succ,Fin.val_succ,pow_succ]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

theorem binary_digits (W v : ℕ) (h : v<2^W) : ∃ b : Fin W→Bool, digits b=v := by
  induction W generalizing v with
  | zero =>
    have e : v=0 := by simpa using h
    subst v
    exact ⟨Fin.elim0,by simp [digits]⟩
  | succ W ih =>
    have p : v/2<2^W := by rw [pow_succ] at h; omega
    obtain ⟨b,hb⟩ := ih (v/2) p
    refine ⟨Fin.cons (decide (v%2=1)) b,?_⟩
    rw [digits_cons,hb]
    by_cases e : v%2=1 <;> simp [e] <;> omega

theorem sum_pow (W : ℕ) : (∑ i : Fin W, 2^i.val)+1=2^W := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,pow_succ]
    omega

def weight {W : ℕ} (p : Fin (W+1) → ℕ) :=
  ∑ i, (p i+1)*2^i.val

def cost {W : ℕ} (p : Fin (W+1) → ℕ) : ℕ :=
  2*p 0+5*(W+1)+8

def ideal {W : ℕ} (p : Fin (W+1) → ℕ) : ℤ :=
  (9*2^W : ℕ)+(2*weight p : ℕ)+2-(cost p : ℤ)

def perturbed {W : ℕ} (x : Fin (W+1) → ℕ) (m : ℕ) (b : Fin W→Bool)
    (i : Fin (W+1)) :=
  3*x i + m + Fin.cases 0 (fun j => if b j then 1 else 0) i

def triple {W : ℕ} (x : Fin (W+1) → ℕ) (i : Fin (W+1)) := 3*x i

theorem cost_perturbed {W : ℕ} (x : Fin (W+1) → ℕ) (m : ℕ) (b : Fin W → Bool) :
    cost (perturbed x m b)=cost (triple x)+2*m := by
  simp [cost,perturbed,triple]
  omega

theorem weight_perturbed {W : ℕ} (x : Fin (W+1) → ℕ) (m : ℕ) (b : Fin W → Bool) :
    weight (perturbed x m b)=weight (triple x)+m*(2^(W+1)-1)+2*digits b := by
  have A (i : Fin (W+1)) : (perturbed x m b i+1)*2^i.val =
      (triple x i+1)*2^i.val+m*2^i.val+
        Fin.cases 0 (fun j => if b j then 1 else 0) i *2^i.val := by
    simp [perturbed,triple,add_mul]
    omega
  have C : (∑ i : Fin (W+1), Fin.cases 0 (fun j => if b j then 1 else 0) i *2^i.val)
      =2*digits b := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cases_zero,zero_mul,zero_add,Fin.cases_succ,Fin.val_succ,pow_succ,digits,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  unfold weight
  rw [Finset.sum_congr rfl (fun i _ => A i),Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,C]
  rw [show (∑ i : Fin (W+1), 2^i.val)=2^(W+1)-1 by have H := sum_pow (W+1); omega]

theorem ideal_perturbed {W : ℕ} (x : Fin (W+1) → ℕ) (m : ℕ) (b : Fin W → Bool) :
    ideal (perturbed x m b)=ideal (triple x)+4*((m : ℤ)*(2^W-1)+digits b) := by
  unfold ideal
  rw [weight_perturbed,cost_perturbed,pow_succ]
  have h : 1 ≤ (2:ℕ)^W*2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  push_cast [Nat.cast_sub h]
  ring

theorem bits_bound {W : ℕ} (b : Fin W→Bool) (i : Fin (W+1)) :
    Fin.cases 0 (fun j => if b j then 1 else 0) i ≤ (1:ℕ) := by
  refine Fin.cases (by simp) (fun j => ?_) i
  change (if b j then 1 else 0) ≤ (1:ℕ)
  cases b j <;> decide

theorem ordered_perturbation {W : ℕ} (x : Fin (W+1) → ℕ) (m : ℕ) (b : Fin W→Bool)
    (h : StrictAnti x) : StrictAnti (perturbed x m b) := by
  intro i j hij
  have H := h hij
  have bi := bits_bound b i
  have bj := bits_bound b j
  unfold perturbed
  omega

theorem baseline_nonneg {W : ℕ} (x : Fin (W+1)→ℕ) : 0 ≤ ideal (triple x) := by
  have mass : triple x 0+1≤weight (triple x) := by
    unfold weight
    rw [Fin.sum_univ_succ]
    simp
  have z (k : ℕ) : 5*(k+1)+4 ≤ (9:ℕ)*2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      have pp : 0<(2:ℕ)^k := by positivity
      rw [pow_succ]
      omega
  have Z : (5:ℤ)*((W:ℤ)+1)+4 ≤ 9*2^W := by exact_mod_cast z W
  have M : (triple x 0 : ℤ)+1≤(weight (triple x):ℤ) := by exact_mod_cast mass
  unfold ideal cost
  push_cast
  omega

/-- Euclidean selection of the common shift and the independent digits.
The ideal gap misses its target by a remainder in {0,1,2,3}. -/
theorem align_target {W : ℕ} (hw : 1≤W) (x : Fin (W+1)→ℕ)
    (D : ℕ) (lo : ideal (triple x) ≤ D) (hi : D<512*2^(W+2)) :
    ∃ m≤1024, ∃ b : Fin W→Bool, ∃ u : ℕ, u<4 ∧
      ideal (perturbed x m b)+(u:ℤ)=D := by
  let B := (ideal (triple x)).toNat
  have eB : (B:ℤ)=ideal (triple x) := Int.toNat_of_nonneg (baseline_nonneg x)
  have hB : B≤D := by exact_mod_cast (eB ▸ lo)
  let d := D-B
  let q := 2^W-1
  have hpow : 2≤(2:ℕ)^W := by
    calc 2 = 2^1 := by norm_num
         _ ≤ 2^W := Nat.pow_le_pow_right (by decide) hw
  have qpos : 0<q := by dsimp [q]; omega
  let m := (d/4)/q
  let v := (d/4)%q
  let u := d%4
  have eq1 : v+m*q=d/4 := by simpa [v,m,Nat.mul_comm] using Nat.mod_add_div (d/4) q
  have eq2 : u+4*(d/4)=d := Nat.mod_add_div d 4
  have uv : u<4 := Nat.mod_lt _ (by decide)
  have vv : v<2^W := (Nat.mod_lt _ qpos).trans_le (Nat.sub_le _ _)
  obtain ⟨b,hb⟩ := binary_digits W v vv
  have mq : m*q≤d/4 := by omega
  have dD : d≤D := Nat.sub_le _ _
  have hMQ : 4*(m*q)≤D := by omega
  have cap : D<1024*(4*q) := by
    rw [show W+2=(W+1)+1 by omega,pow_succ,pow_succ] at hi
    dsimp [q]
    omega
  have hm : m≤1024 := by
    have H : m*(4*q)<1024*(4*q) := by rw [←Nat.mul_assoc,Nat.mul_comm m 4,Nat.mul_assoc]; omega
    exact (Nat.lt_of_mul_lt_mul_right H).le
  refine ⟨m,hm,b,u,uv,?_⟩
  rw [ideal_perturbed,eB.symm,hb]
  have qCast : (q:ℤ)=2^W-1 := by exact_mod_cast (Int.ofNat_sub (by omega : 1≤2^W))
  rw [←qCast]
  have U : B+4*(m*q+v)+u=D := by omega
  exact_mod_cast U

end SelectorIdealArithmetic
#print axioms SelectorIdealArithmetic.align_target
#print axioms SelectorIdealArithmetic.ordered_perturbation
