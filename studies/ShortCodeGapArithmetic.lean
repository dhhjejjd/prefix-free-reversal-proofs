import ReversalFormal.SelectorIdealArithmetic

namespace ShortCodeGapArithmetic
open SelectorIdealArithmetic

def cost {W : ℕ} (p : Fin (W+1)→ℕ) : ℕ := p 0+7*(W+1)+10

def ideal {W : ℕ} (p : Fin (W+1)→ℕ) : ℤ :=
  12*2^W+(weight p:ℤ)+4-(cost p:ℤ)

theorem deltas {W : ℕ} (x : Fin (W+1)→ℕ) (m : ℕ) (b : Fin W→Bool) :
    cost (perturbed x m b)=cost (triple x)+m ∧
    ideal (perturbed x m b)=ideal (triple x)+2*((m:ℤ)*(2^W-1)+digits b) := by
  have c : cost (perturbed x m b)=cost (triple x)+m := by
    simp [cost,perturbed,triple]
    omega
  refine ⟨c,?_⟩
  unfold ideal
  rw [weight_perturbed,c,pow_succ]
  have h : 1≤(2:ℕ)^W*2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  push_cast [Nat.cast_sub h]
  ring

theorem baseline {W : ℕ} (x : Fin (W+1)→ℕ) : 0 ≤ ideal (triple x) := by
  have mass : triple x 0+1≤weight (triple x) := by
    unfold weight
    rw [Fin.sum_univ_succ]
    simp
  have z (k : ℕ) : 7*(k+1)+5 ≤ (12:ℕ)*2^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      have pp : 0<(2:ℕ)^k := by positivity
      rw [pow_succ]
      omega
  have Z : (7:ℤ)*((W:ℤ)+1)+5 ≤ 12*2^W := by exact_mod_cast z W
  have M : (triple x 0 : ℤ)+1≤(weight (triple x):ℤ) := by exact_mod_cast mass
  unfold ideal cost
  push_cast
  omega

theorem align {W : ℕ} (hw : 1≤W) (x : Fin (W+1)→ℕ)
    (D : ℕ) (lo : ideal (triple x)≤D) (hi : D<128*2^(W+2)) :
    ∃ m≤512, ∃ b : Fin W→Bool, ∃ u : ℕ, u<2 ∧
      ideal (perturbed x m b)+(u:ℤ)=D := by
  let B := (ideal (triple x)).toNat
  have eB : (B:ℤ)=ideal (triple x) := Int.toNat_of_nonneg (baseline x)
  have hB : B≤D := by exact_mod_cast (eB ▸ lo)
  let d := D-B
  let q := 2^W-1
  have hpow : 2≤(2:ℕ)^W := by
    calc 2 = 2^1 := by norm_num
         _ ≤ 2^W := Nat.pow_le_pow_right (by decide) hw
  have qpos : 0<q := by dsimp [q]; omega
  let m := (d/2)/q
  let v := (d/2)%q
  let u := d%2
  have eq1 : v+m*q=d/2 := by simpa [v,m,Nat.mul_comm] using Nat.mod_add_div (d/2) q
  have eq2 : u+2*(d/2)=d := Nat.mod_add_div d 2
  have uv : u<2 := Nat.mod_lt _ (by decide)
  have vv : v<2^W := (Nat.mod_lt _ qpos).trans_le (Nat.sub_le _ _)
  obtain ⟨b,hb⟩ := binary_digits W v vv
  have mq : m*q≤d/2 := by omega
  have dD : d≤D := Nat.sub_le _ _
  have hMQ : 2*(m*q)≤D := by omega
  have cap : D<512*(2*q) := by
    rw [show W+2=(W+1)+1 by omega,pow_succ,pow_succ] at hi
    dsimp [q]
    omega
  have hm : m≤512 := by
    have H : m*(2*q)<512*(2*q) := by rw [←Nat.mul_assoc,Nat.mul_comm m 2,Nat.mul_assoc]; omega
    exact (Nat.lt_of_mul_lt_mul_right H).le
  refine ⟨m,hm,b,u,uv,?_⟩
  rw [(deltas x m b).2,eB.symm,hb]
  have qCast : (q:ℤ)=2^W-1 := by exact_mod_cast (Int.ofNat_sub (by omega : 1≤2^W))
  rw [←qCast]
  have U : B+2*(m*q+v)+u=D := by omega
  exact_mod_cast U

end ShortCodeGapArithmetic
#print axioms ShortCodeGapArithmetic.align
