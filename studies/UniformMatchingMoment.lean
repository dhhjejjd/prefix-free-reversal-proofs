import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset

namespace UniformMatchingMoment
open scoped BigOperators

theorem factor_cross (n w t : ℕ) (h : w≤n) :
    w.descFactorial t * n^t ≤ n.descFactorial t * w^t := by
  induction t with
  | zero => simp
  | succ t ih =>
    by_cases lt : w≤t
    · have e : w.descFactorial (t+1)=0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [e,zero_mul]
      exact Nat.zero_le _
    · have hw : t≤w := by omega
      have hn : t≤n := hw.trans h
      have cross : (w-t)*n≤(n-t)*w := by
        have E := Nat.mul_le_mul_right t h
        have x : w-t+t=w := Nat.sub_add_cancel hw
        have y : n-t+t=n := Nat.sub_add_cancel hn
        nlinarith
      rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
      calc
        (w-t) * w.descFactorial t * (n^t*n) = ((w-t)*n)*(w.descFactorial t*n^t) := by ring
        _ ≤ ((n-t)*w)*(n.descFactorial t*w^t) := Nat.mul_le_mul cross ih
        _ = (n-t)*n.descFactorial t*(w^t*w) := by ring

theorem choose_cross (n w t : ℕ) (h : w≤n) :
    w.choose t * n^t ≤ n.choose t * w^t := by
  have B := factor_cross n w t h
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
    mul_assoc,mul_assoc] at B
  exact Nat.le_of_mul_le_mul_left B (Nat.factorial_pos _)

variable {A B : Type*} [DecidableEq A] [DecidableEq B]

theorem inclusion_count_bound (U S : Finset A) (w : ℕ) (hS : S⊆U) (hw : w≤U.card)
    (hU : 0<U.card) :
    (((U.powersetCard w).filter (S⊆·)).card : ℚ) ≤
      (U.card.choose w : ℚ)*((w : ℚ)/U.card)^S.card := by
  let n := U.card
  let t := S.card
  have ht : t≤n := Finset.card_le_card hS
  have hn : (0:ℚ)<n := by exact_mod_cast hU
  by_cases st : t≤w
  · rw [Finset.card_filter_powersetCard_subset S U w hS st]
    change ((n-t).choose (w-t):ℚ) ≤ (n.choose w:ℚ)*((w:ℚ)/n)^t
    have P : (0:ℚ)<n.choose t := by exact_mod_cast Nat.choose_pos ht
    have C : ((n.choose w:ℚ)*(w.choose t)) =
        (n.choose t:ℚ)*((n-t).choose (w-t)) := by exact_mod_cast Nat.choose_mul st
    have cross : (w.choose t:ℚ)*(n:ℚ)^t ≤ (n.choose t:ℚ)*(w:ℚ)^t := by
      exact_mod_cast choose_cross n w t hw
    have b : (w.choose t:ℚ) ≤ (n.choose t:ℚ)*((w:ℚ)/n)^t := by
      rw [div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos hn _)]
      exact cross
    apply (mul_le_mul_iff_left₀ P).mp
    calc
      ((n-t).choose (w-t):ℚ)*(n.choose t) = (n.choose w:ℚ)*(w.choose t) := by
        rw [mul_comm,←C]
      _ ≤ (n.choose w:ℚ)*((n.choose t:ℚ)*((w:ℚ)/n)^t) :=
        mul_le_mul_of_nonneg_left b (by positivity)
      _ = (n.choose w:ℚ)*((w:ℚ)/n)^t*(n.choose t:ℚ) := by ring
  · have e : (U.powersetCard w).filter (S⊆·)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro V hv
      obtain ⟨vf,vs⟩ := Finset.mem_filter.mp hv
      have H := Finset.card_le_card vs
      rw [(Finset.mem_powersetCard.mp vf).2] at H
      exact st H
    rw [e,Finset.card_empty,Nat.cast_zero]
    positivity

def endpoints (ends : B→Finset A) (F : Finset B) : Finset A := F.biUnion ends

def alive (E : Finset B) (ends : B→Finset A) (S : Finset A) : Finset B :=
  E.filter fun i => ends i⊆S

theorem endpoints_subset_iff (ends : B→Finset A) (F : Finset B) (S : Finset A) :
    endpoints ends F⊆S ↔ ∀ i∈F, ends i⊆S := by
  simp [endpoints,Finset.biUnion_subset]

theorem endpoints_card (E : Finset B) (ends : B→Finset A) (F : Finset B)
    (hF : F⊆E) (pair : (↑E : Set B).Pairwise (fun a b => Disjoint (ends a) (ends b)))
    (two : ∀ i∈E, (ends i).card=2) :
    (endpoints ends F).card=2*F.card := by
  unfold endpoints
  rw [Finset.card_biUnion (fun _ hi _ hj e => pair (hF hi) (hF hj) e)]
  have s : ∑ i∈F, (ends i).card=∑ _i∈F, 2 :=
    Finset.sum_congr rfl (fun i hi => two i (hF hi))
  rw [s]
  simp [Nat.mul_comm]

theorem moment_expansion (E : Finset B) (ends : B→Finset A) (S : Finset A) (η : ℚ) :
    (1+η)^(alive E ends S).card =
      ∑ F∈E.powerset, (if endpoints ends F⊆S then η^F.card else 0) := by
  let f : B→ℚ := fun i => if ends i⊆S then η else 0
  have prod : ∏ i∈E, (f i+1)=(1+η)^(alive E ends S).card := by
    have e : ∏ i∈E, (f i+1) = ∏ i∈E, if ends i⊆S then 1+η else 1 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases h : ends i⊆S <;> simp [f,h,add_comm]
    rw [e,←Finset.prod_filter]
    simp [alive]
  rw [←prod,Finset.prod_add]
  apply Finset.sum_congr rfl
  intro F _
  simp only [Pi.one_apply,Finset.prod_const_one,mul_one]
  by_cases h : endpoints ends F⊆S
  · rw [if_pos h]
    have h' := (endpoints_subset_iff _ _ _).mp h
    rw [show (∏ i ∈ F, f i) = ∏ _i∈F, η from
      Finset.prod_congr rfl (fun i hi => if_pos (h' i hi))]
    simp
  · rw [if_neg h]
    have h' : ∃ i∈F, ¬ends i⊆S := by
      rw [endpoints_subset_iff] at h
      push_neg at h
      exact h
    obtain ⟨i,hi,hno⟩ := h'
    exact Finset.prod_eq_zero hi (by simp [f,hno])

/-- Unnormalized exponential moment for arbitrary disjoint two-point
edges sampled without replacement, with no independence assumption. -/
theorem matching_moment (U : Finset A) (w : ℕ) (hw : w≤U.card) (hU : 0<U.card)
    (E : Finset B) (ends : B→Finset A) (scope : ∀ i∈E, ends i⊆U)
    (pair : (↑E : Set B).Pairwise (fun a b => Disjoint (ends a) (ends b)))
    (two : ∀ i∈E, (ends i).card=2) (η : ℚ) (he : 0≤η) :
    ∑ S∈U.powersetCard w, (1+η)^(alive E ends S).card ≤
      (U.card.choose w : ℚ)*(1+η*((w:ℚ)/U.card)^2)^E.card := by
  simp_rw [moment_expansion]
  rw [Finset.sum_comm]
  have count (F : Finset B) :
      ∑ S∈U.powersetCard w, (if endpoints ends F⊆S then η^F.card else 0) =
        η^F.card * (((U.powersetCard w).filter (endpoints ends F⊆·)).card:ℚ) := by
    rw [←Finset.sum_filter]
    simp [mul_comm]
  simp_rw [count]
  have H :
      (1+η*((w:ℚ)/U.card)^2)^E.card = ∑ F∈E.powerset, (η*((w:ℚ)/U.card)^2)^F.card := by
    have h := Finset.prod_add (fun _ : B => η*((w:ℚ)/U.card)^2) (fun _ : B => (1:ℚ)) E
    simpa [add_comm] using h
  rw [H,Finset.mul_sum]
  refine Finset.sum_le_sum (fun F hF => ?_)
  have sub := Finset.mem_powerset.mp hF
  have Fscope : endpoints ends F⊆U := (endpoints_subset_iff _ _ _).mpr (fun i hi => scope i (sub hi))
  have h := inclusion_count_bound U (endpoints ends F) w Fscope hw hU
  rw [endpoints_card E ends F sub pair two,pow_mul] at h
  have p := mul_le_mul_of_nonneg_left h (pow_nonneg he F.card)
  rw [mul_pow]
  convert p using 1
  ring

end UniformMatchingMoment
#print axioms UniformMatchingMoment.matching_moment
