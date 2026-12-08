import ReversalFormal.LinearNormalFormTransport
import Mathlib.NumberTheory.Chebyshev
import Mathlib.GroupTheory.Perm.Cycle.Type

namespace ReversalFormal.SuperpolyPhaseBudget
open ReversalFormal LinearPhasePropagation ConcreteGateSaturation BinaryOptionalGate LinearGateDrop ExitObstructions
set_option linter.style.haveILetI false

private theorem lcmUpto_le (t : ℕ) : Nat.lcmUpto t ≤ 2^(10*t) := by
  have H : Real.log (Nat.lcmUpto t : ℝ)≤(Real.log 4+4)*(t:ℝ) := by
    rw [←Chebyshev.psi_eq_log_lcmUpto]
    exact Chebyshev.psi_le_const_mul_self (by positivity)
  have B : (1:ℝ)/2≤Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have logfour : Real.log 4=2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  rw [logfour] at H
  have X : Real.log (Nat.lcmUpto t : ℝ) ≤ Real.log ((2:ℝ)^(10*t)) := by
    rw [Real.log_pow]
    push_cast
    have p := mul_le_mul_of_nonneg_right (show 2*Real.log 2+4≤10*Real.log 2 by linarith)
      (show (0:ℝ)≤t by positivity)
    linarith
  have Y := (Real.log_le_log_iff (by exact_mod_cast Nat.lcmUpto_pos t)
    (by positivity : (0:ℝ)<(2:ℝ)^(10*t))).mp X
  exact_mod_cast Y

private theorem mul_card_filter_lt (s : Multiset ℕ) (t : ℕ) :
    t*(s.filter (t<·)).card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases H : t<a
    · simp only [Multiset.filter_cons_of_pos s H,Multiset.card_cons,Multiset.sum_cons]
      rw [Nat.mul_succ]
      change t*(s.filter (fun z=>t<z)).card+t≤a+s.sum
      omega
    · simp only [Multiset.filter_cons_of_neg s H,Multiset.sum_cons]
      change t*(s.filter (fun z=>t<z)).card≤a+s.sum
      omega

/-- The lcm of positive summands of total at most r does not require an
exponential-in-r estimate. Small parts share a universal lcm cutoff;
there can only be r/t large parts. -/
theorem lcm_split_bound (s : Multiset ℕ) (r t : ℕ) (ht : 0<t)
    (pos : ∀ m∈s,0<m) (sum : s.sum≤r) :
    s.lcm ≤ 2^(10*t)*(r+1)^(r/t) := by
  classical
  let B := s.filter (t<·)
  have dvd : s.lcm ∣ Nat.lcmUpto t * B.prod := by
    apply Multiset.lcm_dvd.mpr
    intro x X
    by_cases H : t<x
    · apply dvd_mul_of_dvd_right
      exact Multiset.dvd_prod (Multiset.mem_filter.mpr ⟨X,H⟩)
    · apply dvd_mul_of_dvd_left
      exact Finset.dvd_lcm (s:=Finset.Icc 1 t) (f:=id)
        (Finset.mem_Icc.mpr ⟨pos x X,by omega⟩)
  have Bp : 0<B.prod := by
    exact Multiset.prod_pos (fun x X => pos x (Multiset.mem_filter.mp X).1)
  have L := Nat.le_of_dvd (Nat.mul_pos (Nat.lcmUpto_pos t) Bp) dvd
  have card : B.card≤r/t := (Nat.le_div_iff_mul_le ht).mpr (by
    rw [mul_comm]
    exact (mul_card_filter_lt s t).trans sum)
  have big := Multiset.prod_le_pow_card B (r+1) (by
    intro x X
    exact ((Multiset.le_sum_of_mem (Multiset.mem_filter.mp X).1).trans sum).trans (by omega))
  exact L.trans (Nat.mul_le_mul (lcmUpto_le t)
    (big.trans (Nat.pow_le_pow_right (by omega) card)))

theorem order_split_bound {S : Type} [Fintype S] [DecidableEq S]
    (σ : Equiv.Perm S) (t : ℕ) (ht : 0<t) :
    orderOf σ≤2^(10*t)*(Fintype.card S+1)^(Fintype.card S/t) := by
  rw [←Equiv.Perm.lcm_cycleType]
  exact lcm_split_bound _ _ _ ht
    (fun x h=> (Equiv.Perm.two_le_of_mem_cycleType h).trans_lt' (by decide))
    (Equiv.Perm.sum_cycleType_le σ)

variable {L : ℕ} [NeZero L] {S : Type} [Fintype S] [DecidableEq S]

/-- A computable phase budget without computing the order of the short
permutation. Each choice of t gives a valid test. -/
theorem split_budget_admits_all (start : Core L S) (σ : Equiv.Perm S) (G : Gate (Core L S))
    (E : G.exit=.inl 0)
    (off : ∀ x y z,G.read x=some z → G.read y=some z →
      x=y ∨ ∃ a b : S,x=.inr a ∧ y=.inr b)
    (t : ℕ) (ht : 0<t)
    (budget : (extra start (spin σ) G longPoints).card+L+1 <
      2^(L/(2^(10*t)*(Fintype.card S+1)^(Fintype.card S/t)))-1)
    (X : Finset (Core L S)) (h : ZMod L) :
    ∃ k : ℕ, (conj ((spin σ)^k) G).exit=.inl h ∧ Compatible (conj ((spin σ)^k) G) X := by
  have P : 0 < L.gcd (orderOf σ) :=
    Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne L))
  have Gc := (Nat.gcd_le_right L (orderOf_pos σ)).trans (order_split_bound σ t ht)
  have V := Nat.div_le_div_left Gc P (a:=L)
  have W := Nat.pow_le_pow_right (by decide : 0<2) V
  exact budget_admits_all start σ G E off (budget.trans_le (Nat.sub_le_sub_right W _)) X h

private theorem two_pow_large (x : ℕ) (H : 4≤x) : 2*x+4≤2^x := by
  induction x with
  | zero => omega
  | succ x ih =>
    by_cases h : 4≤x
    · have Q := ih h
      rw [pow_succ]
      omega
    · have q : x=3 := by omega
      subst x
      decide

/-- A dyadic family of explicit certificates for the superpolynomial
window. The input b can be computed as log₂ L. No group order is input. -/
theorem dyadic_phase_budget (start : Core L S) (σ : Equiv.Perm S) (G : Gate (Core L S))
    (E : G.exit=.inl 0)
    (off : ∀ x y z,G.read x=some z → G.read y=some z →
      x=y ∨ ∃ a b : S,x=.inr a ∧ y=.inr b)
    (a b : ℕ) (size : 24*2^a≤b) (LB : 2^b≤L) (UB : L<2^(b+1))
    (short : Fintype.card S≤(2^a)^2)
    (short' : Fintype.card S*(2*a+1)≤2*(2^a)^2)
    (budget : (extra start (spin σ) G longPoints).card≤2^((2^a)^2))
    (X : Finset (Core L S)) (h : ZMod L) :
    ∃ k : ℕ, (conj ((spin σ)^k) G).exit=.inl h ∧ Compatible (conj ((spin σ)^k) G) X := by
  let t : ℕ := 2^a
  let r := Fintype.card S
  have tp : 0<t := by positivity
  change 24*t≤b at size
  change r≤t^2 at short
  change r*(2*a+1)≤2*t^2 at short'
  change (extra start (spin σ) G longPoints).card≤2^(t^2) at budget
  have rbase : r+1≤2^(2*a+1) := by
    rw [pow_add,pow_one]
    have T : (2:ℕ)^(2*a)=t^2 := by dsimp [t]; rw [←pow_mul,mul_comm]
    rw [T]
    have z : 0<t^2 := by positivity
    omega
  have ex : (2*a+1)*(r/t)≤2*t := by
    have H := Nat.mul_le_mul_right (2*a+1) (Nat.div_mul_le_self r t)
    have I : ((2*a+1)*(r/t))*t ≤ (2*t)*t := by
      calc
        _ = (r/t*t)*(2*a+1) := by ring
        _ ≤ r*(2*a+1) := H
        _ ≤ 2*t^2 := short'
        _ = _ := by ring
    exact (Nat.le_of_mul_le_mul_right I tp)
  let K := 2^(10*t)*(r+1)^(r/t)
  have Kp : 0<K := by dsimp [K]; positivity
  have KK : K≤2^(12*t) := by
    calc
      K ≤ 2^(10*t)*(2^(2*a+1))^(r/t) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rbase _)
      _ = 2^(10*t+(2*a+1)*(r/t)) := by rw [←pow_mul,←pow_add]
      _ ≤ 2^(12*t) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have div : 2^(b-12*t)≤L/K := by
    apply (Nat.le_div_iff_mul_le Kp).mpr
    calc
      _ ≤ 2^(b-12*t)*2^(12*t) := Nat.mul_le_mul_left _ KK
      _ = 2^b := by rw [←pow_add,Nat.sub_add_cancel (by omega)]
      _ ≤ L := LB
  have e1 : b+4≤2^(b-12*t) := by
    have Q := two_pow_large (b-12*t) (by omega)
    omega
  have e2 : t^2+4≤2^(b-12*t) := by
    have texp : t≤2^t := by
      exact (Nat.lt_two_pow_self (n:=t)).le
    have TT : t^2≤2^(2*t) := by
      calc
        _ ≤ (2^t)^2 := Nat.pow_le_pow_left texp _
        _ = _ := by rw [←pow_mul,mul_comm]
    have hh := Nat.pow_le_pow_right (by decide : 0<2) (show 2*t+2≤b-12*t by omega)
    rw [pow_add] at hh
    have pp : 1≤2^(2*t) := Nat.succ_le_of_lt (by positivity)
    change 2^(2*t)*4≤_ at hh
    omega
  let j := max (t^2) (b+1)
  have jj : j+3≤L/K := by dsimp [j]; omega
  have one : 1≤2^j := Nat.succ_le_of_lt (by positivity)
  have L' : L≤2^j := UB.le.trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_right _ _))
  have M' : (extra start (spin σ) G longPoints).card≤2^j :=
    budget.trans (Nat.pow_le_pow_right (by decide : 0<2) (le_max_left (t^2) (b+1)))
  have fine : (extra start (spin σ) G longPoints).card+L+1 < 2^(L/K)-1 := by
    have f := Nat.pow_le_pow_right (by decide : 0<2) jj
    rw [pow_add] at f
    change 2^j*8≤_ at f
    omega
  exact split_budget_admits_all start σ G E off t tp fine X h

/-- An unlabelled single-exit transition table with no collisions
involving the exit orbit inherits the dyadic phase theorem by the
actual coordinate transport, not an extra cyclic-label hypothesis. -/
theorem unlabeled_dyadic_preimage {K : Type} [Fintype K] [DecidableEq K]
    (start : K) (p : Equiv.Perm K) (G : Gate K)
    (off : ∀ x y z,G.read x=some z → G.read y=some z →
      x=y ∨ (x∉PairOrbits.Points p G.exit ∧ y∉PairOrbits.Points p G.exit))
    (a b : ℕ) (size : 24*2^a≤b)
    (LB : 2^b≤cyclePeriod p G.exit) (UB : cyclePeriod p G.exit<2^(b+1))
    (short : Nat.card (Outside p G.exit)≤(2^a)^2)
    (short' : Nat.card (Outside p G.exit)*(2*a+1)≤2*(2^a)^2)
    (budget : (LinearNormalFormTransport.normalExtra start p G).card≤2^((2^a)^2))
    (X : Finset (Core (cyclePeriod p G.exit) (Outside p G.exit)))
    (h : ZMod (cyclePeriod p G.exit)) (hole : Sum.inl h∈X) :
    letI : NeZero (cyclePeriod p G.exit) := ⟨(cycle_period_pos p G.exit).ne'⟩
    letI : Fintype (Outside p G.exit) := Fintype.ofFinite _
    let p' := spin (L:=cyclePeriod p G.exit) (outsidePerm p G.exit)
    let G' := LinearNormalFormTransport.transportGate p G
    ∃ k Y, (conj (p'^k) G').exit=.inl h ∧ imageHoles (conj (p'^k) G') Y=X := by
  classical
  letI : NeZero (cyclePeriod p G.exit) := ⟨(cycle_period_pos p G.exit).ne'⟩
  letI : Fintype (Outside p G.exit) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at short short'
  let p' := spin (L:=cyclePeriod p G.exit) (outsidePerm p G.exit)
  let G' := LinearNormalFormTransport.transportGate p G
  obtain ⟨k,H,C⟩ := dyadic_phase_budget ((LinearNormalFormTransport.coreCoordinates p G.exit).symm start)
    (outsidePerm p G.exit) G' rfl (LinearNormalFormTransport.transport_collisions p G off)
    a b size LB UB short short' budget X h
  exact ⟨k,preHoles (conj (p'^k) G') X,H,exact_pre _ _ C (H ▸ hole)⟩

#print axioms order_split_bound
#print axioms split_budget_admits_all
#print axioms dyadic_phase_budget
#print axioms unlabeled_dyadic_preimage
end ReversalFormal.SuperpolyPhaseBudget
