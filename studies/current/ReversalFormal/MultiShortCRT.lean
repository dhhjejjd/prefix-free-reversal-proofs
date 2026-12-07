import ReversalFormal.PhaseColorCount
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ChineseRemainder

namespace ReversalFormal.ExitObstructions

theorem phase_reduced_period {A : Type*} [Finite A] (p : Equiv.Perm A) (h z : A) :
    cyclePeriod (p^cyclePeriod p h) z =
      cyclePeriod p z / (cyclePeriod p z).gcd (cyclePeriod p h) := by
  have J := @Function.minimalPeriod_iterate_eq_div_gcd A p z (cyclePeriod p h)
    (cycle_period_pos p h).ne'
  rw [Equiv.Perm.iterate_eq_pow] at J
  exact J

theorem modulus_of_same_rotated_point {A : Type*} (f : Equiv.Perm A) (z : A) (n j : ℕ)
    (E : (f^n) z=(f^j) z) : n≡j [MOD cyclePeriod f z] := by
  have R : (f^((n:ℤ)-(j:ℤ))) z=z := by
    have J := congrArg (fun v => (f^(-(j:ℤ))) v) E
    change (f^(-(j:ℤ))*f^(n:ℤ)) z=(f^(-(j:ℤ))*f^(j:ℤ)) z at J
    rw [←zpow_add,←zpow_add,neg_add_cancel,zpow_zero] at J
    rw [sub_eq_neg_add]
    exact J
  have K := (fixed_phase_iff_dvd f z _).1 R
  exact (Int.natCast_modEq_iff).1 (Int.modEq_iff_dvd.2 (by simpa [Int.ModEq] using dvd_neg.2 K))

/-- After fixing the exit, the reduced periods are the actual CRT moduli.
Every individually realizable set of short targets is jointly realizable
exactly when these moduli are pairwise coprime. -/
theorem independent_short_phase_iff {A : Type u} [Finite A] {I : Type v} [Fintype I]
    (p : Equiv.Perm A) (h : A) (anchors : I→A) :
    (∀ targets : I→A, (∀ i, targets i∈PairOrbits.Points (p^cyclePeriod p h) (anchors i)) →
      ∃ n : ℕ, ∀ i, ((p^cyclePeriod p h)^n) (anchors i)=targets i) ↔
    Pairwise (fun i j => (cyclePeriod (p^cyclePeriod p h) (anchors i)).Coprime
      (cyclePeriod (p^cyclePeriod p h) (anchors j))) := by
  classical
  let f := p^cyclePeriod p h
  let T (i : I) := cyclePeriod f (anchors i)
  constructor
  · intro all i j nij
    let target (s : I) : A := if s=j then f (anchors s) else anchors s
    have target_ok (s : I) : target s∈PairOrbits.Points f (anchors s) := by
      by_cases E : s=j
      · exact ⟨1,by simp [target,E]⟩
      · exact ⟨0,by simp [target,E]⟩
    obtain ⟨n,N⟩ := all target target_ok
    have p0 := N i
    have p1 := N j
    have E0 : (f^n) (anchors i)=(f^0) (anchors i) := by simpa [target,nij] using p0
    have E1 : (f^n) (anchors j)=(f^1) (anchors j) := by simpa [target] using p1
    have H0 := modulus_of_same_rotated_point f (anchors i) n 0 E0
    have H1 := modulus_of_same_rotated_point f (anchors j) n 1 E1
    have J := (H0.of_dvd (Nat.gcd_dvd_left (T i) (T j))).symm.trans
      (H1.of_dvd (Nat.gcd_dvd_right (T i) (T j)))
    change (T i).gcd (T j)=1
    have k : 0<(T i).gcd (T j) := Nat.gcd_pos_of_pos_left _ (cycle_period_pos f _)
    have dv : (T i).gcd (T j)∣1 := by
      simpa [Nat.modEq_zero_iff_dvd] using J.symm
    exact Nat.dvd_one.mp dv
  · intro co targets inside
    have r (i : I) : ∃ n : ℕ, (f^n) (anchors i)=targets i := by
      obtain ⟨j,J⟩ := inside i
      obtain ⟨n,N⟩ := perm_pow_rep_zpow f j
      exact ⟨n,by rw [N]; exact J⟩
    let a (i : I) := Classical.choose (r i)
    let n := Nat.chineseRemainderOfFinset a T Finset.univ
      (fun i _ => (cycle_period_pos f (anchors i)).ne') (fun i _ j _ E => co E)
    refine ⟨n.val,fun i => ?_⟩
    have H : n.val≡a i [MOD T i] := n.prop i (Finset.mem_univ i)
    exact (pow_agree_at_of_modEq f (anchors i) H).trans (Classical.choose_spec (r i))

end ReversalFormal.ExitObstructions
