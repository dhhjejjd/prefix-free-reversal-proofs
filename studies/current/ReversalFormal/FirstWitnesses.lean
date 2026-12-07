import ReversalFormal.FourWitnessReach
import ReversalFormal.OddPrimeNecessity

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn single emptyMask)

private theorem sparse_short_single {m : ℕ} (T : Mask (Pos l 2 m))
    (no : ∀ j, ¬(T (.short j)=true ∧ T (.short (turn j 1))=true))
    (u : S 2) (U : T (.short u)=true) (v : S 2) :
    T (.short v)=oneAt u v := by
  rcases short_three_cases u v with E|E|E
  · subst v; simp [U]
  · subst v
    have nv := (short_three_ne u).1
    have h := Bool.eq_false_of_not_eq_true (fun H => no u ⟨U,H⟩)
    simp [h,nv]
  · subst v
    have nv := short_three_ne u
    have h := Bool.eq_false_of_not_eq_true (fun H => no (turn u 2) ⟨H,by rwa [nv.2.2.2]⟩)
    simp [h,nv.2.1]

theorem four_sparse_hit {l : ℕ} (hl : 0<l) (large : 2<l+1) (h3 : ¬3∣l+1)
    (T : Mask (Pos l 2 1)) (Tc : CoreOnly T) (zero : ∀ h : L l, T (.long h)=false)
    (no : ∀ j, ¬(T (.short j)=true ∧ T (.short (turn j 1))=true)) :
    Hit (standardSpec l 2 hl) 1 T := by
  classical
  let P := standardSpec l 2 hl
  have hd : 3*q l 2≤2+1 := by rw [three_q l h3]
  by_cases H : ∃ u, T (.short u)=true
  · obtain ⟨u,U⟩ := H
    have eq : T=fourMask zeros (oneAt u) (T (.chain 0)) := by
      funext z
      cases z with
      | long x => exact zero x
      | short x => simpa [single,oneAt,fourMask] using sparse_short_single T no u U x
      | chain i =>
        have E : i=0 := Subsingleton.elim _ _
        subst i
        rfl
      | finish => exact Tc.1
      | dead => exact Tc.2
    rw [eq]
    cases C : T (.chain 0)
    · have E : (fourMask (l:=l) zeros (oneAt u) false)=single (.short u) := by
        funext x
        cases x <;> simp [fourMask,single,zeros]
      rw [E]
      exact short_hit P 1 hd u
    · exact four_pure_short_chain_hit hl large h3 u
  · have ff (u : S 2) : T (.short u)=false := Bool.eq_false_of_not_eq_true (fun E => H ⟨u,E⟩)
    cases C : T (.chain 0)
    · have E : T=(emptyMask : Mask (Pos l 2 1)) := by
        funext z
        cases z with
        | long x => exact zero x
        | short x => exact ff x
        | chain i =>
          have E : i=0 := Subsingleton.elim _ _
          subst i
          exact C
        | finish => exact Tc.1
        | dead => exact Tc.2
      rw [E]
      exact hit_empty_general P 1
    · have E : T=single (.chain 0) := by
        funext z
        cases z with
        | long x => simpa [single] using zero x
        | short x => simpa [single] using ff x
        | chain i =>
          have E : i=0 := Subsingleton.elim _ _
          subst i
          simpa [single] using C
        | finish => simpa [single] using Tc.1
        | dead => simpa [single] using Tc.2
      rw [E]
      exact chain_hit P hd 0

theorem three_sparse_hit {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1)
    (T : Mask (Pos l 2 0)) (Tc : CoreOnly T) (zero : ∀ h : L l, T (.long h)=false)
    (no : ∀ j, ¬(T (.short j)=true ∧ T (.short (turn j 1))=true)) :
    Hit (standardSpec l 2 hl) 0 T := by
  classical
  let P := standardSpec l 2 hl
  have hd : 3*q l 2≤2+1 := by rw [three_q l h3]
  by_cases H : ∃ u, T (.short u)=true
  · obtain ⟨u,U⟩ := H
    have eq : T=single (.short u) := by
      funext z
      cases z with
      | long x => simpa [single] using zero x
      | short x => simpa [single,oneAt,fourMask] using sparse_short_single T no u U x
      | chain i => exact i.elim0
      | finish => simpa [single] using Tc.1
      | dead => simpa [single] using Tc.2
    rw [eq]; exact short_hit P 0 hd u
  · have eq : T=(emptyMask : Mask (Pos l 2 0)) := by
      funext z
      cases z with
      | long x => exact zero x
      | short x => exact Bool.eq_false_of_not_eq_true (fun E => H ⟨x,E⟩)
      | chain i => exact i.elim0
      | finish => exact Tc.1
      | dead => exact Tc.2
    rw [eq]; exact hit_empty_general P 0

theorem four_complete {l : ℕ} (large : 2<l+1) (hl : 0<l) (h3 : ¬3∣l+1) :
    ReachComplete (standardSpec l 2 hl) 1 := by
  have q1 := three_q l h3
  apply reach_complete_from_remaining_pure hl 1 (by rw [q1]) (by rw [q1]; decide)
  intro T Tc zero _ no
  exact Or.inl (four_sparse_hit hl large h3 T Tc zero (by simpa [q1] using no))

theorem three_complete {l : ℕ} (hl : 0<l) (h3 : ¬3∣l+1) :
    ReachComplete (standardSpec l 2 hl) 0 := by
  have q1 := three_q l h3
  apply reach_complete_from_remaining_pure hl 0 (by rw [q1]) (by rw [q1]; decide)
  intro T Tc zero _ no
  exact Or.inl (three_sparse_hit hl h3 T Tc zero (by simpa [q1] using no))

theorem deficit_sixteen_witness (n : ℕ) (hn : 19≤n) (h3 : ¬3∣n) :
    ∃ D : DFA (Pos (n-7) 2 1),
      accessible D ∧ separation D ∧ prefixFree (accepts D) ∧
      Nat.card (Residuals (accepts D))=n ∧
      Nat.card (Residuals (reverseLang (accepts D)))+16=1+2^(n-2) := by
  let l := n-7
  have hl : 0<l := by omega
  have large : 2<l+1 := by omega
  have div : ¬3∣l+1 := by
    intro J
    apply h3
    have E : n=(l+1)+6 := by omega
    rw [E]
    exact Nat.dvd_add J (by decide)
  let P := standardSpec l 2 hl
  have G : 3*q l 2≤2+1 := by rw [three_q l div]
  refine ⟨machine P 1,source_accessible P 1 G,source_separated P 1 G,isPrefixFree P 1,?_,?_⟩
  · have A := source_card P 1 G
    omega
  · have A := standard_reverse_count_of_complete hl 1 G (four_complete large hl div)
    change Nat.card (Residuals (reverseLang (accepts (machine P 1))))+16=1+2^((l+1)+4) at A
    rwa [show (l+1)+4=n-2 by omega] at A

theorem deficit_eight_witness (n : ℕ) (hn : 19≤n) (h3 : ¬3∣(n-5)) :
    ∃ D : DFA (Pos (n-6) 2 0),
      accessible D ∧ separation D ∧ prefixFree (accepts D) ∧
      Nat.card (Residuals (accepts D))=n ∧
      Nat.card (Residuals (reverseLang (accepts D)))+8=1+2^(n-2) := by
  let l := n-6
  have hl : 0<l := by omega
  have div : ¬3∣l+1 := by
    rw [show l+1=n-5 by omega]
    exact h3
  let P := standardSpec l 2 hl
  have G : 3*q l 2≤2+1 := by rw [three_q l div]
  refine ⟨machine P 0,source_accessible P 0 G,source_separated P 0 G,isPrefixFree P 0,?_,?_⟩
  · have A := source_card P 0 G
    omega
  · have A := standard_reverse_count_of_complete hl 0 G (three_complete hl div)
    change Nat.card (Residuals (reverseLang (accepts (machine P 0))))+8=1+2^((l+1)+3) at A
    rwa [show (l+1)+3=n-2 by omega] at A

end ReversalFormal.GeneralGates

namespace ReversalFormal

def RealizesDeficit (n M : ℕ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (D : DFA A), accessible D ∧ separation D ∧
    prefixFree (accepts D) ∧ Nat.card (Residuals (accepts D))=n ∧
    Nat.card (Residuals (reverseLang (accepts D)))+M=1+2^(n-2)

private theorem large_language_nonempty {A : Type} [Fintype A] (D : DFA A)
    (acc : accessible D) (sep : separation D)
    (big : 19≤Nat.card (Residuals (accepts D))) :
    ∃ w, accepts D w=true := by
  classical
  by_contra! H
  have same (x y : A) : x=y := by
    apply sep
    intro w
    obtain ⟨u,U⟩ := acc x
    obtain ⟨v,V⟩ := acc y
    have ends (w : Word) : accepts D w=false := Bool.eq_false_of_not_eq_true (H w)
    have X := ends (u++w)
    have Y := ends (v++w)
    change D.final (run D D.start (u++w))=false at X
    change D.final (run D D.start (v++w))=false at Y
    rw [run_append,U] at X
    rw [run_append,V] at Y
    exact X.trans Y.symm
  let e := originalEquiv D acc sep
  have he := Nat.card_congr (Equiv.mk e.toFun e.invFun e.left_inv e.right_inv)
  have inj : Function.Injective (fun _ : A => ()) := fun _ _ _ => same _ _
  have lim : Nat.card A≤1 := by simpa using Nat.card_le_card_of_injective _ inj
  omega

private theorem small_prime_power {q t : ℕ} (hq : q.Prime) (q2 : q≠2) (h : 1≤t)
    (K : q^t≤4) : q=3 ∧ t=1 := by
  have q3 : 3≤q := by have V := hq.two_le; omega
  have q4 : q≤4 := by
    have B := Nat.pow_le_pow_right hq.pos h
    rw [pow_one] at B
    omega
  have qeq : q=3 := by
    by_contra J
    have E : q=4 := by omega
    subst q
    exact (by decide : ¬Nat.Prime 4) hq
  subst q
  have t1 : t=1 := by
    by_contra J
    have B := Nat.pow_le_pow_right (by decide : 0<3) (show 2≤t by omega)
    norm_num at B
    omega
  exact ⟨rfl,t1⟩

/-- Complete end-to-end characterization of deficit 16. -/
theorem deficit_sixteen_iff (n : ℕ) (hn : 19≤n) : RealizesDeficit n 16 ↔ ¬3∣n := by
  constructor
  · rintro ⟨A,inst,D,acc,sep,pf,nn,rev⟩
    letI : Fintype A := inst
    have ne := large_language_nonempty D acc sep (by omega)
    have E : n-2+2=Nat.card (Residuals (accepts D)) := by omega
    obtain ⟨r,q,t,R,qp,q2,ht,small,fail⟩ := upper_band_odd_prime_necessary D acc sep pf ne
      (n-2) 16 (by omega) E rev (by omega)
    have r4 : r=4 := (Nat.pow_right_injective (by decide : 2≤2)) R.symm
    subst r
    obtain ⟨qj,tj⟩ := small_prime_power qp q2 ht small
    subst q
    subst t
    intro H
    have V : 3∣n-6 := Nat.dvd_sub H (by decide)
    apply fail
    rw [pow_one,show n-2-4=n-6 by omega]
    exact V
  · intro div
    obtain ⟨D,acc,sep,pf,nn,rev⟩ := GeneralGates.deficit_sixteen_witness n hn div
    exact ⟨_,inferInstance,D,acc,sep,pf,nn,rev⟩

/-- Complete end-to-end characterization of deficit 8. -/
theorem deficit_eight_iff (n : ℕ) (hn : 19≤n) : RealizesDeficit n 8 ↔ ¬3∣(n-5) := by
  constructor
  · rintro ⟨A,inst,D,acc,sep,pf,nn,rev⟩
    letI : Fintype A := inst
    have ne := large_language_nonempty D acc sep (by omega)
    have E : n-2+2=Nat.card (Residuals (accepts D)) := by omega
    obtain ⟨r,q,t,R,qp,q2,ht,small,fail⟩ := upper_band_odd_prime_necessary D acc sep pf ne
      (n-2) 8 (by omega) E rev (by omega)
    have r3 : r=3 := (Nat.pow_right_injective (by decide : 2≤2)) R.symm
    subst r
    obtain ⟨qj,tj⟩ := small_prime_power qp q2 ht (by omega)
    subst q
    subst t
    intro H
    apply fail
    rw [pow_one,show n-2-3=n-5 by omega]
    exact H
  · intro div
    obtain ⟨D,acc,sep,pf,nn,rev⟩ := GeneralGates.deficit_eight_witness n hn div
    exact ⟨_,inferInstance,D,acc,sep,pf,nn,rev⟩

end ReversalFormal

namespace ReversalFormal

theorem deficit_eight_by_residue (n : ℕ) (hn : 19≤n) :
    RealizesDeficit n 8 ↔ n%3≠2 := by
  rw [deficit_eight_iff n hn,Nat.dvd_iff_mod_eq_zero]
  omega

theorem deficit_sixteen_by_residue (n : ℕ) (hn : 19≤n) :
    RealizesDeficit n 16 ↔ n%3≠0 := by
  rw [deficit_sixteen_iff n hn,Nat.dvd_iff_mod_eq_zero]

end ReversalFormal
