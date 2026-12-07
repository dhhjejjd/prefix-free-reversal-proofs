import ReversalFormal.ParityCrossingObstruction

namespace ReversalFormal.GeneralGates
open ReversalFormal.CoprimeThree (turn)

theorem odd_pivot_local_capped (P : Spec l d) (odd : OddPivotImage P) (pivot : P.pivot=turn 0 1)
    (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m) (LL : 4≤l+1)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (loc : HasLocalPhase T) :
    CappedCoreRun P m (canonicalPotential T+1) T := by
  have induction' (n : Nat) : ∀ U : Mask (Pos l d m), CoreOnly U → HasLocalPhase U →
      canonicalPotential U=n → CappedCoreRun P m (canonicalPotential U+1) U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U UC UL eq
      have B : CappedCoreRun P m (canonicalPotential U+1) U ∨ LowerResult P U := by
        by_cases F : ∃ x : L l, U (.long x)=true
        · exact Or.inr (odd_pivot_nonempty_descent P odd pivot q2 D4 hd m0 U UC UL F)
        · rcases parity_empty_long_solver P odd pivot q2 D4 hd m0 LL U UC UL
            (fun x => Bool.eq_false_iff.2 (fun E => F ⟨x,E⟩)) with B|⟨X,R,XC,XL,W,Z⟩
          · exact Or.inl B
          · exact Or.inr ⟨X,XC,XL,W,R,Z⟩
      rcases B with R|⟨X,XC,XL,rank,_,lift⟩
      · exact R
      · exact lift _ (Nat.le_refl _) ((ih _ (by omega) X XC XL rfl).weaken (by omega))
  exact induction' _ T C loc rfl

private theorem length_two_all_pres (P : Spec 1 d) : PreservesLongParity P := by
  intro x
  fin_cases x
  · change (P.perm.toFun 0).val%2=(0:Fin 2).val%2
    rw [P.fixes_zero]
  · have eq : P.perm.toFun 1=1 := by
      have uz : P.perm.toFun 1≠0 := fun E => by
        have K := iso_inj P.perm (E.trans P.fixes_zero.symm)
        contradiction
      have e : (P.perm.toFun 1).val=1 := by
        have L := (P.perm.toFun 1).isLt
        have N : (P.perm.toFun 1).val≠0 := fun W => uz (Fin.ext W)
        omega
      exact Fin.ext e
    change (P.perm.toFun 1).val%2=(1:Fin 2).val%2
    rw [eq]

/-- This version does not assume that any nonpivot long position preserves
parity. The cap covers the true initial accepting mask as well. -/
theorem odd_pivot_peak_all_lengths (P : Spec l d) (odd : OddPivotImage P) (pivot : P.pivot=turn 0 1)
    (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (C : CoreOnly T) (loc : HasLocalPhase T) :
    ActualWordPeakLE P m T (canonicalPotential T+1) := by
  by_cases LL : 4≤l+1
  · exact (actualWordPeakLE_iff_core P m T C _).2 ⟨by omega,
      (coreWordPeakLE_iff_capped P m T _).2 (odd_pivot_local_capped P odd pivot q2 D4 hd m0 LL T C loc)⟩
  · have E : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _
    have L : l=1 := by obtain ⟨v,V⟩ := E; omega
    subst l
    exact parity_actual_word_peak_bound P (length_two_all_pres P) pivot q2 D4 hd m0 T C loc

theorem odd_pivot_reachable_iff (P : Spec l d) (odd : OddPivotImage P) (pivot : P.pivot=turn 0 1)
    (q2 : q l d=2) (D4 : 4∣d+1) (hd : 3*q l d≤d+1) (m0 : 0<m)
    (T : Mask (Pos l d m)) (C : CoreOnly T) :
    Hit P m T ↔ HasLocalPhase T := by
  constructor
  · rintro ⟨w,W⟩
    have N : w≠[] := by
      rintro rfl
      have E := congrFun W (Pos.finish : Pos l d m)
      change true=T .finish at E
      rw [C.1] at E
      contradiction
    have h : 0<l := by have E : 2∣l+1 := q2 ▸ Nat.gcd_dvd_left _ _; obtain ⟨v,V⟩ := E; omega
    exact W ▸ reachable_has_local_phase h P w N
  · intro L
    obtain ⟨w,W,_⟩ := odd_pivot_peak_all_lengths P odd pivot q2 D4 hd m0 T C L
    exact ⟨w,W⟩

theorem odd_pivot_model_end_to_end (P : Spec l d) (odd : OddPivotImage P)
    (pivot : P.pivot=turn 0 1) (q2 : q l d=2) (hd : 3*q l d≤d+1)
    (LE : l+1=h*2) (SE : d+1=(e+1)*2) (ev : Even (e+1)) (m0 : 0<m) :
    prefixFree (accepts (machine P m)) ∧
    Nat.card (Residuals (accepts (machine P m)))=2*h+2*(e+1)+m+2 ∧
    Nat.card (Residuals (reverseLang (accepts (machine P m)))) =
      1+2^m*(2^(2*h+2*(e+1))-(2^(h+1)+(2^(e+1)-2))^2) := by
  have D4 : 4∣d+1 := by
    obtain ⟨r,R⟩ := ev
    refine ⟨r,?_⟩
    rw [SE,R]
    omega
  refine ⟨isPrefixFree P m,by rw [source_card P m hd]; omega,?_⟩
  have E := reverse_card_add_missing_local P q2 hd LE SE ev m
  have Z : IsEmpty {T : Mask (Pos l d m) // CoreOnly T ∧ HasLocalPhase T ∧ ¬Hit P m T} :=
    ⟨fun ⟨T,C,L,N⟩ => N ((odd_pivot_reachable_iff P odd pivot q2 D4 hd m0 T C).2 L)⟩
  have J := @Nat.card_of_isEmpty {T : Mask (Pos l d m) // CoreOnly T ∧ HasLocalPhase T ∧ ¬Hit P m T} Z
  rwa [J,Nat.add_zero] at E


/-- The permutation really crosses phases, but fixes the unit pivot. -/
def oddCrossWitness : Spec 5 7 :=
  let p : Equiv.Perm (Fin 6) := Equiv.swap 2 3
  ⟨1,by decide,⟨p,p.symm,p.left_inv,p.right_inv⟩,by decide⟩

theorem oddCrossWitness_not_preserving : ¬PreservesLongParity oddCrossWitness := by
  intro H
  have E := H (2:Fin 6)
  have N : (oddCrossWitness.perm.toFun (2:Fin 6)).val%2≠(2:Fin 6).val%2 := by decide
  exact N E

theorem oddCrossWitness_card :
    Nat.card (Residuals (reverseLang (accepts (machine oddCrossWitness 1))))=30969 := by
  have E := (odd_pivot_model_end_to_end (h:=3) (e:=3) (m:=1) oddCrossWitness (by unfold OddPivotImage; decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).2.2
  exact E.trans (by decide)

end ReversalFormal.GeneralGates
