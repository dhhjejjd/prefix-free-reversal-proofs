import ReversalFormal.ThreeChainWitness

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_zero turn_start turn_inj)

theorem short_step_mod {l d : ℕ} (x : S d) (k : ℕ) :
    (turn x k).val % q l d=(x.val+k)%q l d := by
  change ((x.val+k)%(d+1))%q l d=_
  exact Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_right (l+1) (d+1))

theorem short_step_same_phase {l d : ℕ} (x : S d) :
    (turn x (q l d)).val%q l d=x.val%q l d := by
  rw [short_step_mod]
  simp [Nat.add_mod]

theorem short_splice_other_phase {l d : ℕ} (hq : 1<q l d) (x : S d) :
    (turn x (offset l d)).val%q l d≠x.val%q l d := by
  let a := q l d
  have eq : offset l d=1 := by unfold offset; rw [if_neg (by omega : q l d≠1)]
  rw [short_step_mod,eq]
  change (x.val+1)%a≠x.val%a
  have high : 1<a := hq
  intro E
  have z := Nat.mod_add_div x.val a
  have w := Nat.mod_add_div (x.val+1) a
  have e : (x.val+1)%a=((x.val%a)+1)%a := by
    exact (Nat.mod_add_mod _ _ _).symm
  rw [e] at E
  have lt := Nat.mod_lt x.val (by omega : 0<a)
  by_cases H : x.val%a+1<a
  · rw [Nat.mod_eq_of_lt H] at E
    omega
  · have K : x.val%a+1=a := by omega
    rw [K,Nat.mod_self] at E
    omega

/-- At least three long points in any phase class allow avoiding two
forbidden positions, without assuming the circles independent. -/
theorem choose_long_phase_avoiding {l d : ℕ} (wide : 3*q l d≤l+1)
    (j : S d) (u v : L l) :
    ∃ h : L l, h.val≡j.val [MOD q l d] ∧ h≠u ∧ h≠v := by
  classical
  let a := q l d
  have ap : 0<a := Nat.gcd_pos_of_pos_left _ (by omega)
  let b := j.val%a
  have ba : b<a := Nat.mod_lt _ ap
  have W : 3*a≤l+1 := wide
  let h0 : L l := ⟨b,by omega⟩
  let h1 : L l := ⟨b+a,by omega⟩
  let h2 : L l := ⟨b+2*a,by omega⟩
  have h0M : h0.val≡j.val [MOD a] := by
    change (j.val%a)%a=j.val%a
    simp
  have h1M : h1.val≡j.val [MOD a] := by
    change (j.val%a+a)%a=j.val%a
    simp [Nat.add_mod]
  have h2M : h2.val≡j.val [MOD a] := by
    change (j.val%a+2*a)%a=j.val%a
    simp [Nat.add_mod]
  have h01 : h0≠h1 := by intro E; have K := congrArg Fin.val E; change b=b+a at K; omega
  have h02 : h0≠h2 := by intro E; have K := congrArg Fin.val E; change b=b+2*a at K; omega
  have h12 : h1≠h2 := by intro E; have K := congrArg Fin.val E; change b+a=b+2*a at K; omega
  by_contra! bad
  have E0 := bad h0 h0M
  have E1 := bad h1 h1M
  have E2 := bad h2 h2M
  by_cases U : h0=u
  · have V := E1 (fun x => h01 (U.trans x.symm))
    rcases eq_or_ne h2 u with P|P
    · exact h02 (U.trans P.symm)
    · exact h12 (V.trans (E2 P).symm)
  · have V := E0 U
    by_cases R : h1=u
    · have N : h2≠u := fun J => h12 (R.trans J.symm)
      exact h02 (V.trans (E2 N).symm)
    · exact h01 (V.trans (E1 R).symm)

theorem unique_one_neutral_anchor {l d : ℕ} (wide : 3*q l d≤l+1)
    (j : S d) (u : L l) :
    ∃ h : L l, h.val≡j.val [MOD q l d] ∧ h≠u ∧ turn h 1≠u := by
  obtain ⟨v,V⟩ := long_prev u
  obtain ⟨h,H,hu,hv⟩ := choose_long_phase_avoiding wide j u v
  exact ⟨h,H,hu,fun E => hv (turn_inj _ (E.trans V.symm))⟩

def ShortPair (T : Mask (Pos l d m)) : Prop :=
  ∃ j : S d, T (.short j)=true ∧ T (.short (turn j (q l d)))=true

theorem zero_pair_in_class {l d m : ℕ} (odd : Odd ((d+1)/q l d))
    (T : Mask (Pos l d m)) (no : ¬ShortPair T) (x : S d) :
    ∃ j : S d, j.val%q l d=x.val%q l d ∧
      T (.short j)=false ∧ T (.short (turn j (q l d)))=false := by
  let a := q l d
  have ap : 0<a := Nat.gcd_pos_of_pos_left _ (by omega)
  have al : a≤l+1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  let h : L l := ⟨x.val%a,(Nat.mod_lt _ ap).trans_le al⟩
  obtain ⟨j,J,V⟩ := odd_phase_pair T h odd
  have M : j.val%a=x.val%a := by
    change (x.val%a)%a=j.val%a at J
    simpa using J.symm
  refine ⟨j,M,?_⟩
  cases E : T (.short j)
  · exact ⟨rfl,V.symm.trans E⟩
  · exact (no ⟨j,E,V.symm.trans E⟩).elim

/-- In the odd step-q cycle of a marked one, absence of adjacent ones forces
a 1,0,0 triple in that same phase class. -/
theorem sparse_triple_in_class {l d m : ℕ} (odd : Odd ((d+1)/q l d))
    (T : Mask (Pos l d m)) (no : ¬ShortPair T) (x : S d)
    (x1 : T (.short x)=true) :
    ∃ s : S d, s.val%q l d=x.val%q l d ∧ T (.short s)=true ∧
      T (.short (turn s (q l d)))=false ∧
      T (.short (turn (turn s (q l d)) (q l d)))=false := by
  classical
  let a := q l d
  let f (n : ℕ) := turn x (n*a)
  let B (n : ℕ) := T (.short (f n))
  have adv (n : ℕ) : turn (f n) a=f (n+1) := by
    unfold f
    rw [turn_add,Nat.add_mul,Nat.one_mul]
  have phase (n : ℕ) : (f n).val%a=x.val%a := by
    change (turn x (n*a)).val%q l d=_
    rw [short_step_mod]
    change (x.val+n*a)%a=x.val%a
    simp [Nat.add_mod]
  have zero (n : ℕ) (H : B n=true) : B (n+1)=false := by
    apply Bool.eq_false_of_not_eq_true
    intro K
    exact no ⟨f n,H,(congrArg (fun i => T (.short i)) (adv n)).trans K⟩
  by_contra! N
  have jump (n : ℕ) (H : B n=true) : B (n+1+1)=true := by
    apply Bool.eq_true_of_not_eq_false
    intro E
    apply N (f n) (phase n) H
    · rw [adv]
      exact zero n H
    · rw [adv,adv]
      exact E
  have even (t : ℕ) : B (2*t)=true := by
    induction t with
    | zero => simpa [B,f] using x1
    | succ t ih =>
      rw [show 2*(t+1)=2*t+1+1 by omega]
      exact jump _ ih
  obtain ⟨t,Tt⟩ := odd
  change (d+1)/a=2*t+1 at Tt
  have C : (2*t+1)*a=d+1 := by
    rw [←Tt]
    exact Nat.div_mul_cancel (show a∣d+1 from Nat.gcd_dvd_right (l+1) (d+1))
  have endB : B (2*t+1)=true := by simp [B,f,C,CoprimeThree.turn_period,x1]
  have E := zero (2*t) (even t)
  rw [endB] at E
  contradiction

end ReversalFormal.GeneralGates
