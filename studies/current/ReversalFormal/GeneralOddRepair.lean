import ReversalFormal.GeneralLongRepair

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn turn_add turn_zero turn_inj turn_start ActualTrap Region)
open ReversalFormal.TopBand (bitCount)
open scoped BigOperators

theorem long_boundary (T : Mask (Pos l d m))
    (some : ∃ x : L l, T (.long x)=true) (hole : ∃ x : L l, T (.long x)=false) :
    ∃ h : L l, T (.long h)=false ∧ T (.long (turn h 1))=true := by
  classical
  by_contra! no
  obtain ⟨h,H⟩ := hole
  obtain ⟨z,Z⟩ := some
  have all (n : ℕ) : T (.long (turn h n))=false := by
    induction n with
    | zero => simpa using H
    | succ n ih =>
      have C := no (turn h n) ih
      rw [turn_add] at C
      exact Bool.eq_false_of_not_eq_true C
  obtain ⟨j,J⟩ := shift_to h z
  have B := all j
  rw [J,Z] at B
  contradiction

/-- Every phase class of the short circle contains a monochromatic
neighbor pair, because the within-class step has odd order. -/
theorem odd_phase_pair (T : Mask (Pos l d m)) (h : L l)
    (odd : Odd ((d+1)/q l d)) : ∃ j : S d, h.val ≡ j.val [MOD q l d] ∧
      T (.short j)=T (.short (turn j (q l d))) := by
  classical
  let a := q l d
  have ap : 0<a := Nat.gcd_pos_of_pos_left _ (by omega)
  have ad : a∣d+1 := Nat.gcd_dvd_right _ _
  have an : a≤d+1 := Nat.le_of_dvd (by omega) ad
  let j : S d := ⟨h.val%a,(Nat.mod_lt _ ap).trans_le an⟩
  let f (n : ℕ) := turn j (n*a)
  have phase (n : ℕ) : h.val ≡ (f n).val [MOD a] := by
    change h.val%a=((j.val+n*a)%(d+1))%a
    rw [Nat.mod_mod_of_dvd _ ad]
    change h.val%a=(h.val%a+n*a)%a
    simp [Nat.add_mod]
  by_contra! no
  let B (n : ℕ) := T (.short (f n))
  have step (n : ℕ) : B (n+1)=!B n := by
    have ne := no (f n) (phase n)
    have E : turn (f n) a=f (n+1) := by
      unfold f
      rw [turn_add,Nat.add_mul,Nat.one_mul]
    rw [E] at ne
    change B n≠B (n+1) at ne
    cases b : B n <;> cases c : B (n+1) <;> simp_all
  have pair (t : ℕ) : B (2*t)=B 0 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [show 2*(t+1)=2*t+1+1 by omega,step,step,Bool.not_not,ih]
  obtain ⟨t,Tt⟩ := odd
  change (d+1)/a=2*t+1 at Tt
  have C : (2*t+1)*a=d+1 := by rw [←Tt,Nat.div_mul_cancel ad]
  have same : f (2*t+1)=f 0 := by simp [f,C,CoprimeThree.turn_period]
  have s : B (2*t+1)=B 0 := congrArg (fun z => T (.short z)) same
  rw [step,pair] at s
  exact Bool.not_ne_self _ s

theorem standard_good_iff {l d : ℕ} (hl : 0<l) (Z : Region l) :
    Good (standardSpec l d hl) Z ↔ ∃ x, Z x := by
  classical
  constructor
  · intro G
    by_contra! Z0
    apply G
    let F (U : Region l) : Prop := ∀ x, ¬U x
    refine ⟨F,⟨?_,?_,?_,?_⟩,fun _ => False,by simp [F],fun x H => (Z0 x H).elim⟩
    · exact fun U H => ⟨0,H 0⟩
    · exact fun U H x v => (H x v).elim
    · exact fun U H y ⟨x,xu,_⟩ => H x xu
    · exact fun U H x0 => (H 0 x0).elim
  · rintro ⟨x,Zx⟩ ⟨F,tr,U,Uin,sub⟩
    have step (n : ℕ) : U (turn x n) := by
      induction n with
      | zero => simpa using sub x Zx
      | succ n ih =>
        rw [←turn_add]
        exact tr.closed U Uin _ ih
    obtain ⟨z,N⟩ := tr.proper U Uin
    obtain ⟨n,nz⟩ := shift_to x z
    exact N (nz ▸ step n)

noncomputable def GeneralRank (T : Mask (Pos l d m)) : ℕ := totalWeight T*(l+2)+longMass T

theorem generalRank_weight_lt {X T : Mask (Pos l d m)} (W : totalWeight X<totalWeight T) :
    GeneralRank X<GeneralRank T := by
  have B := longMass_le X
  have K := Nat.mul_le_mul_right (l+2) (show totalWeight X+1≤totalWeight T from W)
  rw [Nat.add_mul,Nat.one_mul] at K
  unfold GeneralRank
  omega

theorem generalRank_long_lt {X T : Mask (Pos l d m)} (W : totalWeight X=totalWeight T)
    (H : longMass X<longMass T) : GeneralRank X<GeneralRank T := by
  unfold GeneralRank
  rw [W]
  omega

/-- As soon as the target has both a long hole and a long one, a single
compatible inverse gate decreases the lexicographic weight. -/
theorem standard_mixed_long_descent {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    (odd : Odd ((d+1)/q l d))
    (T : Mask (Pos l d m)) (Tc : CoreOnly T)
    (one : ∃ x : L l, T (.long x)=true) (hole : ∃ x : L l, T (.long x)=false) :
    ∃ X : Mask (Pos l d m), CoreOnly X ∧ (∃ x : L l, X (.long x)=false) ∧
      BackStep (standardSpec l d hl) T X ∧ GeneralRank X<GeneralRank T := by
  let P := standardSpec l d hl
  obtain ⟨h,H,y⟩ := long_boundary T one hole
  obtain ⟨j,hj,tie⟩ := odd_phase_pair T h odd
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 hj
  have K' := Nat.le_of_lt K
  let X := repair P k h j T
  refine ⟨X,repair_coreOnly P k h j T K' lh sj,⟨h,repair_long_h_zero P k h j T K' lh sj⟩,
    repair_actual P hd k h j T K' lh sj Tc H tie,?_⟩
  have W := repair_weight P hd k h j T K' lh sj Tc H tie
  have L := standard_repair_longMass hl hd K' h j lh sj T H
  change totalWeight X+bitCount (T (.short j))=totalWeight T at W
  change longMass X+bitCount (T (.long (turn h 1)))=longMass T+bitCount (T (.short j)) at L
  rw [y] at L
  cases b : T (.short j)
  · rw [b] at W L
    simp [bitCount] at W L
    exact generalRank_long_lt W (by omega)
  · rw [b] at W
    simp [bitCount] at W
    exact generalRank_weight_lt (by omega)

end ReversalFormal.GeneralGates
