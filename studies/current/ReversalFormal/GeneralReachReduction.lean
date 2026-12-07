import ReversalFormal.GeneralOddRepair

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (turn single emptyMask)
open ReversalFormal.ExitObstructions (occupied mem_occupied)
open ReversalFormal.TopBand (bitCount)

theorem hit_empty_general (P : Spec l d) (m : Nat) : Hit P m (emptyMask : Mask (Pos l d m)) := by
  refine ⟨[true],?_⟩
  funext z
  cases z <;> rfl

theorem weight_at_most_one_hit (P : Spec l d) (m : ℕ) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (Tc : CoreOnly T) (small : totalWeight T≤1) :
    Hit P m T := by
  classical
  by_cases E : (occupied T).Nonempty
  · obtain ⟨z,zT⟩ := E
    have z1 : T z=true := mem_occupied.1 zT
    have only (w : Pos l d m) (wh : T w=true) : w=z := by
      have S : ({w,z} : Finset (Pos l d m))⊆occupied T := by
        simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
          And.intro (mem_occupied.2 wh) zT
      by_contra K
      have C := Finset.card_le_card S
      rw [Finset.card_pair K] at C
      change (occupied T).card≤1 at small
      omega
    have eq : T=single z := by
      funext w
      by_cases J : w=z
      · subst w; simp [single,z1]
      · have b : T w=false := Bool.eq_false_of_not_eq_true (fun h => J (only w h))
        simp [single,J,b]
    rw [eq]
    cases z with
    | long u => exact long_hit P m u
    | short v => exact short_hit P m hd v
    | chain i => exact chain_hit P hd i
    | finish => rw [Tc.1] at z1; contradiction
    | dead => rw [Tc.2] at z1; contradiction
  · have eq : T=(emptyMask : Mask (Pos l d m)) := by
      funext w
      cases wT : T w
      · rfl
      · exact (E ⟨w,mem_occupied.2 wT⟩).elim
    exact eq ▸ hit_empty_general P m

theorem wide_phase_choice (h : L l) (j : S d) :
    ∃ u : L l, u.val≡j.val [MOD q l d] := by
  let a := q l d
  have ap : 0<a := Nat.gcd_pos_of_pos_left _ (by omega)
  have al : a≤l+1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  let u : L l := ⟨j.val%a,(Nat.mod_lt _ ap).trans_le al⟩
  exact ⟨u,by change (j.val%a)%a=j.val%a; simp⟩

theorem standard_pure_pair_descent {l d : ℕ} (hl : 0<l) (hd : 3*q l d≤d+1)
    (T : Mask (Pos l d m)) (Tc : CoreOnly T) (zero : ∀ h : L l, T (.long h)=false)
    (j : S d) (one : T (.short j)=true) (next : T (.short (turn j (q l d)))=true) :
    ∃ X : Mask (Pos l d m), CoreOnly X ∧ (∃ h : L l, X (.long h)=false) ∧
      BackStep (standardSpec l d hl) T X ∧ GeneralRank X<GeneralRank T := by
  let P := standardSpec l d hl
  obtain ⟨h,phase⟩ := wide_phase_choice (0:L l) j
  obtain ⟨k,K,lh,sj⟩ := (phase_iff h j).1 phase
  have K' := Nat.le_of_lt K
  let X := repair P k h j T
  have tie : T (.short j)=T (.short (turn j (q l d))) := one.trans next.symm
  refine ⟨X,repair_coreOnly P k h j T K' lh sj,⟨h,repair_long_h_zero P k h j T K' lh sj⟩,
    repair_actual P hd k h j T K' lh sj Tc (zero h) tie,?_⟩
  have W := repair_weight P hd k h j T K' lh sj Tc (zero h) tie
  rw [one] at W
  simp only [bitCount,ite_true] at W
  apply generalRank_weight_lt
  change totalWeight X+1=totalWeight T at W
  omega

def RemainingPure (P : Spec l d) (m : ℕ) : Prop :=
  ∀ T : Mask (Pos l d m), CoreOnly T →
    (∀ x : L l, T (.long x)=false) →
    1<totalWeight T →
    (∀ j : S d, ¬(T (.short j)=true ∧ T (.short (turn j (q l d)))=true)) →
    Hit P m T ∨ ∃ X : Mask (Pos l d m), CoreOnly X ∧ (∃ h : L l, X (.long h)=false) ∧
      BackStep P T X ∧ GeneralRank X<GeneralRank T

theorem reach_complete_from_remaining_pure {l d : ℕ} (hl : 0<l) (m : ℕ)
    (hd : 3*q l d≤d+1) (odd : Odd ((d+1)/q l d))
    (pure : RemainingPure (standardSpec l d hl) m) : ReachComplete (standardSpec l d hl) m := by
  classical
  let P := standardSpec l d hl
  have main (n : Nat) : ∀ T : Mask (Pos l d m), GeneralRank T=n →
      CoreOnly T → (∃ x : L l, T (.long x)=false) → Hit P m T := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro T r Tc hole
      by_cases s : totalWeight T≤1
      · exact weight_at_most_one_hit P m hd T Tc s
      have desc : Hit P m T ∨ ∃ X : Mask (Pos l d m), CoreOnly X ∧ (∃ x : L l, X (.long x)=false) ∧
          BackStep P T X ∧ GeneralRank X<GeneralRank T := by
        by_cases Hlong : ∃ x : L l, T (.long x)=true
        · exact Or.inr (standard_mixed_long_descent hl hd odd T Tc Hlong hole)
        · have Z (u : L l) : T (.long u)=false :=
            Bool.eq_false_of_not_eq_true (fun E => Hlong ⟨u,E⟩)
          by_cases S : ∃ j : S d, T (.short j)=true ∧ T (.short (turn j (q l d)))=true
          · obtain ⟨j,H,K⟩ := S
            exact Or.inr (standard_pure_pair_descent hl hd T Tc Z j H K)
          · exact pure T Tc Z (Nat.lt_of_not_ge s) (fun j E => S ⟨j,E⟩)
      rcases desc with H|⟨X,Xc,Xh,back,rank⟩
      · exact H
      · exact back.hit P (ih (GeneralRank X) (r ▸ rank) X rfl Xc Xh)
  intro T Tc G
  exact main (GeneralRank T) T rfl Tc ((standard_good_iff hl _).1 G)

end ReversalFormal.GeneralGates
