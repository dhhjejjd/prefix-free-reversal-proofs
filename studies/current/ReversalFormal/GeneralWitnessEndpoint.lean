import ReversalFormal.GeneralReachReduction

namespace ReversalFormal.GeneralGates
open ReversalFormal
open ReversalFormal.CoprimeThree (Region)
open ReversalFormal.TopBand (witness_budget_eleven)

theorem standard_goodLong_card {l d : ℕ} (hl : 0<l) :
    Nat.card (GoodLong (standardSpec l d hl))=2^(l+1)-1 := by
  classical
  let A := L l→Bool
  let F : A := fun _ => true
  let NonFull := {X : A // X≠F}
  let Full := {X : A // X=F}
  have I (X : A) : Good (standardSpec l d hl) (fun x => X x=false) ↔ X≠F := by
    rw [standard_good_iff hl (fun x : CoprimeThree.Long l => X x=false)]
    constructor
    · rintro ⟨z,H⟩ E
      change X z=false at H
      rw [E] at H
      contradiction
    · intro E
      by_contra! H
      apply E
      funext z
      change X z=true
      exact Bool.eq_true_of_not_eq_false (H z)
  let e : GoodLong (standardSpec l d hl) ≃ NonFull :=
    ⟨fun x => ⟨x.val,(I x.val).1 x.prop⟩,fun x => ⟨x.val,(I x.val).2 x.prop⟩,
      fun _ => rfl,fun _ => rfl⟩
  have plus := Nat.card_congr (Equiv.sumCompl (fun X : A => X=F))
  rw [Nat.card_sum] at plus
  change Nat.card Full+Nat.card NonFull=Nat.card A at plus
  have one : Nat.card Full=1 := by
    let iso : Full ≃ Unit := ⟨fun _ => (),fun _ => ⟨F,rfl⟩,
      fun X => Subtype.ext X.prop.symm,fun _ => rfl⟩
    simpa using Nat.card_congr iso
  have cnt : Nat.card A=2^(l+1) := by
    dsimp [A]
    simp [Nat.card_fun]
  rw [Nat.card_congr e]
  omega

theorem standard_reverse_count_of_complete {l d : ℕ} (hl : 0<l) (m : ℕ)
    (hd : 3*q l d≤d+1)
    (complete : ReachComplete (standardSpec l d hl) m) :
    Nat.card (Residuals (reverseLang (accepts (machine (standardSpec l d hl) m))))+
      2^((d+1)+m)=1+2^((l+1)+(d+1)+m) := by
  rw [reverse_card_of_complete _ _ hd complete,standard_goodLong_card hl,
    Nat.sub_mul,Nat.one_mul,←Nat.pow_add]
  have b : 2^((d+1)+m)≤2^((l+1)+(d+1)+m) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [show (l+1)+(d+1+m)=(l+1)+(d+1)+m by omega]
  omega

/-- Convert the arithmetic certificate into legal parameters for the
canonical witness. The only remaining proof obligation is reachability of
sparse masks with no long-circle ones. -/
theorem arithmetic_witness_parameters (k r p t : ℕ) (hk : 17≤k)
    (hb : 2^r≤k+11) (prime : p.Prime) (oddp : p≠2)
    (tpos : 1≤t) (small : p^t≤r) (fail : ¬p^t∣(k-r)) :
    ∃ l d m : ℕ, 0<l ∧ l+1=k-r ∧ d+1=p^t ∧ (d+1)+m=r ∧
      3*q l d≤d+1 ∧ 3*q l d≤l+1 ∧ Odd ((d+1)/q l d) := by
  have big := witness_budget_eleven k r hk hb
  have r3 : 3≤r := by
    have pp : 3≤p := by have hp := prime.two_le; omega
    have ll := Nat.pow_le_pow_right prime.pos tpos
    rw [pow_one] at ll
    omega
  let l := k-r-1
  let d := p^t-1
  let m := r-p^t
  have el : l+1=k-r := by omega
  have ed : d+1=p^t := by have x := pow_pos prime.pos t; omega
  have em : (d+1)+m=r := by omega
  let a := q l d
  have ap : 0<a := Nat.gcd_pos_of_pos_left _ (by omega)
  have ad : a∣d+1 := Nat.gcd_dvd_right _ _
  have aL : a∣l+1 := Nat.gcd_dvd_left _ _
  have prod : ((d+1)/a)*a=d+1 := Nat.div_mul_cancel ad
  have oddD : Odd (d+1) := ed.symm ▸ (prime.odd_of_ne_two oddp).pow
  have oddQ : Odd ((d+1)/a) := by
    rw [←prod] at oddD
    exact (Nat.odd_mul.1 oddD).1
  have not1 : (d+1)/a≠1 := by
    intro E
    rw [E,Nat.one_mul] at prod
    exact fail (by rw [←el,←ed,←prod]; exact aL)
  obtain ⟨u,eu⟩ := (show Odd ((d+1)/a) from oddQ)
  have Q3 : 3≤(d+1)/a := by omega
  have H := Nat.mul_le_mul_right a Q3
  rw [prod] at H
  have Lbig : 3*r≤l+1 := by omega
  refine ⟨l,d,m,by omega,el,ed,em,H,?_,oddQ⟩
  change 3*a≤l+1
  exact H.trans (by omega)

end ReversalFormal.GeneralGates
