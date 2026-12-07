import ReversalFormal.OddCarrierFinish

namespace ReversalFormal
open ReversalFormal.GeneralGates
open ReversalFormal.ExitObstructions

/-- The canonical witness satisfies the complete arithmetic sufficiency
direction, with an exact count of the two minimal automata. -/
theorem upper_band_odd_prime_sufficient (k r p t : ℕ) (hk : 17≤k)
    (hb : 2^r≤k+11) (prime : p.Prime) (oddp : p≠2)
    (tpos : 1≤t) (small : p^t≤r) (fail : ¬p^t∣(k-r)) :
    RealizesDeficit (k+2) (2^r) := by
  obtain ⟨l,d,m,hl,el,ed,em,hd,wide,odd⟩ :=
    arithmetic_witness_parameters k r p t hk hb prime oddp tpos small fail
  by_cases D : d+1=3
  · have r3 : 3≤r := by omega
    have cop : ¬3∣k-r := by
      intro H
      apply fail
      rw [←ed,D]
      exact H
    exact top_band_three_sufficient k r hk r3 hb cop
  have tau1 : tau d=1 := by simp [tau,D]
  let P := standardSpec l d hl
  have enough : ReachComplete P m :=
    reach_complete_from_remaining_pure hl m hd odd
      (odd_remaining_pure hl hd wide odd tau1 m)
  refine ⟨Pos l d m,inferInstance,machine P m,source_accessible P m hd,source_separated P m hd,
    isPrefixFree P m,?_,?_⟩
  · have C := source_card P m hd
    omega
  · have C := standard_reverse_count_of_complete hl m hd enough
    have sum : (l+1)+(d+1)+m=k := by omega
    rw [em,sum] at C
    exact C

/-- Full exact top-band classification, not just a bound or an abstract
reachable-mask statement. M is an actual deficit of a binary prefix-free
language with k+2 minimal states iff the arithmetic certificate exists. -/
theorem upper_band_classification (k M : ℕ) (hk : 17≤k) (budget : M≤k+11) :
    RealizesDeficit (k+2) M ↔
      ∃ r p t : ℕ, M=2^r ∧ p.Prime ∧ p≠2 ∧ 1≤t ∧ p^t≤r ∧ ¬p^t∣(k-r) := by
  constructor
  · rintro ⟨A,inst,D,acc,sep,pf,n,m⟩
    letI : Fintype A := inst
    have ne : ∃ w, accepts D w=true := by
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
    have m' : Nat.card (Residuals (reverseLang (accepts D)))+M=1+2^k := by
      rwa [show k+2-2=k by omega] at m
    exact upper_band_odd_prime_necessary D acc sep pf ne k M hk n.symm m' budget
  · rintro ⟨r,p,t,rfl,P,P₂,T,S,F⟩
    exact upper_band_odd_prime_sufficient k r p t hk budget P P₂ T S F


/-- A larger prime can supply the certificate when three cannot. -/
theorem deficit_32_at_34 : RealizesDeficit 34 32 :=
  (upper_band_classification 32 32 (by decide) (by decide)).2
    ⟨5,5,1,by decide,by decide,by decide,by decide,by decide,by decide⟩

/-- A proper prime power is genuinely needed: all odd primes at most nine
divide 840, but nine does not. -/
theorem deficit_512_at_851 : RealizesDeficit 851 512 :=
  (upper_band_classification 849 512 (by decide) (by decide)).2
    ⟨9,3,2,by decide,by decide,by decide,by decide,by decide,by decide⟩

end ReversalFormal
