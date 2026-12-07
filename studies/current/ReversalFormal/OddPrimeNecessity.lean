import ReversalFormal.EvenPhaseColor
import Mathlib.Data.Nat.Factorization.Basic

namespace ReversalFormal.ExitObstructions

private theorem odd_prime_power_from_reduced_period {b L d q : ℕ}
    (b0 : b≠0) (L0 : L≠0) (d0 : d≠0) (D : d=b/b.gcd L)
    (hq : q.Prime) (q2 : q≠2) (hd : q∣d) :
    ∃ t : ℕ, 1≤t ∧ q^t≤b ∧ ¬q^t∣L := by
  have pos : 1≤d.factorization q :=
    (hq.pow_dvd_iff_le_factorization d0).1 (by simpa using hd)
  have eq : d.factorization q=b.factorization q-min (b.factorization q) (L.factorization q) := by
    rw [D,Nat.factorization_div (Nat.gcd_dvd_left _ _),Nat.factorization_gcd b0 L0]
    rfl
  have ineq : L.factorization q<b.factorization q := by omega
  let t := L.factorization q+1
  have Dv : q^t∣b := (hq.pow_dvd_iff_le_factorization b0).2 (by omega)
  refine ⟨t,by omega,Nat.le_of_dvd (Nat.pos_of_ne_zero b0) Dv,?_⟩
  exact fun h => (Nat.not_succ_le_self _) ((hq.pow_dvd_iff_le_factorization L0).1 h)

section DFA
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)

theorem exact_deficit_odd_prime_power (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hne : x≠y) (hx : x∉PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h)
    (hl : 3≤Nat.card (PairOrbits.Points p h))
    (M : F.deficit D=2^Nat.card (Outside p h)) :
    ∃ q t : ℕ, q.Prime ∧ q≠2 ∧ 1≤t ∧ q^t≤Nat.card (Outside p h) ∧
      ¬q^t∣cyclePeriod p h := by
  classical
  let L := cyclePeriod p h
  let f := p^L
  have hyf : y∈PairOrbits.Points f x := merge_same_short_phase D F a p hp h x y he hm hx hy hl M
  obtain ⟨e,E⟩ := hyf
  change (f^e) x=y at E
  let g := f^e
  have gn : g x≠x := fun J => hne (J.symm.trans E)
  have gf : Commute g f := Commute.zpow_left (Commute.refl f) e
  have odd : ¬Even (cyclePeriod g x) := by
    intro ev
    obtain ⟨C,T⟩ := even_phase_toggle g
    obtain ⟨j,J⟩ := every_coloring_has_merge_phase D F a p hp h x y he hm hx hy hl M C
    change C ((p^((L:ℤ)*j)) x)=C ((p^((L:ℤ)*j)) y) at J
    rw [zpow_mul,zpow_natCast] at J
    change C ((f^j) x)=C ((f^j) y) at J
    have com : g ((f^j) x)=(f^j) (g x) :=
      congrArg (fun z : Equiv.Perm (F.CoreState D) => z x) ((gf.zpow_right j).eq)
    have per : cyclePeriod g ((f^j) x)=cyclePeriod g x := phase_period_eq_of_commute g f x j gf
    have nx := T ((f^j) x) (per.symm ▸ ev)
    rw [com,show g x=y from E] at nx
    exact nx J.symm
  have per1 : cyclePeriod g x≠1 := by
    intro H
    have A := (fixed_phase_iff_dvd g x 1).2 (by rw [H]; simp)
    exact gn (by simpa using A)
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd per1
  have q2 : q≠2 := fun j => odd (even_iff_two_dvd.2 (j ▸ qd))
  let d := cyclePeriod f x
  let b := cyclePeriod p x
  have dD : cyclePeriod g x∣d := by
    have fix : (f^(d:ℤ)) x=x := (fixed_phase_iff_dvd f x _).2 (dvd_refl _)
    have F : (g^(d:ℤ)) x=x := by
      change ((f^e)^(d:ℤ)) x=x
      rw [←zpow_mul,mul_comm,zpow_mul]
      exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self fix e
    exact_mod_cast (fixed_phase_iff_dvd g x _).1 F
  have dEq : d=b/b.gcd L := by
    have J := @Function.minimalPeriod_iterate_eq_div_gcd (F.CoreState D) p x L
      (cycle_period_pos p h).ne'
    rw [Equiv.Perm.iterate_eq_pow] at J
    exact J
  have d0 : d≠0 := (cycle_period_pos f x).ne'
  have b0 : b≠0 := (cycle_period_pos p x).ne'
  have L0 : L≠0 := (cycle_period_pos p h).ne'
  have bound : b≤Nat.card (Outside p h) := by
    let into (z : PairOrbits.Points p x) : Outside p h := ⟨z.val,by
      obtain ⟨j,J⟩ := z.prop
      change (p^j) x=z.val at J
      rw [←J]
      exact fun H => hx ((PairOrbits.points_shift_iff p h x j).1 H)⟩
    have I : Function.Injective into := fun u v E => Subtype.ext (congrArg (fun z : Outside p h => z.val) E)
    rw [show b=Nat.card (PairOrbits.Points p x) from PairOrbits.point_period_card p x]
    exact Nat.card_le_card_of_injective into I
  obtain ⟨t,t0,tb,tL⟩ := odd_prime_power_from_reduced_period b0 L0 d0 dEq hq q2 (qd.trans dD)
  exact ⟨q,t,hq,q2,t0,tb.trans bound,tL⟩

end DFA
end ReversalFormal.ExitObstructions

namespace ReversalFormal

/-- The necessary direction of the whole k+11 upper-band spectrum is stated
directly in terms of the two languages' minimal state counts. -/
theorem upper_band_odd_prime_necessary {Q : Type} [Fintype Q]
    (D : DFA Q) (acc : accessible D) (sep : separation D)
    (pf : prefixFree (accepts D)) (ne : ∃ w, accepts D w=true)
    (k M : ℕ) (hk : 17≤k) (n : k+2=Nat.card (Residuals (accepts D)))
    (m : Nat.card (Residuals (reverseLang (accepts D)))+M=1+2^k)
    (budget : M≤k+11) :
    ∃ r q t : ℕ, M=2^r ∧ q.Prime ∧ q≠2 ∧ 1≤t ∧ q^t≤r ∧ ¬q^t∣(k-r) := by
  classical
  let F := prefixNormalForm D acc sep pf ne
  let e := originalEquiv D acc sep
  have hD := Nat.card_congr (Equiv.mk e.toFun e.invFun e.left_inv e.right_inv)
  have c := F.card_core D
  have u := F.residual_add_deficit D acc
  have core : Nat.card (F.CoreState D)=k := by omega
  have EQ : F.deficit D=M := by
    have p : Nat.card Q-2=k := by omega
    rw [p] at u
    omega
  have k0 : 17≤Nat.card (F.CoreState D) := by omega
  have hd : F.deficit D≤Nat.card (F.CoreState D)+11 := by omega
  obtain ⟨a,p,h,x,y,hp,_,he,hn,hm,_,_,hl,_⟩ :=
    ExitObstructions.top_band_structure D F acc k0 hd
  obtain ⟨hx,hy⟩ := ExitObstructions.all_mergers_outside D F a p hp h x y he hn hm k0 hd
  obtain ⟨_,E⟩ := ExitObstructions.deficit_exact_power_of_two D F a p hp h x y he hn hm hl k0 hd
  obtain ⟨q,t,qp,q2,t1,b,bn⟩ := ExitObstructions.exact_deficit_odd_prime_power D F a p hp h x y
    he hm hn hx hy (by omega) E
  let r := Nat.card (ExitObstructions.Outside p h)
  have A := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
  rw [Nat.card_sum] at A
  change Nat.card (PairOrbits.Points p h)+r=Nat.card (F.CoreState D) at A
  have L := PairOrbits.point_period_card p h
  have R : cyclePeriod p h=k-r := by omega
  refine ⟨r,q,t,EQ.symm.trans E,qp,q2,t1,b,?_⟩
  rwa [R] at bn

end ReversalFormal
