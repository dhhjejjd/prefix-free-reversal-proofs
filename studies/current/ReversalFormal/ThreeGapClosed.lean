import ReversalFormal.TwoFreeLong

namespace ReversalFormal.ExitObstructions
open ReversalFormal.TopBand
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)

private theorem two_sites_orbit_large {l w p : ℕ} (hl : 13≤l)
    (edge : w=2 ∨ l=w+2) (P : RepeatedWeight l w p) : 7≤p := by
  obtain ⟨c,i,_,hi,hp,eq,ew⟩ := P
  have a : c≤w := by
    have oi : 1 ≤ i := by omega
    have K := Nat.mul_le_mul_left c oi
    rw [Nat.mul_one,←ew] at K
    exact K
  have b : w+c≤l := by
    have ip : i+1≤p := by omega
    have K := Nat.mul_le_mul_left c ip
    rw [Nat.mul_add,Nat.mul_one,←ew,←eq] at K
    exact K
  have c2 : c≤2 := by omega
  have t := Nat.mul_le_mul_right p c2
  rw [←eq] at t
  omega

/-- The r = 3 branch is closed through the entire top band. -/
theorem three_outside_deficit_exact (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hn : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hl : 13≤Nat.card (PairOrbits.Points p h)) (hr : Nat.card (Outside p h)=3)
    (hk : 17≤Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11) :
    F.deficit D=8 := by
  classical
  let L := Nat.card (PairOrbits.Points p h)
  have Lc : cyclePeriod p h=L := PairOrbits.point_period_card p h
  have card := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
  rw [Nat.card_sum] at card
  change L+Nat.card (Outside p h)=_ at card
  rw [hr] at card
  have bd : F.deficit D≤L+14 := by omega
  have hL : 13≤L := hl
  have base := full_cycle_budget D F a p hp h he (by omega)
  change 2^Nat.card (Outside p h)≤F.deficit D at base
  rw [hr,show 2^3=8 by decide] at base
  by_contra N
  have extra : 2^Nat.card (Outside p h)<F.deficit D := by
    rw [hr,show 2^3=8 by decide]
    omega
  obtain ⟨hx,hy⟩ := all_mergers_outside D F a p hp h x y he hn hm hk hd
  have only := three_only_collision D F a p hp h x y he hn hm hl hk hd hr
  have two := unique_collision_unread_two D F (!a) h x y he hn hm only
  obtain ⟨cop,period⟩ := three_short_periods D F a p hp h x y he hn hm hx hy hl hd hr
  obtain ⟨z,zL,zn⟩ := three_not_all_long_read D F a p hp h x y he hn hm hl hr hk hd
  obtain ⟨X,Xm,Xh⟩ := deficit_gt_full_missing_hole D F a p hp h he (by omega) extra
  obtain ⟨j,H,tie⟩ := three_align_gate D F p h x y hx hy hn hr cop period X Xh
  let Y : Mask (F.CoreState D) := fun w => X ((p^j) w)
  have Ym := (coreMissing_pow_iff D F a p hp j X).2 Xm
  have fibers (u v : F.CoreState D) (E : D.step u.val (!a)=D.step v.val (!a)) : Y u=Y v := by
    by_cases J : u=v
    · rw [J]
    · rcases only u v J E with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact tie
      · exact tie.symm
  obtain ⟨P,EP,_⟩ := (gate_predecessor_iff D F (!a) Y Y).2
    ⟨fun w hw => by rw [he,Finset.mem_singleton] at hw; subst w; exact H,fibers⟩
  have noShort := no_short_unread_of_compatible_missing D F a p hp h he hl hr cop period hd Y P Ym EP ⟨z,zL⟩ zn
  obtain ⟨A,B,C,EA,EB,EC,wB,wC,ab,bc⟩ := three_consecutive_predecessors D F a p h Y P EP two noShort
  have Am := missing_gate_predecessor D F (!a) Y A Ym EA
  have Bm := missing_gate_predecessor D F (!a) Y B Ym EB
  have Cm := missing_gate_predecessor D F (!a) Y C Ym EC
  let w := longWeight D F p h
  let c (W : Mask (F.CoreState D)) := Nat.card (longShiftMasks D F p h W)
  change w B=w A+1 at wB
  change w C=w A+2 at wC
  have distinct_full (U V : Mask (F.CoreState D)) (Um : ¬F.CoreHit D U) (Vm : ¬F.CoreHit D V)
      (Ufull : L≤c U) (Vfull : L≤c V) (ne : w U≠w V) : False := by
    have Up := longWeight_lt_of_hole D F p h U (long_full_size_has_hole D F p h U (by omega) Ufull)
    have Vp := longWeight_lt_of_hole D F p h V (long_full_size_has_hole D F p h V (by omega) Vfull)
    have K := long_two_budget D F a p hp h he (by omega) U V Um Vm Up Vp ne
    change c U+c V+2^Nat.card (Outside p h)≤_ at K
    rw [hr,show 2^3=8 by decide] at K
    omega
  have bf : L≤c B := by
    rcases ab with af|bf
    · rcases bc with bf|cf
      · exact (distinct_full A B Am Bm af bf (by omega)).elim
      · exact (distinct_full A C Am Cm af cf (by omega)).elim
    · exact bf
  have Bw : w B<cyclePeriod p h :=
    longWeight_lt_of_hole D F p h B (long_full_size_has_hole D F p h B (by omega) bf)
  have Cw : w C≤cyclePeriod p h := longWeight_le D F p h C
  have Aw : w A<cyclePeriod p h := by omega
  have twoEdge (U : Mask (F.CoreState D)) (Um : ¬F.CoreHit D U)
      (U0 : 0<w U) (Uf : w U<cyclePeriod p h)
      (edge : w U=2 ∨ L=w U+2) (ne : w U≠w B) : False := by
    have rep := long_shift_repeated_weight D F p h U U0 Uf
    have R : RepeatedWeight L (w U) (c U) := Eq.mp (congrArg (fun l => RepeatedWeight l (w U) (c U)) Lc) rep
    have orb : 7≤c U := two_sites_orbit_large hL edge R
    have K := long_two_budget D F a p hp h he (by omega) U B Um Bm Uf Bw ne
    change c U+c B+2^Nat.card (Outside p h)≤_ at K
    rw [hr,show 2^3=8 by decide] at K
    omega
  by_cases Az : w A=0
  · exact twoEdge C Cm (by omega) (by omega) (Or.inl (by omega)) (by omega)
  by_cases CF : w C=cyclePeriod p h
  · exact twoEdge A Am (by omega) Aw (Or.inr (by omega)) (by omega)
  have Ct : w C<cyclePeriod p h := by omega
  have ARep := long_shift_repeated_weight D F p h A (by change 0<w A; omega) Aw
  have CRep := long_shift_repeated_weight D F p h C (by change 0<w C; omega) Ct
  have Ar : RepeatedWeight L (w A) (c A) := Eq.mp (congrArg (fun l => RepeatedWeight l (w A) (c A)) Lc) ARep
  have Cr : RepeatedWeight L (w C) (c C) := Eq.mp (congrArg (fun l => RepeatedWeight l (w C) (c C)) Lc) CRep
  have nc : ¬3∣L := Lc ▸ (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 cop.symm
  have ac : 7≤c A+c C :=
    close_weights_orbit_budget L (w A) (w C) (c A) (c C) hL nc (by omega)
      ⟨by omega,by omega⟩ Ar Cr
  have K := long_three_budget D F a p hp h he (by omega) A B C Am Bm Cm Aw Bw Ct
    (by change w A≠w B; omega) (by change w A≠w C; omega) (by change w B≠w C; omega)
  change c A+c B+c C+2^Nat.card (Outside p h)≤_ at K
  rw [hr,show 2^3=8 by decide] at K
  omega


/-- The global top band now has a verified gap between the first and
second possible powers of two; no shape of the input DFA is assumed. -/
theorem top_band_eight_or_sixteen (acc : accessible D)
    (hk : 17≤Nat.card (F.CoreState D)) (hd : F.deficit D≤Nat.card (F.CoreState D)+11) :
    F.deficit D=8 ∨ 16≤F.deficit D := by
  classical
  obtain ⟨a,p,h,x,y,hp,_,he,hn,hm,_,_,hl,B⟩ := top_band_structure D F acc hk hd
  let r := Nat.card (Outside p h)
  have r3 : 3≤r := by
    obtain ⟨hx,hy⟩ := all_mergers_outside D F a p hp h x y he hn hm hk hd
    let f : Bool → Outside p h := fun b => if b then ⟨x,hx⟩ else ⟨y,hy⟩
    have fi : Function.Injective f := by
      intro b c J
      have E := congrArg Subtype.val J
      cases b <;> cases c <;> simp [f,hn,Ne.symm hn] at E ⊢
    have small : 2≤r := by simpa [r] using Nat.card_le_card_of_injective f fi
    by_contra! t
    have K : Nat.card (Outside p h)=2 := by omega
    have b := two_outside_deficit D F a p hp h x y he hn hm hx hy (by omega) K
    have E := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
    rw [Nat.card_sum] at E
    change Nat.card (PairOrbits.Points p h)+Nat.card (Outside p h)=_ at E
    rw [K] at E
    omega
  by_cases R : r=3
  · exact Or.inl (three_outside_deficit_exact D F a p hp h x y he hn hm hl R hk hd)
  · exact Or.inr ((Nat.pow_le_pow_right (by decide : 0<2) (show 4≤r by omega)).trans B)

end ReversalFormal.ExitObstructions

namespace ReversalFormal

/-- For minimal original size n≥19, the reversal is either exactly eight
below the universal bound, or at least sixteen below it. -/
theorem reversal_eight_or_sixteen {Q : Type} [Fintype Q]
    (D : DFA Q) (acc : accessible D) (sep : separation D)
    (pf : prefixFree (accepts D)) (ne : ∃ w, accepts D w=true)
    (hn : 19≤Nat.card (Residuals (accepts D))) :
    let n := Nat.card (Residuals (accepts D))
    let r := Nat.card (Residuals (reverseLang (accepts D)))
    r+8=1+2^(n-2) ∨ r+16≤1+2^(n-2) := by
  dsimp only
  let F := prefixNormalForm D acc sep pf ne
  let e := originalEquiv D acc sep
  have hD := Nat.card_congr (Equiv.mk e.toFun e.invFun e.left_inv e.right_inv)
  rw [←hD] at hn ⊢
  have hc := F.card_core D
  have hr := F.residual_add_deficit D acc
  have hk : 17≤Nat.card (F.CoreState D) := by omega
  by_cases H : 16≤F.deficit D
  · exact Or.inr (by omega)
  have H' : F.deficit D≤Nat.card (F.CoreState D)+11 := by omega
  rcases ExitObstructions.top_band_eight_or_sixteen D F acc hk H' with E|E
  · exact Or.inl (by omega)
  · exact (H E).elim

end ReversalFormal
