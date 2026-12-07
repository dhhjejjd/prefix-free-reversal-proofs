import ReversalFormal.OneFlipFull

namespace ReversalFormal.ExitObstructions

private theorem fin_three_matching_phase :
    ∀ q : Equiv.Perm (Fin 3), (∀ i, q i≠i) → ∀ x y, x≠y →
      ∀ B : Fin 3 → Bool, ∃ j : Fin 3, B ((q^j.val) x)=B ((q^j.val) y) := by decide

section DFA
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

theorem deficit_gt_full_missing_hole (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 2≤Nat.card (PairOrbits.Points p h))
    (extra : 2^Nat.card (Outside p h)<F.deficit D) :
    ∃ X : Mask (F.CoreState D), (¬F.CoreHit D X) ∧
      ∃ z : PairOrbits.Points p h, X z.val=false := by
  classical
  let R := Outside p h
  let f : Mask R → F.Missing D := fun W =>
    ⟨fillCycle D F p h W,all_full_cycle_absent D F a p hp h he hl W⟩
  have fi : Function.Injective f := fun x y E =>
    fillCycle_injective D F p h (congrArg Subtype.val E)
  by_contra! H
  have full (X : F.Missing D) (z : PairOrbits.Points p h) : X.val z.val=true := by
    have n := H X.val X.prop z
    cases E : X.val z.val <;> simp_all
  have fs : Function.Surjective f := by
    intro X
    let W (z : R) := X.val z.val
    refine ⟨W,Subtype.ext ?_⟩
    funext z
    by_cases zL : z∈PairOrbits.Points p h
    · change fillCycle D F p h W z=X.val z
      simp [fillCycle,zL,full X ⟨z,zL⟩]
    · change fillCycle D F p h W z=X.val z
      simp [fillCycle,zL,W]
  letI : Fintype R := Fintype.ofFinite _
  have C := Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)
  rw [Nat.card_fun] at C
  have C' : 2^Nat.card R=F.deficit D := by simpa [PrefixNormalForm.deficit] using C
  exact (Nat.ne_of_lt extra) C'

theorem three_align_gate (p : Equiv.Perm (F.CoreState D)) (h x y : F.CoreState D)
    (hx : x∉PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h) (hn : x≠y)
    (hr : Nat.card (Outside p h)=3) (cop : (cyclePeriod p h).Coprime 3)
    (per : ∀ z : Outside p h, cyclePeriod p z.val=3)
    (X : Mask (F.CoreState D)) (hole : ∃ z : PairOrbits.Points p h, X z.val=false) :
    ∃ j : ℕ, X ((p^j) h)=false ∧ X ((p^j) x)=X ((p^j) y) := by
  classical
  let L := cyclePeriod p h
  let R := Outside p h
  let e : R ≃ Fin 3 := Finite.equivFinOfCardEq hr
  let r := outsidePerm p h
  let q := e.permCongrHom (r^L)
  obtain ⟨z,hZ⟩ := hole
  obtain ⟨i,I⟩ := z.prop
  change (p^i) h=z.val at I
  obtain ⟨n,N⟩ := perm_pow_rep_zpow p i
  have hBase : X ((p^n) h)=false := by rw [N,I,hZ]
  have hFix : (p^L) h=h := by
    rw [←zpow_natCast]
    exact (fixed_phase_iff_dvd p h (L:ℤ)).2 (dvd_refl _)
  have qNo (i : Fin 3) : q i≠i := by
    intro J
    let v := e.symm i
    have E : (r^L) v=v := e.injective (J.trans (e.apply_symm_apply i).symm)
    have V : (p^L) v.val=v.val := (outsidePerm_pow_val p h L v).symm.trans (congrArg Subtype.val E)
    have d := (fixed_phase_iff_dvd p v.val (L:ℤ)).1 (by simpa using V)
    rw [per v] at d
    have k : 3∣L := by exact_mod_cast d
    exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).1 cop.symm) k
  let B (u : Fin 3) := X ((p^n) (e.symm u).val)
  have Nxy : e ⟨x,hx⟩≠e ⟨y,hy⟩ := fun E => hn (congrArg Subtype.val (e.injective E))
  obtain ⟨j,J⟩ := fin_three_matching_phase q qNo _ _ Nxy B
  have move (u : R) : B ((q^j.val) (e u))=X ((p^(n+L*j.val)) u.val) := by
    change B ((e.permCongrHom (r^L)^j.val) (e u))=_
    rw [←map_pow,←pow_mul]
    change X ((p^n) (e.symm (e ((r^(L*j.val)) (e.symm (e u))))).val)=_
    rw [e.symm_apply_apply,e.symm_apply_apply,outsidePerm_pow_val,pow_add]
    rfl
  refine ⟨n+L*j.val,?_,?_⟩
  · have fix : ((p^L)^j.val) h=h := Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hFix _
    rw [pow_add,pow_mul]
    change X ((p^n) (((p^L)^j.val) h))=false
    rw [fix,hBase]
  · exact (move ⟨x,hx⟩).symm.trans (J.trans (move ⟨y,hy⟩))

/-- With three outside states, any deficit beyond the eight forced masks
produces a missing mask with all L long shifts. -/
theorem three_extra_full_period (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hn : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hl : 13≤Nat.card (PairOrbits.Points p h)) (hr : Nat.card (Outside p h)=3)
    (hk : 17≤Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    (extra : 8<F.deficit D) :
    ∃ X : Mask (F.CoreState D), (¬F.CoreHit D X) ∧
      (∃ z : PairOrbits.Points p h, X z.val=false) ∧
      Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h X) := by
  classical
  obtain ⟨hx,hy⟩ := all_mergers_outside D F a p hp h x y he hn hm hk hd
  have only := three_only_collision D F a p hp h x y he hn hm hl hk hd hr
  obtain ⟨cop,per⟩ := three_short_periods D F a p hp h x y he hn hm hx hy hl hd hr
  obtain ⟨q,qL,qn⟩ := three_not_all_long_read D F a p hp h x y he hn hm hl hr hk hd
  obtain ⟨X,miss,hole⟩ := deficit_gt_full_missing_hole D F a p hp h he (by omega)
    (by rw [hr]; exact extra)
  obtain ⟨j,H,eq⟩ := three_align_gate D F p h x y hx hy hn hr cop per X hole
  let Y : Mask (F.CoreState D) := fun z => X ((p^j) z)
  have Ym := (coreMissing_pow_iff D F a p hp j X).2 miss
  have cond (u v : F.CoreState D) (E : D.step u.val (!a)=D.step v.val (!a)) : Y u=Y v := by
    by_cases J : u=v
    · rw [J]
    · rcases only u v J E with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact eq
      · exact eq.symm
  obtain ⟨P,EP,_⟩ := (gate_predecessor_iff D F (!a) Y Y).2
    ⟨fun z hz => by rw [he,Finset.mem_singleton] at hz; subst z; exact H,cond⟩
  obtain ⟨W,Wm,WP⟩ := gate_missing_full_long D F a p h Y P Ym EP ⟨q,qL⟩ qn
  refine ⟨W,Wm,?_,WP⟩
  by_contra! noHole
  have full (z : PairOrbits.Points p h) : W z.val=true := by
    have N := noHole z
    cases E : W z.val <;> simp_all
  have H : Subsingleton (longShiftMasks D F p h W) := by
    constructor
    intro U V
    apply Subtype.ext
    obtain ⟨i,I⟩ := U.prop
    obtain ⟨j,J⟩ := V.prop
    change (fun z : PairOrbits.Points p h => W ((p^i) z.val))=U.val at I
    change (fun z : PairOrbits.Points p h => W ((p^j) z.val))=V.val at J
    rw [←I,←J]
    funext z
    have inL (n : ℕ) : (p^n) z.val∈PairOrbits.Points p h := by
      rw [←zpow_natCast]
      exact (PairOrbits.points_shift_iff p h z.val _).2 z.prop
    exact (full ⟨_,inL i⟩).trans (full ⟨_,inL j⟩).symm
  have inj : Function.Injective (fun _ : longShiftMasks D F p h W => ()) := fun x y _ => H.elim x y
  have small : Nat.card (longShiftMasks D F p h W)≤1 := by
    simpa using Nat.card_le_card_of_injective _ inj
  omega


theorem three_first_deficit_gap (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hn : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hl : 13≤Nat.card (PairOrbits.Points p h)) (hr : Nat.card (Outside p h)=3)
    (hk : 17≤Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11) (extra : 8<F.deficit D) :
    Nat.card (F.CoreState D)+5≤F.deficit D := by
  classical
  obtain ⟨hx,hy⟩ := all_mergers_outside D F a p hp h x y he hn hm hk hd
  obtain ⟨cop,per⟩ := three_short_periods D F a p hp h x y he hn hm hx hy hl hd hr
  obtain ⟨W,Wm,Wz,WP⟩ := three_extra_full_period D F a p hp h x y he hn hm hl hr hk hd extra
  have prod := missing_short_long_product D F a p hp h he (by omega) cop per W Wm Wz
  have nonempty : Nonempty (shortShiftMasks D F p h W) :=
    ⟨⟨fun z => W ((p^(0:ℕ)) z.val),⟨0,rfl⟩⟩⟩
  have n : 1≤Nat.card (shortShiftMasks D F p h W) := Finite.card_pos_iff.mpr nonempty
  have B := Nat.mul_le_mul WP n
  rw [Nat.mul_one] at B
  have C := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
  rw [Nat.card_sum] at C
  change Nat.card (PairOrbits.Points p h)+Nat.card (Outside p h)=_ at C
  rw [hr] at C prod
  omega

end DFA
end ReversalFormal.ExitObstructions
