import ReversalFormal.CircularSharp

namespace ReversalFormal.ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

/-- Two outside states permit two different missing masks for every hole:
the outside bits are complementary, and stay unequal under rotation. -/
theorem two_outside_deficit (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hne : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x∉PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h)
    (hl : 3≤Nat.card (PairOrbits.Points p h))
    (hr : Nat.card {z // z∉PairOrbits.Points p h}=2) :
    2*Nat.card (PairOrbits.Points p h) ≤ F.deficit D := by
  classical
  let L := PairOrbits.Points p h
  let R := {z // z∉L}
  let e : R ≃ Fin 2 := Finite.equivFinOfCardEq hr
  let color (b : Bool) (r : R) := if e r=0 then b else !b
  have diff (b : Bool) (u v : R) (ne : u≠v) : color b u≠color b v := by
    have N := fun E => ne (e.injective E)
    have case0 (i : Fin 2) (H : i≠0) : i=1 := by
      apply Fin.ext
      have hb := i.isLt
      have gn : i.val≠0 := fun e => H (Fin.ext e)
      omega
    by_cases U : e u=0 <;> by_cases V : e v=0
    · exact (N (U.trans V.symm)).elim
    · simpa [color,U,V] using (Bool.not_ne_self b).symm
    · simpa [color,U,V] using Bool.not_ne_self b
    · exact (N ((case0 _ U).trans (case0 _ V).symm)).elim
  let X (b : Bool) (i : L) : Mask (F.CoreState D) :=
    fun z => if hZ : z∈L then decide (z≠i.val) else color b ⟨z,hZ⟩
  have On (b : Bool) (i : L) (z : F.CoreState D) (hz : z∈L) :
      X b i z=decide (z≠i.val) := by simp [X,hz]
  have Off (b : Bool) (i : L) (r : R) : X b i r.val=color b r := by simp [X,r.prop]
  have missing (b : Bool) (i : L) : ¬F.CoreHit D (X b i) := by
    intro hit
    have inc : (cycleSites D F p h).erase i.val ⊆ occupied (X b i) := by
      intro z hz
      obtain ⟨hi,hz⟩ := Finset.mem_erase.1 hz
      rw [mem_occupied,On b i z ((mem_cycleSites D F p h z).1 hz)]
      exact decide_eq_true hi
    have card := Finset.card_le_card inc
    rw [Finset.card_erase_of_mem ((mem_cycleSites D F p h i.val).2 i.prop),cycleSites_card] at card
    have H := ordinary_representation_for_heavy_hit D F a p hp h he hit (by omega)
    obtain ⟨Y,j,hf,hz,E⟩ := H
    have J := (ordinary_gate_exit_and_merge D F a p (h:=h) (by simp [he]) hm j Y.val hf hz E).2
    have xoff : (p^(-(j:ℤ))) x∉L :=
      fun z => hx ((PairOrbits.points_shift_iff p h x _).1 z)
    have yoff : (p^(-(j:ℤ))) y∉L :=
      fun z => hy ((PairOrbits.points_shift_iff p h y _).1 z)
    let u : R := ⟨_,xoff⟩
    let v : R := ⟨_,yoff⟩
    have uv : u≠v := fun Z => hne ((p^(-(j:ℤ))).injective (congrArg Subtype.val Z))
    exact diff b u v uv ((Off b i u).symm.trans (J.trans (Off b i v)))
  let f : Bool × L → F.Missing D := fun z => ⟨X z.1 z.2,missing z.1 z.2⟩
  have inj : Function.Injective f := by
    rintro ⟨b,i⟩ ⟨c,j⟩ H
    have E : X b i=X c j := congrArg Subtype.val H
    have B : b=c := by
      let r := e.symm 0
      have J := congrFun E r.val
      rw [Off b i r,Off c j r] at J
      simpa [color,r] using J
    have I : i=j := by
      apply Subtype.ext
      by_contra N
      have J := congrFun E i.val
      rw [On b i i.val i.prop,On c j i.val i.prop] at J
      simp [N] at J
    exact Prod.ext B I
  have H := Nat.card_le_card_of_injective f inj
  rw [Nat.card_prod] at H
  simpa [L,PrefixNormalForm.deficit] using H

theorem three_outside_minimum (acc : accessible D)
    (hk : 17≤Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11) :
    ∃ (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D),
      (∀ z, (p z).val=D.step z.val a) ∧ exits D F (!a)={h} ∧
      3≤Nat.card {z // z∉PairOrbits.Points p h} ∧
      2^Nat.card {z // z∉PairOrbits.Points p h}≤F.deficit D := by
  classical
  obtain ⟨a,p,h,x,y,hp,_,he,hne,hm,_,_,hl,budget⟩ := top_band_structure D F acc hk hd
  obtain ⟨hx,hy⟩ := all_mergers_outside D F a p hp h x y he hne hm hk hd
  let R := {z // z∉PairOrbits.Points p h}
  have low : 2≤Nat.card R := by
    let f : Bool → R := fun b => if b then ⟨x,hx⟩ else ⟨y,hy⟩
    have inj : Function.Injective f := by
      intro b c H
      have E := congrArg Subtype.val H
      cases b <;> cases c <;> simp [f,hne,Ne.symm hne] at E ⊢
    simpa using Nat.card_le_card_of_injective f inj
  have ne : Nat.card R≠2 := by
    intro K
    have E := Nat.card_congr (Equiv.sumCompl (fun z => z∈PairOrbits.Points p h))
    rw [Nat.card_sum] at E
    change Nat.card (PairOrbits.Points p h)+Nat.card R=_ at E
    have B := two_outside_deficit D F a p hp h x y he hne hm hx hy (by omega) K
    omega
  exact ⟨a,p,h,hp,he,by change 3≤Nat.card R; omega,budget⟩

end ReversalFormal.ExitObstructions

namespace ReversalFormal

/-- For original minimal size at least 19, the reversal misses at least
eight states from the universal upper bound. -/
theorem reversal_deficit_at_least_eight {Q : Type} [Fintype Q]
    (D : DFA Q) (acc : accessible D) (sep : separation D)
    (pf : prefixFree (accepts D)) (ne : ∃ w, accepts D w = true)
    (hn : 19 ≤ Nat.card (Residuals (accepts D))) :
    Nat.card (Residuals (reverseLang (accepts D))) + 8 ≤
      1 + 2^(Nat.card (Residuals (accepts D))-2) := by
  let F := prefixNormalForm D acc sep pf ne
  let e := originalEquiv D acc sep
  have hD := Nat.card_congr (Equiv.mk e.toFun e.invFun e.left_inv e.right_inv)
  rw [←hD] at hn ⊢
  have hc := F.card_core D
  have hr := F.residual_add_deficit D acc
  have hk : 17≤Nat.card (F.CoreState D) := by omega
  by_cases hd : F.deficit D≤Nat.card (F.CoreState D)+11
  · obtain ⟨a,p,h,_,_,low,bound⟩ := ExitObstructions.three_outside_minimum D F acc hk hd
    have b := (Nat.pow_le_pow_right (by decide : 0<2) low).trans bound
    change 8≤F.deficit D at b
    omega
  · omega

end ReversalFormal
