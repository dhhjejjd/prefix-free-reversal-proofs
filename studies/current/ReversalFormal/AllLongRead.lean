import ReversalFormal.ThreeGatePredecessor

namespace ReversalFormal.ExitObstructions

private theorem fin_three_weight_pins_pair :
    ∀ x y : Fin 3, x≠y → ∀ B C : Fin 3 → Bool,
    B x=B y → C x=C y → (holes B).card=(holes C).card → B=C := by decide

theorem three_weight_pins_pair {A : Type*} [Fintype A] [DecidableEq A]
    (hA : Nat.card A=3) (x y : A) (xy : x≠y) (B C : Mask A)
    (hb : B x=B y) (hc : C x=C y) (w : (holes B).card=(holes C).card) :
    B=C := by
  classical
  let e : A ≃ Fin 3 := Finite.equivFinOfCardEq hA
  let b : Mask (Fin 3) := B ∘ e.symm
  let c : Mask (Fin 3) := C ∘ e.symm
  have weight (T : Mask A) : (holes (T ∘ e.symm)).card=(holes T).card := by
    have E : holes (T ∘ e.symm) = (holes T).map e.toEmbedding := by
      ext z
      rw [mem_holes,Finset.mem_map]
      constructor
      · intro U
        exact ⟨e.symm z,mem_holes.2 U,e.apply_symm_apply z⟩
      · rintro ⟨v,V,E⟩
        change e v=z at E
        rw [←E]
        exact (congrArg T (e.symm_apply_apply v)).trans (mem_holes.1 V)
    rw [E,Finset.card_map]
  have same := fin_three_weight_pins_pair (e x) (e y) (fun E => xy (e.injective E)) b c
    (by simpa [b] using hb) (by simpa [c] using hc) (by dsimp [b,c]; rw [weight,weight,w])
  funext z
  simpa [b,c] using congrFun same (e z)

section DFA
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

theorem long_single_hole_full (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) (one : ∀ z∈PairOrbits.Points p h, X z=decide (z≠h)) :
    Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h X) := by
  classical
  let A := PairOrbits.Points p h
  have rep (i : A) : ∃ n : ℕ, (p^n) i.val=h := by
    obtain ⟨j,J⟩ := i.prop
    change (p^j) h=i.val at J
    obtain ⟨n,E⟩ := perm_pow_rep_zpow p (-j)
    refine ⟨n,?_⟩
    rw [E,←J]
    change (p^(-j)*p^j) h=h
    rw [←zpow_add,neg_add_cancel,zpow_zero]
    rfl
  let n (x : A) := Classical.choose (rep x)
  have H (x : A) : (p^(n x)) x.val=h := Classical.choose_spec (rep x)
  let f (i : A) : longShiftMasks D F p h X := ⟨fun z => X ((p^(n i)) z.val),⟨n i,rfl⟩⟩
  have fv (i z : A) : (f i).val z=decide (z.val≠i.val) := by
    have e : (p^(n i)) z.val∈A := by
      rw [←zpow_natCast]
      exact (PairOrbits.points_shift_iff p h z.val _).2 z.prop
    change X ((p^(n i)) z.val)=_
    rw [one _ e,←H i]
    simp only [ne_eq,(p^(n i)).injective.eq_iff]
  have fi : Function.Injective f := by
    intro i j E
    apply Subtype.ext
    by_contra ne
    have Z := congrFun (congrArg Subtype.val E) i
    rw [fv,fv] at Z
    simp [ne] at Z
  exact Nat.card_le_card_of_injective f fi

/-- When all long inputs are read, a read from a short input by a short
output generates a missing one-hole mask with a nonconstant short part. -/
theorem all_long_read_short_read_missing (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y q w : F.CoreState D)
    (he : exits D F (!a)={h}) (hn : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (only : onlyCollision D F (!a) x y)
    (hx : x∉PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h)
    (hq : q∉PairOrbits.Points p h) (hw : w∉PairOrbits.Points p h)
    (hread : D.step w.val (!a)=q.val)
    (hl : 3≤Nat.card (PairOrbits.Points p h)) (hr : Nat.card (Outside p h)=3)
    (allRead : ∀ z∈PairOrbits.Points p h, reads D F (!a) z) :
    ∃ X : Mask (F.CoreState D), (¬F.CoreHit D X) ∧
      (∀ z∈PairOrbits.Points p h, X z=decide (z≠h)) ∧
      (∃ u v : Outside p h, X u.val≠X v.val) := by
  classical
  let L := PairOrbits.Points p h
  let R := Outside p h
  letI : Fintype R := Fintype.ofFinite _
  let X (z : F.CoreState D) : Bool :=
    if z∈L then decide (z≠h) else decide (D.step z.val (!a)≠q.val)
  have on (z : F.CoreState D) (hz : z∈L) : X z=decide (z≠h) := by simp [X,hz]
  have off (z : R) : X z.val=decide (D.step z.val.val (!a)≠q.val) := by
    have J : z.val∉L := z.prop
    simp [X,J]
  have hL : h∈L := ⟨0,by simp⟩
  have nc : ∃ u v : R, X u.val≠X v.val := by
    let u : R := ⟨w,hw⟩
    have K : X u.val=false := by rw [off]; simp [u,hread]
    by_contra! E
    have all (z : R) : D.step z.val.val (!a)=q.val := by
      have J := E z u
      rw [K,off] at J
      simpa using J
    let e : R ≃ Fin 3 := Finite.equivFinOfCardEq hr
    let x' : R := ⟨x,hx⟩
    let y' : R := ⟨y,hy⟩
    have xy : x'≠y' := fun Z => hn (congrArg Subtype.val Z)
    have hole : ∃ z : Fin 3, z≠e x' ∧ z≠e y' := by
      have H : ∀ i j : Fin 3, ∃ z : Fin 3, z≠i ∧ z≠j := by decide
      exact H _ _
    obtain ⟨i,A,B⟩ := hole
    let v := e.symm i
    have ex : v≠x' := fun J => A ((e.apply_symm_apply i).symm.trans (congrArg e J))
    have ey : v≠y' := fun J => B ((e.apply_symm_apply i).symm.trans (congrArg e J))
    have J := only v.val x (fun Z => ex (Subtype.ext Z)) ((all v).trans (all x').symm)
    exact J.elim (fun Z => ex (Subtype.ext Z.1)) (fun Z => ey (Subtype.ext Z.1))
  refine ⟨X,?_,on,nc⟩
  intro hit
  have inc : (cycleSites D F p h).erase h ⊆ occupied X := by
    intro z hz
    obtain ⟨ne,hz⟩ := Finset.mem_erase.1 hz
    rw [mem_occupied,on z ((mem_cycleSites D F p h z).1 hz)]
    exact decide_eq_true ne
  have card := Finset.card_le_card inc
  rw [Finset.card_erase_of_mem ((mem_cycleSites D F p h h).2 hL),cycleSites_card] at card
  obtain ⟨Y,j,hf,hz,E⟩ := ordinary_representation_for_heavy_hit D F a p hp h he hit (by omega)
  let G := F.coreRead D (pre D (!a) Y.val)
  have Yhole : G h=false := by
    have H : h∈exits D F (!a) := by simp [he]
    exact F.pre_exit D (!a) Y.val hf hz h.val (by simpa [exits] using H)
  have isH : (p^(-(j : ℤ))) h=h := by
    have V := congrFun E ((p^(-(j:ℤ))) h)
    change X ((p^(-(j:ℤ))) h)=G ((p^j) ((p^(-(j:ℤ))) h)) at V
    rw [inverse_shift,Yhole,on _ (show (p^(-(j:ℤ))) h∈L from ⟨_,rfl⟩)] at V
    simpa only [decide_eq_false_iff_not,not_not] using V
  have onG (z : F.CoreState D) (zL : z∈L) (ne : z≠h) : G z=true := by
    have mem : (p^(-(j:ℤ))) z∈L := (PairOrbits.points_shift_iff p h z _).2 zL
    have J : (p^(-(j:ℤ))) z≠h := fun H =>
      ne ((p^(-(j:ℤ))).injective (H.trans isH.symm))
    have V := congrFun E ((p^(-(j:ℤ))) z)
    change X ((p^(-(j:ℤ))) z)=G ((p^j) ((p^(-(j:ℤ))) z)) at V
    rwa [inverse_shift,on _ mem,decide_eq_true J,eq_comm] at V
  have shortWeight : (holes (fun z : R => X z.val)).card=(holes (fun z : R => G z.val)).card := by
    have S : (fun z : R => X z.val) = fun z => G (((outsidePerm p h)^j) z).val := by
      funext z
      rw [outsidePerm_pow_val]
      exact congrFun E z.val
    rw [S]
    exact holes_card_comp_perm (fun z : R => G z.val) (outsidePerm p h ^ j)
  have tieX : X x=X y := by
    exact (off ⟨x,hx⟩).trans ((congrArg (fun u => decide (u≠q.val)) hm).trans (off ⟨y,hy⟩).symm)
  have tieG : G x=G y := by
    change Y.val (D.step x.val (!a))=Y.val (D.step y.val (!a))
    rw [hm]
  have Short : (fun z : R => X z.val) = (fun z : R => G z.val) :=
    three_weight_pins_pair hr ⟨x,hx⟩ ⟨y,hy⟩ (fun J => hn (congrArg Subtype.val J))
      _ _ tieX tieG shortWeight
  have full : ∀ z∈L, F.coreRead D Y.val z=true := by
    intro z zL
    obtain ⟨u,U⟩ := allRead z zL
    have ug : G u=true := by
      by_cases uL : u∈L
      · apply onG u uL
        intro E
        have hExit : h∈exits D F (!a) := by simp [he]
        have hlv : D.step h.val (!a)=F.acceptState ∨ D.step h.val (!a)=F.sink := by simpa [exits] using hExit
        rw [←E,U] at hlv
        exact hlv.elim z.prop.1 z.prop.2
      · have H := congrFun Short ⟨u,uL⟩
        change X u=G u at H
        rw [←H,off ⟨u,uL⟩]
        have ne : D.step u.val (!a)≠q.val := fun E =>
          hq (Subtype.ext (E.symm.trans U) ▸ zL)
        exact decide_eq_true ne
    change Y.val z.val=true
    change Y.val (D.step u.val (!a))=true at ug
    rwa [U] at ug
  obtain ⟨v,V⟩ := Y.prop
  have nv : v≠[] := by
    rintro rfl
    have H := congrFun V F.acceptState
    change D.final F.acceptState=Y.val F.acceptState at H
    rw [hf,(F.uniqueFinal F.acceptState).2 rfl] at H
    contradiction
  have hitY : F.CoreHit D (F.coreRead D Y.val) := ⟨v,nv,congrArg (F.coreRead D) V⟩
  have bg := full_cycle_hit_small D F a p hp h he full hitY
  let f (z : L) : ↥(occupied (F.coreRead D Y.val)) := ⟨z.val,mem_occupied.2 (full z.val z.prop)⟩
  have fi : Function.Injective f := fun a b E => Subtype.ext
    (congrArg (fun z : ↥(occupied (F.coreRead D Y.val)) => z.val) E)
  have K := Nat.card_le_card_of_injective f fi
  rw [Nat.card_eq_fintype_card (α:=↥(occupied (F.coreRead D Y.val))),Fintype.card_coe] at K
  change Nat.card L≤_ at K
  change 3≤Nat.card L at hl
  omega


theorem all_long_read_no_short_read (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hn : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hl : 13≤Nat.card (PairOrbits.Points p h)) (hr : Nat.card (Outside p h)=3)
    (hk : 17≤Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    (allRead : ∀ z∈PairOrbits.Points p h, reads D F (!a) z) :
    ∀ q w : Outside p h, D.step w.val.val (!a)≠q.val.val := by
  obtain ⟨hx,hy⟩ := all_mergers_outside D F a p hp h x y he hn hm hk hd
  have only := three_only_collision D F a p hp h x y he hn hm hl hk hd hr
  obtain ⟨cop,period⟩ := three_short_periods D F a p hp h x y he hn hm hx hy hl hd hr
  intro q w E
  obtain ⟨X,miss,one,nc⟩ := all_long_read_short_read_missing D F a p hp h x y
    q.val w.val he hn hm only hx hy q.prop w.prop E (by omega) hr allRead
  have hh : h∈PairOrbits.Points p h := ⟨0,by simp⟩
  have H : X h=false := by simpa using one h hh
  have short := full_long_missing_short_constant D F a p hp h he hl cop period hr hd X miss
    ⟨⟨h,hh⟩,H⟩ (long_single_hole_full D F p h X one)
  obtain ⟨u,v,K⟩ := nc
  exact K (short u v)

end DFA
end ReversalFormal.ExitObstructions
