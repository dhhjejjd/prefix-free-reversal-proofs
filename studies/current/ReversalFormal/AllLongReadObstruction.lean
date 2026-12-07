import ReversalFormal.AllLongRead

namespace ReversalFormal.ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

/-- If all long inputs are read, the long outputs have at most one
slot reading outside the long ring. -/
theorem at_most_one_long_reads_short (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (h x y : F.CoreState D) (he : exits D F (!a)={h}) (hn : x≠y)
    (hm : D.step x.val (!a)=D.step y.val (!a))
    (hy : y∉PairOrbits.Points p h) (hr : Nat.card (Outside p h)=3)
    (allRead : ∀ z∈PairOrbits.Points p h, reads D F (!a) z) :
    ∀ u v : PairOrbits.Points p h, ∀ q r : Outside p h,
      D.step u.val.val (!a)=q.val.val → D.step v.val.val (!a)=r.val.val → u=v := by
  classical
  let L := PairOrbits.Points p h
  have hc := Nat.card_congr (Equiv.sumCompl (fun z => z∈L))
  rw [Nat.card_sum] at hc
  change Nat.card L+Nat.card (Outside p h)=_ at hc
  rw [hr] at hc
  intro u v q r U V
  by_contra huv
  have uv : u.val≠v.val := fun E => huv (Subtype.ext E)
  have hL : h∈L := ⟨0,by simp⟩
  have outsidePair := merge_not_exit D F (!a) he hn hm
  have leave : D.step h.val (!a)=F.acceptState ∨ D.step h.val (!a)=F.sink := by
    have E : h∈exits D F (!a) := by simp [he]
    simpa [exits] using E
  have left (z : F.CoreState D) (Z : D.step h.val (!a)=z.val) : False := by
    rw [Z] at leave
    exact leave.elim z.prop.1 z.prop.2
  have uh : u.val≠h := fun E => left q.val (by simpa only [E] using U)
  have vh : v.val≠h := fun E => left r.val (by simpa only [E] using V)
  have yu : y≠u.val := fun E => hy (E.symm ▸ u.prop)
  have yv : y≠v.val := fun E => hy (E.symm ▸ v.prop)
  let T := (((Finset.univ.erase h).erase u.val).erase v.val).erase y
  have sz : T.card=Fintype.card (F.CoreState D)-1-1-1-1 := by
    unfold T
    rw [Finset.card_erase_of_mem (by simp [outsidePair.2,yu,yv]),
      Finset.card_erase_of_mem (by simp [vh,uv.symm]),
      Finset.card_erase_of_mem (by simp [uh]),
      Finset.card_erase_of_mem (Finset.mem_univ h),Finset.card_univ]
  have rep (z : L) : ∃ w : ↥T, D.step w.val.val (!a)=z.val.val := by
    obtain ⟨w,W⟩ := allRead z.val z.prop
    have existsNotY : ∃ w : F.CoreState D, w≠y ∧ D.step w.val (!a)=z.val.val := by
      by_cases E : w=y
      · exact ⟨x,hn,hm.trans (E ▸ W)⟩
      · exact ⟨w,E,W⟩
    obtain ⟨w,wy,W⟩ := existsNotY
    have wh : w≠h := fun E => left z.val (E ▸ W)
    have wu : w≠u.val := fun E => q.prop (Subtype.ext (U.symm.trans (E ▸ W)) ▸ z.prop)
    have wv : w≠v.val := fun E => r.prop (Subtype.ext (V.symm.trans (E ▸ W)) ▸ z.prop)
    exact ⟨⟨w,by simp [T,wy,wv,wu,wh]⟩,W⟩
  let f (z : L) := Classical.choose (rep z)
  have fi : Function.Injective f := by
    intro z w E
    have hz := Classical.choose_spec (rep z)
    have hw := Classical.choose_spec (rep w)
    change D.step (f z).val.val (!a)=z.val.val at hz
    change D.step (f w).val.val (!a)=w.val.val at hw
    rw [E] at hz
    exact Subtype.ext (Subtype.ext (hz.symm.trans hw))
  have B := Nat.card_le_card_of_injective f fi
  rw [Nat.card_eq_fintype_card (α:=↥T),Fintype.card_coe,sz,←Nat.card_eq_fintype_card (α:=F.CoreState D)] at B
  have pos : 0<Nat.card L := Finite.card_pos_iff.mpr ⟨⟨h,hL⟩⟩
  omega

private def LongSingleton (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) : Prop :=
  ∀ u∈PairOrbits.Points p h, X u=true → ∀ v, X v=true → v=u

theorem no_short_read_long_singleton (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hc : onlyCollision D F (!a) x y)
    (hx : x∉PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h)
    (noS : ∀ q w : Outside p h, D.step w.val.val (!a)≠q.val.val)
    (longS : ∀ u v : PairOrbits.Points p h, ∀ q r : Outside p h,
      D.step u.val.val (!a)=q.val.val → D.step v.val.val (!a)=r.val.val → u=v)
    (X : Mask (F.CoreState D)) (hit : F.CoreHit D X) :
    LongSingleton D F p h X := by
  classical
  let L := PairOrbits.Points p h
  have park (z : F.CoreState D) : p z∈L ↔ z∈L := by
    simpa only [zpow_one] using PairOrbits.points_shift_iff p h z 1
  obtain ⟨w,hw,e⟩ := hit
  rw [←e]
  clear e X
  induction w using List.reverseRecOn with
  | nil => contradiction
  | append_singleton w b ih =>
    rw [play_append]
    cases w with
    | nil =>
      have bits (z : F.CoreState D) :
          F.coreRead D (play D D.final [] |> fun Y => play D Y [b]) z=true ↔
            D.step z.val b=F.acceptState := F.uniqueFinal _
      intro u uL hu v hv
      have U := (bits u).1 hu
      have V := (bits v).1 hv
      by_cases ba : b=a
      · subst b
        exact ((p u).prop.1 ((hp u).trans U)).elim
      · have E : b= !a := by cases a <;> cases b <;> simp_all
        rw [E] at U V
        have member (z : F.CoreState D) (H : D.step z.val (!a)=F.acceptState) : z=h := by
          have ht : z∈exits D F (!a) := by simp [exits,H]
          rwa [he,Finset.mem_singleton] at ht
        exact (member v V).trans (member u U).symm
    | cons c w =>
      let Y := play D D.final (c::w)
      have P := ih (by simp)
      have eB : Y F.acceptState=false ∧ Y F.sink=false := F.reverse_core D (c::w) (by simp)
      intro u uL hu v hv
      change Y (D.step u.val b)=true at hu
      change Y (D.step v.val b)=true at hv
      by_cases ba : b=a
      · subst b
        rw [←hp u] at hu
        rw [←hp v] at hv
        exact p.injective (P (p u) ((park u).2 uL) hu (p v) hv)
      have E : b= !a := by cases a <;> cases b <;> simp_all
      rw [E] at hu hv
      have core (z : F.CoreState D) (hZ : Y (D.step z.val (!a))=true) :
          ∃ q : F.CoreState D, D.step z.val (!a)=q.val := by
        apply nonexit_core D F (!a) z
        intro K
        have ex : D.step z.val (!a)=F.acceptState ∨ D.step z.val (!a)=F.sink := by simpa [exits] using K
        rcases ex with ex|ex
        · rw [ex,eB.1] at hZ; contradiction
        · rw [ex,eB.2] at hZ; contradiction
      obtain ⟨q,U⟩ := core u hu
      obtain ⟨r,V⟩ := core v hv
      rw [U] at hu
      rw [V] at hv
      by_cases qL : q∈L
      · have rq := P q qL hu r hv
        by_contra vu
        have coll := hc v u vu (V.trans (congrArg Subtype.val rq |>.trans U.symm))
        rcases coll with H|H
        · exact hy (H.2 ▸ uL)
        · exact hx (H.2 ▸ uL)
      · have rL : r∉L := fun R => qL ((P r R hv q hu).symm ▸ R)
        have vL : v∈L := by
          by_contra ev
          exact noS ⟨r,rL⟩ ⟨v,ev⟩ V
        exact congrArg Subtype.val (longS ⟨v,vL⟩ ⟨u,uL⟩ ⟨r,rL⟩ ⟨q,qL⟩ V U)

private theorem choose_large (L : ℕ) (h : 13≤L) : L+14<L.choose 2 := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases A : 13≤L
    · have B := ih A
      rw [show (2 : Nat)=1+1 by decide,Nat.choose_succ_succ,Nat.choose_one_right]
      change L+1+14<L+L.choose 2
      omega
    · have E : L=12 := by omega
      subst L
      decide

theorem three_not_all_long_read (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hn : x≠y) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hl : 13≤Nat.card (PairOrbits.Points p h)) (hr : Nat.card (Outside p h)=3)
    (hk : 17≤Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11) :
    ∃ z∈PairOrbits.Points p h, ¬reads D F (!a) z := by
  classical
  by_contra! allRead
  obtain ⟨hx,hy⟩ := all_mergers_outside D F a p hp h x y he hn hm hk hd
  have unique := three_only_collision D F a p hp h x y he hn hm hl hk hd hr
  have noS := all_long_read_no_short_read D F a p hp h x y he hn hm hl hr hk hd allRead
  have longS := at_most_one_long_reads_short D F a p h x y he hn hm hy hr allRead
  let L := PairOrbits.Points p h
  let A := ↥((cycleSites D F p h).powersetCard 2)
  let f (U : A) : F.Missing D := ⟨fromOccupied U.val,by
    intro hit
    have I := no_short_read_long_singleton D F a p hp h x y he unique hx hy noS longS _ hit
    obtain ⟨sub,sz⟩ := Finset.mem_powersetCard.1 U.prop
    obtain ⟨z,hz⟩ := Finset.card_pos.1 (show 0<U.val.card by omega)
    have Card : U.val.card≤1 := by
      rw [←Finset.card_singleton z]
      apply Finset.card_le_card
      intro y hy
      rw [Finset.mem_singleton]
      apply I z ((mem_cycleSites D F p h z).1 (sub hz)) (by simp [fromOccupied,hz]) y
      simp [fromOccupied,hy]
    omega⟩
  have fi : Function.Injective f := fun u v J => Subtype.ext (by
    have E : fromOccupied u.val=fromOccupied v.val := congrArg Subtype.val J
    simpa only [occupied_fromOccupied] using congrArg occupied E)
  have B := Nat.card_le_card_of_injective f fi
  rw [Nat.card_eq_fintype_card (α:=A),Fintype.card_coe,Finset.card_powersetCard,cycleSites_card] at B
  change (Nat.card (PairOrbits.Points p h)).choose 2≤F.deficit D at B
  have H := choose_large _ hl
  have card := Nat.card_congr (Equiv.sumCompl (fun z => z∈L))
  rw [Nat.card_sum] at card
  change Nat.card (PairOrbits.Points p h)+Nat.card (Outside p h)=_ at card
  rw [hr] at card
  omega

end ReversalFormal.ExitObstructions
