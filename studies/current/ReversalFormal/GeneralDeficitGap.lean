import ReversalFormal.ThreeGapClosed

namespace ReversalFormal.ExitObstructions
open ReversalFormal.TopBand
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

theorem coreWrite_read (Y : Mask Q) (hf : Y F.acceptState=false) (hz : Y F.sink=false) :
    coreWrite D F (F.coreRead D Y)=Y := by
  classical
  funext z
  by_cases k : z≠F.acceptState ∧ z≠F.sink
  · rw [coreWrite,dif_pos k]
    rfl
  · rcases not_and_or.1 k with H|H
    · rw [not_not] at H
      rw [H,coreWrite_final,hf]
    · rw [not_not] at H
      rw [H,coreWrite_sink,hz]

theorem rotated_gate_of_heavy_hit (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (X : Mask (F.CoreState D)) (hit : F.CoreHit D X)
    (heavy : 1<(occupied X).card) :
    ∃ (j : ℤ) (P : Mask (F.CoreState D)), F.CoreHit D P ∧
      ordinaryGate D F (!a) P=(fun z => X ((p^j) z)) := by
  obtain ⟨Y,n,hf,hz,E⟩ := ordinary_representation_for_heavy_hit D F a p hp h he hit heavy
  let P := F.coreRead D Y.val
  have Ph : F.CoreHit D P := by
    obtain ⟨w,W⟩ := Y.prop
    have nw : w≠[] := by
      rintro rfl
      have H := congrFun W F.acceptState
      change D.final F.acceptState=Y.val F.acceptState at H
      rw [(F.uniqueFinal _).2 rfl,hf] at H
      contradiction
    exact ⟨w,nw,congrArg (F.coreRead D) W⟩
  refine ⟨-(n:ℤ),P,Ph,?_⟩
  unfold ordinaryGate P
  rw [coreWrite_read D F Y.val hf hz]
  funext z
  have J := congrFun E ((p^(-(n:ℤ))) z)
  rw [inverse_shift] at J
  exact J.symm

theorem one_long_hole_heavy (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (hl : 3≤Nat.card (PairOrbits.Points p h)) (X : Mask (F.CoreState D))
    (z : PairOrbits.Points p h)
    (one : ∀ w∈PairOrbits.Points p h, X w=decide (w≠z.val)) :
    1<(occupied X).card := by
  classical
  have inc : (cycleSites D F p h).erase z.val ⊆ occupied X := by
    intro w hw
    obtain ⟨ne,hw⟩ := Finset.mem_erase.1 hw
    rw [mem_occupied,one w ((mem_cycleSites D F p h w).1 hw)]
    exact decide_eq_true ne
  have card := Finset.card_le_card inc
  rw [Finset.card_erase_of_mem ((mem_cycleSites D F p h z.val).2 z.prop),cycleSites_card] at card
  omega

theorem single_hole_full_at_any (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (X : Mask (F.CoreState D)) (z : PairOrbits.Points p h)
    (one : ∀ w∈PairOrbits.Points p h, X w=decide (w≠z.val)) :
    Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h X) := by
  classical
  let L := PairOrbits.Points p h
  let Y := longShiftMasks D F p h X
  have rep (w : L) : ∃ n : ℕ, (p^n) w.val=z.val := by
    obtain ⟨i,I⟩ := w.prop
    obtain ⟨j,J⟩ := z.prop
    change (p^i) h=w.val at I
    change (p^j) h=z.val at J
    obtain ⟨n,N⟩ := perm_pow_rep_zpow p (j-i)
    refine ⟨n,?_⟩
    rw [N,←I,←J]
    change (p^(j-i)*p^i) h=(p^j) h
    rw [←zpow_add,sub_add_cancel]
  let n (w : L) := Classical.choose (rep w)
  have hn (w : L) : (p^(n w)) w.val=z.val := Classical.choose_spec (rep w)
  let f (w : L) : Y := ⟨fun v => X ((p^(n w)) v.val),⟨n w,rfl⟩⟩
  have mask (w v : L) : (f w).val v=decide (v.val≠w.val) := by
    have M : (p^(n w)) v.val∈L := by
      rw [←zpow_natCast]
      exact (PairOrbits.points_shift_iff p h v.val _).2 v.prop
    change X ((p^(n w)) v.val)=_
    rw [one _ M,←hn w]
    simp only [ne_eq,(p^(n w)).injective.eq_iff]
  have fi : Function.Injective f := by
    intro w v E
    apply Subtype.ext
    by_contra ne
    have Z := congrFun (congrArg Subtype.val E) w
    rw [mask,mask] at Z
    simp [ne] at Z
  exact Nat.card_le_card_of_injective f fi

/-- If every long input is read, the mask with just the exit hole globally
cannot be reached. Otherwise its predecessor would include the long cycle. -/
theorem all_long_read_global_hole_missing (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 3≤Nat.card (PairOrbits.Points p h))
    (allRead : ∀ z∈PairOrbits.Points p h, reads D F (!a) z) :
    ¬F.CoreHit D (fun z => decide (z≠h)) := by
  classical
  let X (z : F.CoreState D) := decide (z≠h)
  intro hit
  have hh : h∈PairOrbits.Points p h := ⟨0,by simp⟩
  obtain ⟨j,P,Ph,E⟩ := rotated_gate_of_heavy_hit D F a p hp h he X hit
    (one_long_hole_heavy D F p h hl X ⟨h,hh⟩ (fun _ _ => rfl))
  have hLeave : D.step h.val (!a)=F.acceptState ∨ D.step h.val (!a)=F.sink := by
    have H : h∈exits D F (!a) := by simp [he]
    simpa [exits] using H
  have gh := ordinaryGate_exit D F (!a) P h hLeave
  have fix : (p^j) h=h := by
    rw [E] at gh
    change decide ((p^j) h≠h)=false at gh
    simpa only [decide_eq_false_iff_not,not_not] using gh
  have full (z : F.CoreState D) (hz : z∈PairOrbits.Points p h) : P z=true := by
    obtain ⟨u,U⟩ := allRead z hz
    have uh : u≠h := by
      intro J
      rw [←J,U] at hLeave
      exact hLeave.elim z.prop.1 z.prop.2
    have G := congrFun E u
    rw [ordinaryGate_read D F (!a) P u z U] at G
    change P z=decide ((p^j) u≠h) at G
    have ne : (p^j) u≠h := fun E => uh ((p^j).injective (E.trans fix.symm))
    rwa [decide_eq_true ne] at G
  exact all_full_cycle_absent D F a p hp h he (by omega)
    (fun z : Outside p h => P z.val) (by
      convert Ph using 1
      funext z
      by_cases Z : z∈PairOrbits.Points p h
      · simp [fillCycle,Z,full z Z]
      · simp [fillCycle,Z])

/-- If no rotation of a missing mask has a gate predecessor, keeping just
one original long hole does not make a predecessor possible. -/
theorem blocked_mask_single_hole (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 3≤Nat.card (PairOrbits.Points p h))
    (off : ∀ x y : F.CoreState D, x≠y → D.step x.val (!a)=D.step y.val (!a) →
      x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h)
    (X : Mask (F.CoreState D)) (z : PairOrbits.Points p h) (hole : X z.val=false)
    (block : ¬∃ (j : ℤ) (P : Mask (F.CoreState D)),
      ordinaryGate D F (!a) P=(fun u => X ((p^j) u))) :
    ∃ W : Mask (F.CoreState D), (¬F.CoreHit D W) ∧
      ∀ w∈PairOrbits.Points p h, W w=decide (w≠z.val) := by
  classical
  let L := PairOrbits.Points p h
  let W (w : F.CoreState D) := if w∈L then decide (w≠z.val) else X w
  have on (w : F.CoreState D) (hw : w∈L) : W w=decide (w≠z.val) := by simp [W,hw]
  refine ⟨W,?_,on⟩
  intro hit
  obtain ⟨j,P,_,E⟩ := rotated_gate_of_heavy_hit D F a p hp h he W hit
    (one_long_hole_heavy D F p h hl W z on)
  have H : h∈exits D F (!a) := by simp [he]
  have gc := ordinaryGate_exit D F (!a) P h (by simpa [exits] using H)
  rw [E] at gc
  change W ((p^j) h)=false at gc
  have pL : (p^j) h∈L := ⟨j,rfl⟩
  rw [on _ pL] at gc
  have gZ : (p^j) h=z.val := by simpa only [decide_eq_false_iff_not,not_not] using gc
  let T : Mask (F.CoreState D) := fun w => X ((p^j) w)
  have same (u v : F.CoreState D) (J : D.step u.val (!a)=D.step v.val (!a)) : T u=T v := by
    by_cases uv : u=v
    · rw [uv]
    obtain ⟨U,V⟩ := off u v uv J
    have U' : (p^j) u∉L := fun H => U ((PairOrbits.points_shift_iff p h u j).1 H)
    have V' : (p^j) v∉L := fun H => V ((PairOrbits.points_shift_iff p h v j).1 H)
    have K : ordinaryGate D F (!a) P u=ordinaryGate D F (!a) P v := by
      change coreWrite D F P (D.step u.val (!a))=coreWrite D F P (D.step v.val (!a))
      rw [J]
    rw [E] at K
    change W ((p^j) u)=W ((p^j) v) at K
    unfold W at K
    rwa [if_neg U',if_neg V'] at K
  obtain ⟨Q,EQ,_⟩ := (gate_predecessor_iff D F (!a) T T).2
    ⟨fun w hw => by rw [he,Finset.mem_singleton] at hw; subst w; change X ((p^j) h)=false; rwa [gZ],same⟩
  exact block ⟨j,Q,EQ⟩

theorem missing_long_full_orbit (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 3≤Nat.card (PairOrbits.Points p h))
    (off : ∀ x y : F.CoreState D, x≠y → D.step x.val (!a)=D.step y.val (!a) →
      x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h)
    (extra : 2^Nat.card (Outside p h)<F.deficit D) :
    ∃ W : Mask (F.CoreState D), (¬F.CoreHit D W) ∧
      Nat.card (PairOrbits.Points p h)≤Nat.card (longShiftMasks D F p h W) := by
  classical
  by_cases allRead : ∀ z∈PairOrbits.Points p h, reads D F (!a) z
  · let W (z : F.CoreState D) := decide (z≠h)
    have hh : h∈PairOrbits.Points p h := ⟨0,by simp⟩
    exact ⟨W,all_long_read_global_hole_missing D F a p hp h he hl allRead,
      single_hole_full_at_any D F p h W ⟨h,hh⟩ (fun _ _ => rfl)⟩
  push Not at allRead
  obtain ⟨v,vL,vr⟩ := allRead
  obtain ⟨X,Xm,z,Xz⟩ := deficit_gt_full_missing_hole D F a p hp h he (by omega) extra
  by_cases E : ∃ (j : ℤ) (P : Mask (F.CoreState D)),
      ordinaryGate D F (!a) P=(fun u => X ((p^j) u))
  · obtain ⟨j,P,E⟩ := E
    obtain ⟨n,N⟩ := perm_pow_rep_zpow p j
    have miss : ¬F.CoreHit D (fun u => X ((p^j) u)) := by
      rw [←N]
      exact (coreMissing_pow_iff D F a p hp n X).2 Xm
    exact gate_missing_full_long D F a p h _ P miss E ⟨v,vL⟩ vr
  · obtain ⟨W,m,one⟩ := blocked_mask_single_hole D F a p hp h he hl off X z Xz E
    exact ⟨W,m,single_hole_full_at_any D F p h W z one⟩

theorem extra_deficit_gap (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h : F.CoreState D)
    (he : exits D F (!a)={h}) (hl : 3≤Nat.card (PairOrbits.Points p h))
    (off : ∀ x y : F.CoreState D, x≠y → D.step x.val (!a)=D.step y.val (!a) →
      x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h)
    (extra : 2^Nat.card (Outside p h)<F.deficit D) :
    Nat.card (PairOrbits.Points p h)+2^Nat.card (Outside p h)≤F.deficit D := by
  classical
  obtain ⟨W,m,b⟩ := missing_long_full_orbit D F a p hp h he hl off extra
  have wt := longWeight_lt_of_hole D F p h W (long_full_size_has_hole D F p h W (by omega) b)
  have count := long_multi_budget D F a p hp h he (by omega) (n:=1) (fun _ => W)
    (fun _ => m) (fun _ => wt) (fun _ _ _ => Subsingleton.elim _ _)
  have C : Nat.card (longShiftMasks D F p h W)+2^Nat.card (Outside p h)≤F.deficit D := by simpa using count
  exact (Nat.add_le_add_right b _).trans C

end ReversalFormal.ExitObstructions
