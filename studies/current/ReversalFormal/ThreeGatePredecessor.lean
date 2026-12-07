import ReversalFormal.GatePredecessor

namespace ReversalFormal.ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

def onlyCollision (b : Bool) (x y : F.CoreState D) : Prop :=
  ∀ u v : F.CoreState D, u≠v → D.step u.val b=D.step v.val b →
    (u=x ∧ v=y) ∨ (u=y ∧ v=x)

theorem three_only_collision (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hn : x≠y)
    (hm : D.step x.val (!a)=D.step y.val (!a))
    (hl : 13≤Nat.card (PairOrbits.Points p h))
    (hk : 17≤Nat.card (F.CoreState D))
    (hd : F.deficit D≤Nat.card (F.CoreState D)+11)
    (hr : Nat.card (Outside p h)=3) :
    onlyCollision D F (!a) x y := by
  obtain ⟨hx,hy⟩ := all_mergers_outside D F a p hp h x y he hn hm hk hd
  intro u v hnuv hmuv
  obtain ⟨hu,hv⟩ := all_mergers_outside D F a p hp h u v he hnuv hmuv hk hd
  exact three_short_unique_merger D F a p hp h x y he hn hm hx hy hl hd hr
    ⟨u,hu⟩ ⟨v,hv⟩ (fun J => hnuv (congrArg Subtype.val J)) hmuv

theorem unique_collision_unread_two (b : Bool) (h x y : F.CoreState D)
    (he : exits D F b={h}) (hn : x≠y) (hm : D.step x.val b=D.step y.val b)
    (unique : onlyCollision D F b x y) :
    Nat.card {q // ¬reads D F b q}=2 := by
  classical
  obtain ⟨xh,yh⟩ := merge_not_exit D F b he hn hm
  let A := {z : F.CoreState D // z≠h ∧ z≠y}
  let B := {q : F.CoreState D // reads D F b q}
  have c (z : A) : D.step z.val.val b≠F.acceptState ∧ D.step z.val.val b≠F.sink := by
    have nc : z.val∉exits D F b := by rw [he,Finset.mem_singleton]; exact z.prop.1
    obtain ⟨q,E⟩ := nonexit_core D F b z.val nc
    rw [E]
    exact q.prop
  let f (z : A) : B := ⟨⟨_,c z⟩,⟨z.val,rfl⟩⟩
  have fi : Function.Injective f := by
    intro u v E
    apply Subtype.ext
    by_contra ne
    have H := congrArg (fun z : B => z.val.val) E
    rcases unique u.val v.val ne H with J|J
    · exact v.prop.2 J.2
    · exact u.prop.2 J.1
  have fs : Function.Surjective f := by
    intro q
    obtain ⟨w,W⟩ := q.prop
    have wh : w≠h := by
      intro R
      have Eh : h∈exits D F b := by simp [he]
      have E : D.step h.val b=F.acceptState ∨ D.step h.val b=F.sink := by simpa [exits] using Eh
      rw [←R,W] at E
      exact E.elim q.val.prop.1 q.val.prop.2
    by_cases wy : w=y
    · exact ⟨⟨x,xh,hn⟩,Subtype.ext (Subtype.ext (hm.trans (wy ▸ W)))⟩
    · exact ⟨⟨w,wh,wy⟩,Subtype.ext (Subtype.ext W)⟩
  have AB : Nat.card A=Nat.card B := Nat.card_congr (Equiv.ofBijective f ⟨fi,fs⟩)
  have Aplus := Nat.card_congr (Equiv.sumCompl (fun z : F.CoreState D => z≠h ∧ z≠y))
  rw [Nat.card_sum] at Aplus
  let T := {z : F.CoreState D // ¬(z≠h ∧ z≠y)}
  letI : Fintype T := Fintype.ofFinite _
  have U : Nat.card T=2 := by
    rw [Nat.card_eq_fintype_card]
    have eq : Fintype.card T=({h,y} : Finset (F.CoreState D)).card :=
      Fintype.card_of_subtype _ (fun z => by by_cases E : z=h <;> simp [E])
    rw [eq,Finset.card_pair yh.symm]
  change Nat.card A+Nat.card T=Nat.card (F.CoreState D) at Aplus
  rw [AB,U] at Aplus
  have Bplus := Nat.card_congr (Equiv.sumCompl (reads D F b))
  rw [Nat.card_sum] at Bplus
  change Nat.card B+Nat.card {q // ¬reads D F b q}=_ at Bplus
  omega

/-- Align a long-circle hole to the exit. The short-circle constancy
satisfies the unique merger equality; all unread choices remain free. -/
theorem aligned_missing_predecessors (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hc : onlyCollision D F (!a) x y)
    (hx : x∉PairOrbits.Points p h) (hy : y∉PairOrbits.Points p h)
    (X : Mask (F.CoreState D)) (miss : ¬ F.CoreHit D X)
    (hole : ∃ z : PairOrbits.Points p h, X z.val=false)
    (short : ∀ u v : Outside p h, X u.val=X v.val) :
    ∃ j : ℕ, ∀ U : Mask (F.CoreState D), ∃ P : Mask (F.CoreState D),
      ¬F.CoreHit D P ∧ ordinaryGate D F (!a) P=(fun z => X ((p^j) z)) ∧
        ∀ q, ¬reads D F (!a) q → P q=U q := by
  classical
  obtain ⟨z,H⟩ := hole
  obtain ⟨i,I⟩ := z.prop
  change (p^i) h=z.val at I
  obtain ⟨j,J⟩ := perm_pow_rep_zpow p i
  let Y : Mask (F.CoreState D) := fun z => X ((p^j) z)
  have ym : ¬F.CoreHit D Y := (coreMissing_pow_iff D F a p hp j X).2 miss
  have Yh : Y h=false := by
    unfold Y
    rw [J,I,H]
  have Yxy : Y x=Y y := by
    have Xn : (p^j) x∉PairOrbits.Points p h := by
      rw [←zpow_natCast]
      exact fun C => hx ((PairOrbits.points_shift_iff p h x _).1 C)
    have Yn : (p^j) y∉PairOrbits.Points p h := by
      rw [←zpow_natCast]
      exact fun C => hy ((PairOrbits.points_shift_iff p h y _).1 C)
    exact short ⟨_,Xn⟩ ⟨_,Yn⟩
  have fibers (u v : F.CoreState D) (eq : D.step u.val (!a)=D.step v.val (!a)) : Y u=Y v := by
    by_cases e : u=v
    · rw [e]
    · rcases hc u v e eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Yxy
      · exact Yxy.symm
  refine ⟨j,fun U => ?_⟩
  obtain ⟨P,E,W⟩ := (gate_predecessor_iff D F (!a) Y U).2
    ⟨fun t ht => by rw [he,Finset.mem_singleton] at ht; rwa [ht],fibers⟩
  exact ⟨P,missing_gate_predecessor D F (!a) Y P ym E,E,W⟩

end ReversalFormal.ExitObstructions
