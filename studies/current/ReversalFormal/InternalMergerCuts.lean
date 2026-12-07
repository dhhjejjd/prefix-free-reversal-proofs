import ReversalFormal.MergeObstructions

namespace ReversalFormal
namespace ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

/-- Cyclic zero-pattern on the genuine exit orbit. This is equivalent
to a two-step exclusive-successor condition after choosing coordinates. -/
def InternalCuts (p : Equiv.Perm (F.CoreState D)) (h x y : F.CoreState D) :=
  { S : Finset (F.CoreState D) // S ⊆ cycleSites D F p h ∧
    ∀ j : ℤ, (p^j) h ∈ S → ((p^j) x ∈ S ↔ (p^j) y ∉ S) }

private theorem rotation_comm (p : Equiv.Perm A) (s j : ℤ) (x : A) :
    (p^s) ((p^j) x) = (p^j) ((p^s) x) := by
  change (p^s*p^j) x=(p^j*p^s) x
  rw [←zpow_add,←zpow_add,add_comm s j]

/-- Every hole contributes one edge to an occupied long site.
There are at most two incoming choices per occupied long site. -/
theorem internal_cut_size_bound (p : Equiv.Perm (F.CoreState D)) (h x y : F.CoreState D)
    (hx : x ∈ PairOrbits.Points p h) (hy : y ∈ PairOrbits.Points p h)
    (S : InternalCuts D F p h x y) :
    S.val.card ≤ 2*((cycleSites D F p h \ S.val).card) := by
  classical
  obtain ⟨s,rfl⟩ := hx
  obtain ⟨t,rfl⟩ := hy
  let R := cycleSites D F p h \ S.val
  have valid (z : ↥S.val) :
      (p^s) z.val ∈ S.val ↔ (p^t) z.val ∉ S.val := by
    have hz : z.val ∈ PairOrbits.Points p h := (mem_cycleSites D F p h _).1 (S.prop.1 z.prop)
    obtain ⟨j,hj⟩ := hz
    rw [←hj,rotation_comm p s j,rotation_comm p t j]
    have zz := z.prop
    rw [←hj] at zz
    exact S.prop.2 j zz
  have inside (z : ↥S.val) (j : ℤ) : (p^j) z.val ∈ cycleSites D F p h :=
    (mem_cycleSites D F p h _).2 ((PairOrbits.points_shift_iff p h z.val j).2
      ((mem_cycleSites D F p h _).1 (S.prop.1 z.prop)))
  let f (z : ↥S.val) : ↥R × Bool :=
    if hs : (p^s) z.val ∈ S.val then
      ⟨⟨(p^t) z.val,Finset.mem_sdiff.2 ⟨inside z t,(valid z).1 hs⟩⟩,true⟩
    else
      ⟨⟨(p^s) z.val,Finset.mem_sdiff.2 ⟨inside z s,hs⟩⟩,false⟩
  have hi : Function.Injective f := by
    intro z u e
    by_cases hz : (p^s) z.val ∈ S.val <;> by_cases hu : (p^s) u.val ∈ S.val
    · have H := congrArg (fun v : ↥R × Bool => v.1.val) e
      simp only [f,dif_pos hz,dif_pos hu] at H
      exact Subtype.ext ((p^t).injective H)
    · have H := congrArg Prod.snd e
      simp [f,hz,hu] at H
    · have H := congrArg Prod.snd e
      simp [f,hz,hu] at H
    · have H := congrArg (fun v : ↥R × Bool => v.1.val) e
      simp only [f,dif_neg hz,dif_neg hu] at H
      exact Subtype.ext ((p^s).injective H)
  have H := Nat.card_le_card_of_injective f hi
  rw [Nat.card_prod] at H
  have h1 : Nat.card ↥S.val = S.val.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  have h2 : Nat.card ↥R = R.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [h1,h2,Nat.card_eq_fintype_card (α:=Bool)] at H
  change S.val.card ≤ R.card*2 at H
  exact H.trans_eq (Nat.mul_comm _ _)

noncomputable def internalMask (p : Equiv.Perm (F.CoreState D)) (h x y : F.CoreState D)
    (S : InternalCuts D F p h x y) (Y : Mask {z // z∉PairOrbits.Points p h}) :
    Mask (F.CoreState D) := by
  classical
  exact fun z => if hC : z ∈ PairOrbits.Points p h then decide (z∉S.val)
    else Y ⟨z,hC⟩

theorem internal_mask_missing (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x ∈ PairOrbits.Points p h) (hy : y ∈ PairOrbits.Points p h)
    (hl : 13 ≤ Nat.card (PairOrbits.Points p h))
    (S : InternalCuts D F p h x y) (Y : Mask {z // z∉PairOrbits.Points p h}) :
    ¬ F.CoreHit D (internalMask D F p h x y S Y) := by
  classical
  intro hit
  have hh : 1 < (occupied (internalMask D F p h x y S Y)).card := by
    have e : (cycleSites D F p h \ S.val).card + S.val.card =
        Nat.card (PairOrbits.Points p h) := by
      rw [←cycleSites_card D F p h,Finset.card_sdiff_of_subset S.prop.1]
      have H := Finset.card_le_card S.prop.1
      omega
    have N := internal_cut_size_bound D F p h x y hx hy S
    have sub : cycleSites D F p h \ S.val ⊆ occupied (internalMask D F p h x y S Y) := by
      intro z hz
      obtain ⟨hc,hn⟩ := Finset.mem_sdiff.1 hz
      simpa [internalMask,(mem_cycleSites D F p h z).1 hc,hn]
    have H := Finset.card_le_card sub
    omega
  obtain ⟨W,j,hf,hz,er⟩ := ordinary_representation_for_heavy_hit D F a p hp h he hit hh
  obtain ⟨e0,e1⟩ := ordinary_gate_exit_and_merge D F a p (h:=h) (by simp [he]) hm j W.val hf hz er
  let n : ℤ := -(j : ℤ)
  have at0 : (p^n) h ∈ PairOrbits.Points p h := ⟨n,rfl⟩
  have atX : (p^n) x ∈ PairOrbits.Points p h := (PairOrbits.points_shift_iff p h x n).2 hx
  have atY : (p^n) y ∈ PairOrbits.Points p h := (PairOrbits.points_shift_iff p h y n).2 hy
  change internalMask D F p h x y S Y ((p^n) h)=false at e0
  change internalMask D F p h x y S Y ((p^n) x)=internalMask D F p h x y S Y ((p^n) y) at e1
  have h0 : (p^n) h ∈ S.val := by simpa [internalMask,at0] using e0
  have cond := S.prop.2 n h0
  by_cases H : (p^n) x ∈ S.val
  · have hn := cond.mp H
    simp [internalMask,atX,atY,H,hn] at e1
  · have hY : (p^n) y ∈ S.val := by by_contra e; exact H (cond.mpr e)
    simp [internalMask,atX,atY,H,hY] at e1

/-- Every valid zero-pattern admits independent outside bits. This counts
actual absent DFA masks; no reachability of the model is assumed. -/
theorem internal_cut_deficit_lower (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ z, (p z).val=D.step z.val a) (h x y : F.CoreState D)
    (he : exits D F (!a)={h}) (hm : D.step x.val (!a)=D.step y.val (!a))
    (hx : x ∈ PairOrbits.Points p h) (hy : y ∈ PairOrbits.Points p h)
    (hl : 13 ≤ Nat.card (PairOrbits.Points p h)) :
    Nat.card (InternalCuts D F p h x y) *
      2 ^ Nat.card {z // z∉PairOrbits.Points p h} ≤ F.deficit D := by
  classical
  let A := InternalCuts D F p h x y
  let B := Mask {z // z∉PairOrbits.Points p h}
  let f (s : A × B) : F.Missing D :=
    ⟨internalMask D F p h x y s.1 s.2,internal_mask_missing D F a p hp h x y he hm hx hy hl _ _⟩
  have fi : Function.Injective f := by
    intro s t e
    have E := congrArg (fun v : F.Missing D => v.val) e
    apply Prod.ext
    · apply Subtype.ext
      apply Finset.ext
      intro z
      by_cases hz : z∈PairOrbits.Points p h
      · have q := congrFun E z
        change internalMask D F p h x y s.1 s.2 z = internalMask D F p h x y t.1 t.2 z at q
        by_cases Hs : z∈s.1.val <;> by_cases Ht : z∈t.1.val <;> simp_all [internalMask]
      · exact ⟨fun H => (hz ((mem_cycleSites D F p h _).1 (s.1.prop.1 H))).elim,
          fun H => (hz ((mem_cycleSites D F p h _).1 (t.1.prop.1 H))).elim⟩
    · funext z
      have q := congrFun E z.val
      change internalMask D F p h x y s.1 s.2 z.val =
        internalMask D F p h x y t.1 t.2 z.val at q
      simpa [internalMask,z.prop] using q
  have L := Nat.card_le_card_of_injective f fi
  rw [Nat.card_prod] at L
  unfold B at L
  rw [Nat.card_fun] at L
  simpa [A,PrefixNormalForm.deficit] using L

end ExitObstructions
end ReversalFormal
