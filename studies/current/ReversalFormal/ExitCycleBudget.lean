import ReversalFormal.ExitObstructions
import ReversalFormal.TopBandEleven

namespace ReversalFormal
namespace ExitObstructions
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)

noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

noncomputable def fillCycle (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (Y : Mask {x // x ∉ PairOrbits.Points p h}) : Mask (F.CoreState D) := by
  classical exact fun x => if H : x ∈ PairOrbits.Points p h then true else Y ⟨x,H⟩

theorem fillCycle_injective (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D) :
    Function.Injective (fillCycle D F p h) := by
  classical
  intro X Y e
  funext x
  have h := congrFun e x.val
  simpa [fillCycle,x.prop] using h

theorem full_cycle_hit_small (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a)
    (h : F.CoreState D) (he : exits D F (!a) = {h}) {X : Mask (F.CoreState D)}
    (full : ∀ x ∈ PairOrbits.Points p h, X x=true) (hit : F.CoreHit D X) :
    (occupied X).card ≤ 1 := by
  classical
  rcases hit_from_last_gate D F a p hp hit with e|⟨j,e⟩|⟨Y,j,hf,hz,e⟩
  · have hh : h ∈ PairOrbits.Points p h := ⟨0,by simp⟩
    have hX := full h hh
    rw [e] at hX
    contradiction
  · rw [e,occupied_card_comp_perm]
    have hs := Finset.card_le_card (seed_subset_exits D F (!a))
    rw [he,Finset.card_singleton] at hs
    exact hs
  · let x := (p^(-(j : ℤ))) h
    have hx := full x ⟨-(j:ℤ),rfl⟩
    rw [e] at hx
    change pre D (!a) Y.val ((p^j) ((p^(-(j : ℤ))) h)).val = true at hx
    rw [inverse_shift] at hx
    have eh : h ∈ exits D F (!a) := by simp [he]
    have hleave : D.step h.val (!a) = F.acceptState ∨ D.step h.val (!a) = F.sink := by
      simpa [exits] using eh
    rw [F.pre_exit D (!a) Y.val hf hz h.val hleave] at hx
    contradiction

private theorem full_fill (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (Y : Mask {x // x ∉ PairOrbits.Points p h}) :
    ∀ x ∈ PairOrbits.Points p h, fillCycle D F p h Y x = true := by
  classical
  intro x hx; simp [fillCycle,hx]

theorem all_full_cycle_absent (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a)
    (h : F.CoreState D) (he : exits D F (!a) = {h})
    (hl : 2 ≤ Nat.card (PairOrbits.Points p h))
    (Y : Mask {x // x ∉ PairOrbits.Points p h}) :
    ¬ F.CoreHit D (fillCycle D F p h Y) := by
  classical
  intro hh
  let f (z : PairOrbits.Points p h) : ↥(occupied (fillCycle D F p h Y)) :=
    ⟨z.val,mem_occupied.2 (full_fill D F p h Y _ z.prop)⟩
  have hi : Function.Injective f := fun x y e =>
    Subtype.ext (congrArg (fun z : ↥(occupied (fillCycle D F p h Y)) => z.val) e)
  have hcard := Nat.card_le_card_of_injective f hi
  have hc : Nat.card ↥(occupied (fillCycle D F p h Y)) =
      (occupied (fillCycle D F p h Y)).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  rw [hc] at hcard
  have sm := full_cycle_hit_small D F a p hp h he (full_fill D F p h Y) hh
  omega

theorem full_cycle_budget (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a)
    (h : F.CoreState D) (he : exits D F (!a) = {h})
    (hl : 2 ≤ Nat.card (PairOrbits.Points p h)) :
    2 ^ Nat.card {x // x ∉ PairOrbits.Points p h} ≤ F.deficit D := by
  classical
  let C := {x // x ∉ PairOrbits.Points p h}
  letI : Fintype C := Fintype.ofFinite _
  let f (Y : Mask C) : F.Missing D :=
    ⟨fillCycle D F p h Y, all_full_cycle_absent D F a p hp h he hl Y⟩
  have hi : Function.Injective f := fun x y e => fillCycle_injective D F p h
    (congrArg (fun z : F.Missing D => z.val) e)
  have hc := Nat.card_le_card_of_injective f hi
  rw [Nat.card_fun] at hc
  simpa [C,PrefixNormalForm.deficit] using hc

/-- At most one mask with all exit-cycle bits set is reachable: in that
exception all non-cycle bits are zero. Used to rule out fixed exits. -/
theorem full_cycle_budget_plus_one (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a)
    (h : F.CoreState D) (he : exits D F (!a) = {h}) :
    2 ^ Nat.card {x // x ∉ PairOrbits.Points p h} ≤ 1 + F.deficit D := by
  classical
  let C := {x // x ∉ PairOrbits.Points p h}
  letI : Fintype C := Fintype.ofFinite _
  let f (Y : Mask C) : Unit ⊕ F.Missing D :=
    if H : F.CoreHit D (fillCycle D F p h Y) then .inl ()
    else .inr ⟨fillCycle D F p h Y,H⟩
  have zeroY (Y : Mask C) (H : F.CoreHit D (fillCycle D F p h Y)) :
      Y = fun _ => false := by
    funext z
    cases e : Y z with
    | false => rfl
    | true =>
      have in_h : h ∈ PairOrbits.Points p h := ⟨0,by simp⟩
      have ne : z.val ≠ h := fun e => z.prop (e.symm ▸ in_h)
      have ih : h ∈ occupied (fillCycle D F p h Y) :=
        mem_occupied.2 (full_fill D F p h Y h in_h)
      have iz : z.val ∈ occupied (fillCycle D F p h Y) := by
        rw [mem_occupied]
        simpa [fillCycle,z.prop] using e
      have sub : ({z.val,h} : Finset (F.CoreState D)) ⊆
          occupied (fillCycle D F p h Y) := by
        simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro iz ih
      have sm := full_cycle_hit_small D F a p hp h he (full_fill D F p h Y) H
      have bd := Finset.card_le_card sub
      simp [ne] at bd
      omega
  have hinj : Function.Injective f := by
    intro X Y e
    by_cases hx : F.CoreHit D (fillCycle D F p h X) <;>
      by_cases hy : F.CoreHit D (fillCycle D F p h Y)
    · exact (zeroY X hx).trans (zeroY Y hy).symm
    · simp [f,hx,hy] at e
    · simp [f,hx,hy] at e
    · have he : fillCycle D F p h X = fillCycle D F p h Y := by
        have ee := e
        unfold f at ee
        rw [dif_neg hx,dif_neg hy] at ee
        exact congrArg (fun Z : F.Missing D => Z.val) (Sum.inr.inj ee)
      exact fillCycle_injective D F p h he
  have hc := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_fun,Nat.card_sum] at hc
  simpa [C,PrefixNormalForm.deficit] using hc

private theorem short_exit_impossible (k : Nat) (hk : 17 ≤ k) : k+11 < 2^(k-12) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 17≤k
    · have p := ih h
      rw [show k+1-12=(k-12)+1 by omega,pow_succ]
      omega
    · have e : k=16 := by omega
      subst k
      decide

theorem exit_cycle_length_and_budget (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (hp : ∀ x, (p x).val=D.step x.val a)
    (h : F.CoreState D) (he : exits D F (!a) = {h})
    (hk : 17 ≤ Nat.card (F.CoreState D)) (hd : F.deficit D ≤ Nat.card (F.CoreState D)+11) :
    13 ≤ Nat.card (PairOrbits.Points p h) ∧
      2 ^ Nat.card {x // x ∉ PairOrbits.Points p h} ≤ F.deficit D := by
  classical
  let l := Nat.card (PairOrbits.Points p h)
  let r := Nat.card {x // x ∉ PairOrbits.Points p h}
  let k := Nat.card (F.CoreState D)
  have e : l+r=k := by
    have h := Nat.card_congr (Equiv.sumCompl (fun z => z ∈ PairOrbits.Points p h))
    rwa [Nat.card_sum] at h
  have g := full_cycle_budget_plus_one D F a p hp h he
  change 2^r ≤ 1+F.deficit D at g
  have hl : 2 ≤ l := by
    by_contra! n
    have hle : k-12+1 ≤ r := by omega
    have big : 2^(k-12+1) ≤ 2^r := Nat.pow_le_pow_right (by decide) hle
    rw [pow_succ] at big
    have p := short_exit_impossible k hk
    omega
  have B := full_cycle_budget D F a p hp h he hl
  change 2^r ≤ F.deficit D at B
  refine ⟨?_,B⟩
  by_contra! hn
  have big : 2^(k-12) ≤ 2^r := Nat.pow_le_pow_right (by decide) (by omega)
  have j := short_exit_impossible k hk
  omega


theorem top_band_structure (acc : accessible D)
    (hk : 17 ≤ Nat.card (F.CoreState D))
    (hd : F.deficit D ≤ Nat.card (F.CoreState D)+11) :
    ∃ (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h x y : F.CoreState D),
      (∀ z, (p z).val=D.step z.val a) ∧
      D.step h.val (!a)=F.acceptState ∧ exits D F (!a)={h} ∧
      x≠y ∧ D.step x.val (!a)=D.step y.val (!a) ∧
      D.step x.val (!a)≠F.acceptState ∧ D.step x.val (!a)≠F.sink ∧
      13 ≤ Nat.card (PairOrbits.Points p h) ∧
      2 ^ Nat.card {z // z ∉ PairOrbits.Points p h} ≤ F.deficit D := by
  classical
  obtain ⟨a,p,h,hp,hf,he⟩ := single_exit_of_small_deficit D F acc hk hd
  obtain ⟨x,y,hne,hxy⟩ := merger_of_small_deficit D F a p hp h he hk hd
  have notExit : ¬(D.step x.val (!a)=F.acceptState ∨ D.step x.val (!a)=F.sink) := by
    intro ex
    have ey : D.step y.val (!a)=F.acceptState ∨ D.step y.val (!a)=F.sink := by
      simpa only [hxy] using ex
    have mx : x ∈ exits D F (!a) := by simpa [exits] using ex
    have my : y ∈ exits D F (!a) := by simpa [exits] using ey
    rw [he,Finset.mem_singleton] at mx my
    exact hne (mx.trans my.symm)
  have hF : D.step x.val (!a)≠F.acceptState := fun e => notExit (Or.inl e)
  have hS : D.step x.val (!a)≠F.sink := fun e => notExit (Or.inr e)
  exact ⟨a,p,h,x,y,hp,hf,he,hne,hxy,hF,hS,exit_cycle_length_and_budget D F a p hp h he hk hd⟩

end ExitObstructions
end ReversalFormal
