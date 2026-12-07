import ReversalFormal.MultiShortCRT

namespace ReversalFormal.ExitObstructions
open ReversalFormal.PhaseColorCount
open scoped BigOperators
variable {Q : Type u} [Fintype Q] (D : DFA Q) (F : PrefixNormalForm D)
noncomputable local instance : DecidableEq (F.CoreState D) := Classical.decEq _

noncomputable def shortPhasePerm (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D) :
    Equiv.Perm (Outside p h) := outsidePerm p h^cyclePeriod p h

theorem shortPhasePerm_zpow_val (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (j : ℤ) (x : Outside p h) :
    ((shortPhasePerm D F p h^j) x).val=(p^((cyclePeriod p h:ℤ)*j)) x.val := by
  unfold shortPhasePerm
  rw [←zpow_natCast,←zpow_mul,outsidePerm_zpow_val]

def phaseMergeEdges (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (i : Fin (orderOf (shortPhasePerm D F p h))) (u v : Outside p h) : Prop :=
  ∃ x y : Outside p h, D.step x.val.val (!a)=D.step y.val.val (!a) ∧
    (shortPhasePerm D F p h^i.val) x=u ∧ (shortPhasePerm D F p h^i.val) y=v

theorem respects_phase_iff (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (i : Fin (orderOf (shortPhasePerm D F p h))) (C : Mask (Outside p h)) :
    Respects (phaseMergeEdges D F a p h i) C ↔
      ∀ x y : Outside p h, D.step x.val.val (!a)=D.step y.val.val (!a) →
        C ((shortPhasePerm D F p h^i.val) x)=C ((shortPhasePerm D F p h^i.val) y) := by
  constructor
  · intro H x y eq
    exact H _ _ ⟨x,y,eq,rfl,rfl⟩
  · rintro H u v ⟨x,y,eq,rfl,rfl⟩
    exact H x y eq

noncomputable def phaseAdmissible (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D) :
    Finset (Mask (Outside p h)) := by
  classical
  exact Finset.univ.biUnion (fun i => phaseColors (phaseMergeEdges D F a p h i))

theorem phase_rep {A : Type*} [Finite A] (f : Equiv.Perm A) (j : ℤ) :
    ∃ i : Fin (orderOf f), f^i.val=f^j := by
  have fp := (isOfFinOrder_of_finite f).orderOf_pos
  have P : 0<(orderOf f:ℤ) := by exact_mod_cast fp
  let v := j%(orderOf f:ℤ)
  have h : 0≤v := Int.emod_nonneg _ (ne_of_gt P)
  have hi : v<(orderOf f:ℤ) := Int.emod_lt_of_pos _ P
  have id : v.toNat<orderOf f := by
    exact_mod_cast (show (v.toNat:ℤ)<(orderOf f:ℤ) from by rwa [Int.toNat_of_nonneg h])
  exact ⟨⟨v.toNat,id⟩,by
    change f^v.toNat=f^j
    rw [←zpow_natCast,Int.toNat_of_nonneg h,zpow_mod_orderOf]⟩

noncomputable def phaseOneHole (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (C : Mask (Outside p h)) : Mask (F.CoreState D) := by
  classical exact fun z => if J : z∈PairOrbits.Points p h then decide (z≠h) else C ⟨z,J⟩

theorem phaseOneHole_on (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (C : Mask (Outside p h)) (z : F.CoreState D) (J : z∈PairOrbits.Points p h) :
    phaseOneHole D F p h C z=decide (z≠h) := by
  classical simp [phaseOneHole,J]

theorem phaseOneHole_off (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (C : Mask (Outside p h)) (z : Outside p h) : phaseOneHole D F p h C z.val=C z := by
  classical
  unfold phaseOneHole
  rw [dif_neg z.prop]

theorem phaseOneHole_at_shift (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D)
    (C : Mask (Outside p h)) (x : Outside p h) (j : ℤ) :
    phaseOneHole D F p h C ((p^((cyclePeriod p h:ℤ)*j)) x.val)=
      C ((shortPhasePerm D F p h^j) x) := by
  rw [←shortPhasePerm_zpow_val D F p h j x,phaseOneHole_off]

/-- Exact *one-gate* criterion. It deliberately makes no assertion that a
compatible predecessor is itself reachable. -/
theorem phase_compatible_iff (a : Bool) (p : Equiv.Perm (F.CoreState D))
    (h : F.CoreState D) (he : exits D F (!a)={h})
    (off : ∀ x y : F.CoreState D, x≠y → D.step x.val (!a)=D.step y.val (!a) →
      x∉PairOrbits.Points p h ∧ y∉PairOrbits.Points p h)
    (C : Mask (Outside p h)) :
    C∈phaseAdmissible D F a p h ↔
      ∃ (j : ℤ) (P : Mask (F.CoreState D)),
        ordinaryGate D F (!a) P=(fun z => phaseOneHole D F p h C ((p^j) z)) := by
  classical
  let W := phaseOneHole D F p h C
  have hL : h∈PairOrbits.Points p h := ⟨0,by simp⟩
  have leave : D.step h.val (!a)=F.acceptState ∨ D.step h.val (!a)=F.sink := by
    have H : h∈exits D F (!a) := by simp [he]
    simpa [exits] using H
  constructor
  · intro E
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.1 E
    have H := (respects_phase_iff D F a p h i C).1 ((phaseColors_mem _ _).1 hi)
    let j : ℤ := (cyclePeriod p h:ℤ)*(i.val:ℤ)
    have fix : (p^j) h=h := (fixed_phase_iff_dvd p h j).2 ⟨i.val,rfl⟩
    let Y : Mask (F.CoreState D) := fun z => W ((p^j) z)
    have gate_h : Y h=false := by
      change phaseOneHole D F p h C ((p^j) h)=false
      rw [fix,phaseOneHole_on D F p h C h hL]
      simp
    have same (x y : F.CoreState D) (E : D.step x.val (!a)=D.step y.val (!a)) : Y x=Y y := by
      by_cases xy : x=y
      · rw [xy]
      · obtain ⟨hx,hy⟩ := off x y xy E
        change phaseOneHole D F p h C ((p^j) (⟨x,hx⟩ : Outside p h).val)=
          phaseOneHole D F p h C ((p^j) (⟨y,hy⟩ : Outside p h).val)
        unfold j
        rw [phaseOneHole_at_shift,phaseOneHole_at_shift,zpow_natCast]
        exact H ⟨x,hx⟩ ⟨y,hy⟩ E
    obtain ⟨P,Yeq,_⟩ := (gate_predecessor_iff D F (!a) Y Y).2
      ⟨fun z hz => by rw [he,Finset.mem_singleton] at hz; rwa [hz],same⟩
    exact ⟨j,P,Yeq⟩
  · rintro ⟨j,P,E⟩
    have G := ordinaryGate_exit D F (!a) P h leave
    rw [E] at G
    change phaseOneHole D F p h C ((p^j) h)=false at G
    have pL : (p^j) h∈PairOrbits.Points p h := ⟨j,rfl⟩
    rw [phaseOneHole_on D F p h C _ pL] at G
    have fixed : (p^j) h=h := by simpa only [decide_eq_false_iff_not,not_not] using G
    obtain ⟨t,J⟩ := (fixed_phase_iff_dvd p h j).1 fixed
    obtain ⟨i,I⟩ := phase_rep (shortPhasePerm D F p h) t
    apply Finset.mem_biUnion.2
    refine ⟨i,Finset.mem_univ _,(phaseColors_mem _ _).2 ((respects_phase_iff D F a p h i C).2 ?_)⟩
    intro x y K
    rw [I,←phaseOneHole_at_shift D F p h C x t,←phaseOneHole_at_shift D F p h C y t,←J]
    have eq : ordinaryGate D F (!a) P x.val=ordinaryGate D F (!a) P y.val := by
      change coreWrite D F P (D.step x.val.val (!a))=coreWrite D F P (D.step y.val.val (!a))
      rw [K]
    rwa [E] at eq

theorem actual_phase_color_count (a : Bool) (p : Equiv.Perm (F.CoreState D)) (h : F.CoreState D) :
    ((phaseAdmissible D F a p h).card : ℤ) =
      ∑ t : (Finset.univ : Finset (Fin (orderOf (shortPhasePerm D F p h)))).powerset.filter (·.Nonempty),
        (-1 : ℤ)^(t.val.card+1) *
          (2 : ℤ)^Nat.card (Components (unionEdges t.val (phaseMergeEdges D F a p h))) := by
  classical
  unfold phaseAdmissible
  exact phase_union_color_count Finset.univ (phaseMergeEdges D F a p h)

end ReversalFormal.ExitObstructions
